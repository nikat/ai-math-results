import MSSC.PayKernelStep

/-! Count one mask-table fiber and divide its full size by that
cardinality. Registers 24 and 25 keep the source base and length
untouched for the next right prefix. -/
namespace MSSC.RAM.Flow.PayKernelK
open Covering CellSumK

variable {n H W a b j v r A : Nat} {m : Mem} {xs : List Nat}

def loop := Cmd.loop 22 2 step

theorem loop_eval (dim : m 0 = n) (zero : m 2 = 0) (one : m 3 = 1)
    (two : m 10 = 2) (key : m 4 = j) (src : m 21 = a) (len : m 22 = xs.length)
    (acc : m 23 = A) (read : QuotaK.Tape m a xs) (hj : j < 2^n)
    (fit : ∀ v ∈ xs, v < 2^n) (bits : 2*n+7 ≤ W)
    (lo : 80 ≤ a) (far : Addr H W (a+xs.length)) (size : Addr H W (A+xs.length)) :
    ∃ t, Eval H W loop m t ((15*n+12)*xs.length+1) ∧
      t 23 = ↑(A+kernelCount j xs : Nat) ∧ (∀ i, stable i → t i = m i) := by
  have reg := far.down (j:=22) (by omega)
  induction xs generalizing m a A with
  | nil =>
    rw [List.length_nil,Nat.mul_zero]
    exact ⟨_,.done reg (by simp [len]),acc,fun _ _ => rfl⟩
  | cons v xs ih =>
    rw [List.length_cons] at len far size ⊢
    obtain ⟨u,ev,ptr,rem,out,fr⟩ :=
      step_eval dim zero one two key src len acc read.1 hj (fit _ List.mem_cons_self) bits lo
        (far.down (by omega)) (size.down (by omega))
    have tail := QuotaK.tape_congr read.2 (t:=u) (fun i hi _ => fr i (by unfold stable; omega))
    have z := (fr _ (by decide)).trans zero
    obtain ⟨t,run,val,save⟩ := ih ((fr _ (by decide)).trans dim) z ((fr _ (by decide)).trans one)
      ((fr _ (by decide)).trans two) ((fr _ (by decide)).trans key) ptr rem out tail
      (fun x hx => fit x (List.mem_cons_of_mem _ hx)) (by omega) (far.down (by omega))
      (size.down (by have := fixedBit_le (j:=j) (v:=v); omega))
    rw [Nat.mul_succ,show (15*n+12)*xs.length + (15*n+12) + 1 =
      1+(15*n+10)+1+((15*n+12)*xs.length+1) by omega]
    refine ⟨_,.again reg (by rw [len]; omega) ev (reg.down (by decide)) (Int.le_of_eq z) run,?_,
      fun i hi => (save i hi).trans (fr i hi)⟩
    simp only [kernelCount,List.countP_cons,decide_eq_true_eq]
    rw [Nat.add_comm (List.countP _ _),← Nat.add_assoc]
    exact val

private def init : Cmd :=
  .seq (.op (.add 21 24 2))
  (.seq (.op (.add 22 25 2)) (.op (.literal 23 0)))

private theorem init_eval (zero : m 2 = 0) (src : m 24 = a) (len : m 25 = r)
    (lo : 80 ≤ a) (far : Addr H W (a+r)) :
    ∃ t, Eval H W init m t 3 ∧ t 21 = a ∧ t 22 = r ∧ t 23 = 0 ∧
      (∀ i, stable i → t i = m i) := by
  have reg (i : Nat) (hi : i ≤ 79) : Addr H W i := far.down (by omega)
  let u := write m 21 a
  let v := write u 22 r
  have a₁ := Eval.binary .add (m:=m) (reg 21 (by decide)) (reg 24 (by decide))
    (reg 2 (by decide)) (far.down (j:=a) (by omega)).data (by simp [Bin.apply,src,zero])
  have a₂ := Eval.binary .add (m:=u) (reg 22 (by decide)) (reg 25 (by decide))
    (reg 2 (by decide)) (far.down (j:=r) (by omega)).data (by simp [Bin.apply,u,write,len,zero])
  have a₃ : Eval H W (.op (.literal 23 0)) v (write v 23 0) 1 :=
    .op (.literal (reg 23 (by decide)) (reg 0 (by decide)).data)
  refine ⟨_,a₁.seq (a₂.seq a₃),by simp [u,v,write],by simp [v,write],write_same ..,?_⟩
  intro i hi
  unfold stable at hi
  simp [u,v,write,show i ≠ 21 by omega,show i ≠ 22 by omega,show i ≠ 23 by omega]

def command := Cmd.seq init (.seq loop (.op (.div 7 25 23)))

def cost (n k : Nat) := (15*n+12)*k+5

theorem command_eval {J : Index n} (dim : m 0 = n) (zero : m 2 = 0) (one : m 3 = 1)
    (two : m 10 = 2) (key : m 4 = J.val) (src : m 24 = a) (len : m 25 = xs.length)
    (read : QuotaK.Tape m a xs) (fit : ∀ v ∈ xs, v < 2^n) (nonzero : 0 < kernelCount J.val xs)
    (bits : 2*n+7 ≤ W) (lo : 80 ≤ a) (far : Addr H W (a+xs.length)) :
    ∃ t, Eval H W command m t (cost n xs.length) ∧ t 23 = kernelCount J.val xs ∧
      t 7 = ↑(xs.length/kernelCount J.val xs : Nat) ∧ (∀ i, stable i → t i = m i) := by
  obtain ⟨u,ev,ptr,rem,acc,fr⟩ := init_eval zero src len lo far
  have tape := QuotaK.tape_congr read (t:=u) (fun i hi _ => fr i (by unfold stable; omega))
  obtain ⟨v,run,count,keep⟩ := loop_eval (A:=0) ((fr _ (by decide)).trans dim)
    ((fr _ (by decide)).trans zero) ((fr _ (by decide)).trans one) ((fr _ (by decide)).trans two)
    ((fr _ (by decide)).trans key) ptr rem acc tape J.isLt fit bits lo far (far.down (by omega))
  rw [Nat.zero_add] at count
  have same (i : Nat) (hi : stable i) := (keep i hi).trans (fr i hi)
  have reg (i : Nat) (hi : i ≤ 79) : Addr H W i := far.down (by omega)
  have dv := Eval.binary .div (m:=v) (reg 7 (by decide)) (reg 25 (by decide)) (reg 23 (by decide))
    (far.down (j:=xs.length/kernelCount J.val xs) (Nat.le_trans
      (Nat.div_le_of_le_mul (Nat.le_mul_of_pos_left _ nonzero)) (Nat.le_add_left ..))).data
    (by rw [Bin.apply,(same 25 (by decide)).trans len,count,Int.natCast_ediv])
  rw [cost,show (15*n+12)*xs.length + 5 = 3+((15*n+12)*xs.length+1+1) by omega]
  refine ⟨_,ev.seq (run.seq dv),?_,write_same ..,?_⟩
  · simpa [write] using count
  · intro i hi
    exact (write_other (by unfold stable at hi; omega) _ _).trans (same i hi)

theorem table_eval (D : MapSpec n) (J : Index n)
    (dim : m 0 = n) (zero : m 2 = 0) (one : m 3 = 1) (two : m 10 = 2)
    (key : m 4 = J.val) (src : m 24 = a) (len : m 25 = ↑(2^D.bits : Nat))
    (read : QuotaK.Tape m a (maskTable D))
    (bits : 2*n+7 ≤ W) (lo : 80 ≤ a) (far : Addr H W (a+2^D.bits)) :
    ∃ t, Eval H W command m t (cost n (2^D.bits)) ∧ t 23 = D.kernel J ∧
      t 7 = ↑(2^D.bits/D.kernel J : Nat) ∧ (∀ i, stable i → t i = m i) := by
  rw [← maskTable_length D] at len far
  have result := command_eval (J:=J) dim zero one two key src len read (maskTable_lt D)
    (kernelCount_bounds D J).1 bits lo far
  rw [maskTable_length,kernelCount_eq] at result
  exact result

end MSSC.RAM.Flow.PayKernelK
