import MSSC.PayKernel

/-! Precompute one integer weight per right mask. The descending
counter in register 4 is also the argument of the inner kernel scan.
Registers 27 and 28 are ready for the payment-record reader. -/
namespace MSSC.RAM.Flow.PayKernelK
open Covering CellSumK

variable {n H W a b j v r A : Nat} {m : Mem} {xs : List Nat}

def kept (i : Nat) := i < 4 ∨ 8 ≤ i ∧ i ≤ 10 ∨ 23 < i

instance (i : Nat) : Decidable (kept i) := by unfold kept; infer_instance

def body := Cmd.seq (.op (.sub 4 4 3))
  (.seq command (.seq (.op (.add 21 27 4)) (.op (.store 21 7))))

theorem body_eval (D : MapSpec n) (J : Index n)
    (dim : m 0 = n) (zero : m 2 = 0) (one : m 3 = 1) (two : m 10 = 2)
    (rem : m 4 = ↑(J.val+1 : Nat)) (src : m 24 = a) (len : m 25 = ↑(2^D.bits : Nat))
    (dst : m 27 = b) (read : QuotaK.Tape m a (maskTable D))
    (bits : 2*n+7 ≤ W) (lo : 80 ≤ a) (sep : a+2^D.bits ≤ b) (last : Addr H W (b+2^n)) :
    ∃ t, Eval H W body m t (cost n (2^D.bits)+3) ∧ t 4 = J.val ∧
      t (b+J.val) = ↑(2^D.bits / D.kernel J : Nat) ∧
      (∀ i, kept i → i ≠ b+J.val → t i = m i) := by
  have lowB : 80 ≤ b := Nat.le_trans lo (Nat.le_trans (Nat.le_add_right ..) sep)
  have small := J.isLt
  have reg (i : Nat) (hi : i ≤ 79) : Addr H W i :=
    last.down (Nat.le_trans (Nat.le_trans hi (by decide : 79 ≤ 80))
      (Nat.le_trans lowB (Nat.le_add_right ..)))
  have r₄ := reg 4 (by decide)
  have r₂₁ := reg 21 (by decide)
  let u := write m 4 J.val
  have dec := Eval.binary .sub (m:=m) r₄ r₄ (reg 3 (by decide))
    (last.down (j:=J.val) (by omega)).data (by simp [Bin.apply,rem,one])
  have atReg (i : Nat) (ne : i ≠ 4) : u i = m i := write_other ne _ _
  have tape := QuotaK.tape_congr read (t:=u) (fun i hi _ => atReg i (by omega))
  obtain ⟨v,run,_,pay,save⟩ := table_eval D J
    ((atReg _ (by decide)).trans dim) ((atReg _ (by decide)).trans zero)
    ((atReg _ (by decide)).trans one) ((atReg _ (by decide)).trans two)
    (write_same ..) ((atReg _ (by decide)).trans src) ((atReg _ (by decide)).trans len)
    tape bits lo (last.down (by omega))
  have key : v 4 = J.val := (save _ (by decide)).trans (write_same ..)
  have base := (save 27 (by decide)).trans ((atReg _ (by decide)).trans dst)
  have address := last.down (j:=b+J.val) (by omega)
  have move := Eval.binary .add (m:=v) r₂₁ (reg 27 (by decide)) r₄ address.data
    (by simp [Bin.apply,key,base])
  let w := write v 21 (b+J.val : Nat)
  have put := Eval.store (m:=w) r₂₁ (reg 7 (by decide)) address
    (last.down (j:=2^D.bits / D.kernel J) (Nat.le_trans (Nat.div_le_self ..) (by omega))).data
    (write_same ..) (by simp [w,write,pay])
  rw [show cost n (2^D.bits)+3 = 1+(cost n (2^D.bits)+(1+1)) by omega]
  refine ⟨_,dec.seq (run.seq (move.seq put)),?_,write_same ..,?_⟩
  · simp [w,write,show 4 ≠ b+J.val by omega,key]
  · intro i hi away
    unfold kept at hi
    exact (write_other away _ _).trans ((write_other (by omega) _ _).trans
      ((save i (by unfold stable; omega)).trans (atReg i (by omega))))

def outer := Cmd.loop 4 2 body

theorem outer_eval (D : MapSpec n)
    (dim : m 0 = n) (zero : m 2 = 0) (one : m 3 = 1) (two : m 10 = 2)
    (rem : m 4 = r) (src : m 24 = a) (len : m 25 = ↑(2^D.bits : Nat))
    (dst : m 27 = b) (read : QuotaK.Tape m a (maskTable D))
    (small : r ≤ 2^n) (bits : 2*n+7 ≤ W)
    (lo : 80 ≤ a) (sep : a+2^D.bits ≤ b) (last : Addr H W (b+2^n)) :
    ∃ t, Eval H W outer m t ((cost n (2^D.bits)+5)*r+1) ∧
      (∀ J : Index n, J.val < r → t (b+J.val) = ↑(2^D.bits / D.kernel J : Nat)) ∧
      (∀ i, kept i → i < b ∨ b+r ≤ i → t i = m i) := by
  have lowB : 80 ≤ b := Nat.le_trans lo (Nat.le_trans (Nat.le_add_right ..) sep)
  have reg := last.down (j:=4) (by omega)
  induction r generalizing m with
  | zero =>
    rw [Nat.mul_zero]
    exact ⟨_,.done reg (by simp [rem]),fun _ h => False.elim (by omega),fun _ _ _ => rfl⟩
  | succ r ih =>
    let J : Index n := ⟨r,small⟩
    obtain ⟨u,ev,rest,head,save⟩ := body_eval D J dim zero one two rem src len dst read bits lo sep last
    have old (i : Nat) (hi : kept i) (low : i < 80) := save i hi (by omega)
    have tape := QuotaK.tape_congr read (t:=u) (by
      intro i hi top
      rw [maskTable_length] at top
      exact save _ (by unfold kept; omega) (by omega))
    have z := (old _ (by decide) (by decide)).trans zero
    obtain ⟨t,run,out,keep⟩ :=
      ih ((old _ (by decide) (by decide)).trans dim) z ((old _ (by decide) (by decide)).trans one)
        ((old _ (by decide) (by decide)).trans two) rest
        ((old _ (by decide) (by decide)).trans src) ((old _ (by decide) (by decide)).trans len)
        ((old _ (by decide) (by decide)).trans dst) tape (by omega)
    rw [Nat.mul_succ,show (cost n (2^D.bits)+5)*r + (cost n (2^D.bits)+5) + 1 =
      1+(cost n (2^D.bits)+3)+1+((cost n (2^D.bits)+5)*r+1) by omega]
    have eq : J.val = r := rfl
    refine ⟨_,.again reg (by rw [rem]; omega) ev (reg.down (by decide)) (Int.le_of_eq z) run,?_,?_⟩
    · intro K hk
      by_cases e : K = J
      · subst K
        exact (keep _ (by unfold kept; omega) (by omega)).trans head
      · exact out K (by have ne : K.val ≠ J.val := fun h => e (Fin.ext h); omega)
    · intro i hi away
      exact (keep _ hi (by omega)).trans (save _ hi (by omega))

def build := Cmd.seq (.op (.add 4 28 2)) outer

def buildCost (n k : Nat) := (cost n k+5)*2^n+2

theorem build_eval (D : MapSpec n)
    (dim : m 0 = n) (zero : m 2 = 0) (one : m 3 = 1) (two : m 10 = 2)
    (src : m 24 = a) (len : m 25 = ↑(2^D.bits : Nat))
    (dst : m 27 = b) (radix : m 28 = ↑(2^n : Nat)) (read : QuotaK.Tape m a (maskTable D))
    (bits : 2*n+7 ≤ W) (lo : 80 ≤ a) (sep : a+2^D.bits ≤ b) (last : Addr H W (b+2^n)) :
    ∃ t, Eval H W build m t (buildCost n (2^D.bits)) ∧
      (∀ J : Index n, t (b+J.val) = ↑(2^D.bits / D.kernel J : Nat)) ∧
      (∀ i, kept i → i < b ∨ b+2^n ≤ i → t i = m i) := by
  have lowB : 80 ≤ b := Nat.le_trans lo (Nat.le_trans (Nat.le_add_right ..) sep)
  have reg (i : Nat) (hi : i ≤ 79) : Addr H W i :=
    last.down (Nat.le_trans (Nat.le_trans hi (by decide : 79 ≤ 80))
      (Nat.le_trans lowB (Nat.le_add_right ..)))
  let u := write m 4 (2^n : Nat)
  have begin := Eval.binary .add (m:=m) (reg 4 (by decide)) (reg 28 (by decide))
    (reg 2 (by decide)) (last.down (j:=2^n) (by omega)).data (by simp [Bin.apply,radix,zero])
  have same (i : Nat) (ne : i ≠ 4) : u i = m i := write_other ne _ _
  have tape := QuotaK.tape_congr read (t:=u) (fun i hi _ => same i (by omega))
  obtain ⟨t,run,out,save⟩ := outer_eval D (r:=2^n)
    ((same _ (by decide)).trans dim) ((same _ (by decide)).trans zero)
    ((same _ (by decide)).trans one) ((same _ (by decide)).trans two)
    (write_same ..) ((same _ (by decide)).trans src) ((same _ (by decide)).trans len)
    ((same _ (by decide)).trans dst) tape (Nat.le_refl _) bits lo sep last
  rw [buildCost,show (cost n (2^D.bits)+5)*2^n+2 = 1+((cost n (2^D.bits)+5)*2^n+1) by omega]
  exact ⟨_,begin.seq run,fun J => out J J.isLt,fun i hi away =>
    (save _ hi away).trans (same i (by unfold kept at hi; omega))⟩

end MSSC.RAM.Flow.PayKernelK
