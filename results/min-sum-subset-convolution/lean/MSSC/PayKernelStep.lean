import MSSC.CellSumKeys

/-! Increment the kernel cardinality when the intersection with the
current right prefix contains every bit of the mask. Both outcomes
of the conditional take two instructions. -/
namespace MSSC.RAM.Flow.PayKernelK
open Covering CellSumK

variable {n H W a b j v r A : Nat} {m : Mem} {xs : List Nat}

def fixedBit (j v : Nat) := if v &&& j = v then 1 else 0

theorem fixedBit_le : fixedBit j v ≤ 1 := by
  unfold fixedBit
  split <;> decide

def update := Cmd.branch 7 2 .skip (.op (.add 23 23 3))

private theorem update_eval (zero : m 2 = 0) (one : m 3 = 1)
    (diff : m 7 = ↑(v - (v &&& j) : Nat)) (count : m 23 = A)
    (regs : Addr H W 79) (next : Addr H W (A+1)) :
    ∃ t, Eval H W update m t 2 ∧ t 23 = ↑(A+fixedBit j v : Nat) ∧
      (∀ i, i ≠ 23 → t i = m i) := by
  have cmp := regs.down (j:=7) (by decide)
  by_cases e : v &&& j = v
  · have inc := Eval.binary .add (m:=m) (regs.down (j:=23) (by decide))
      (regs.down (j:=23) (by decide)) (regs.down (j:=3) (by decide))
      next.data (by simp [Bin.apply,count,one])
    exact ⟨_,.elseNonpos cmp (by simp [diff,e]) inc,by simp [fixedBit,e],
      fun i ne => write_other ne _ _⟩
  · have le : v &&& j ≤ v := Nat.and_le_left
    exact ⟨m,.thenPos cmp (by omega) (.skip _) (regs.down (by decide)) (Int.le_of_eq zero),
      by simp [fixedBit,e,count],fun _ _ => rfl⟩

def stable (i : Nat) := i < 5 ∨ 8 ≤ i ∧ i ≤ 10 ∨ 23 < i

instance (i : Nat) : Decidable (stable i) := by unfold stable; infer_instance

private def advance : Cmd := .seq (.op (.add 21 21 3)) (.op (.sub 22 22 3))

private theorem advance_eval (one : m 3 = 1) (ptr : m 21 = a)
    (rem : m 22 = ↑(r+1 : Nat)) (regs : Addr H W 79) (next : Addr H W (a+1))
    (size : Addr H W r) :
    ∃ t, Eval H W advance m t 2 ∧ t 21 = ↑(a+1 : Nat) ∧ t 22 = r ∧
      (∀ i, i ≠ 21 → i ≠ 22 → t i = m i) := by
  have reg (i : Nat) (hi : i ≤ 79) := regs.down hi
  let w := write m 21 (a+1 : Nat)
  have move := Eval.binary .add (m:=m) (reg 21 (by decide)) (reg 21 (by decide))
    (reg 3 (by decide)) next.data (by simp [Bin.apply,ptr,one])
  have dec := Eval.binary .sub (m:=w) (reg 22 (by decide)) (reg 22 (by decide))
    (reg 3 (by decide)) size.data (by simp [Bin.apply,w,write,rem,one])
  refine ⟨_,move.seq dec,by simp [w,write],write_same ..,?_⟩
  intro i x y
  simp [w,write,x,y]

def step : Cmd :=
  .seq (.op (.load 5 21))
  (.seq ShapeK.land
  (.seq (.op (.sub 7 5 6))
  (.seq update advance)))

theorem step_eval (dim : m 0 = n) (zero : m 2 = 0) (one : m 3 = 1)
    (two : m 10 = 2) (key : m 4 = j) (ptr : m 21 = a) (rem : m 22 = ↑(r+1 : Nat))
    (count : m 23 = A) (item : m a = v)
    (hj : j < 2^n) (hv : v < 2^n) (bits : 2*n+7 ≤ W)
    (lo : 80 ≤ a) (next : Addr H W (a+1)) (size : Addr H W (A+r+1)) :
    ∃ t, Eval H W step m t (15*n+10) ∧ t 21 = ↑(a+1 : Nat) ∧ t 22 = r ∧
      t 23 = ↑(A+fixedBit j v : Nat) ∧ (∀ i, stable i → t i = m i) := by
  have regs := next.down (j:=79) (by omega)
  have reg (i : Nat) (hi : i ≤ 79) := regs.down hi
  have fit (x : Nat) (hx : x ≤ 2^n) : Data W (x : Int) :=
    ShiftK.fit (p:=n) (by omega) hx
  let u := write m 5 v
  have load := Eval.load (reg 5 (by decide)) (reg 21 (by decide))
    (next.down (by omega)) (fit v (by omega)) ptr item
  obtain ⟨w,run,inter,fr⟩ := ShapeK.land_eval (m:=u)
    (by simp [u,write,dim]) (by simp [u,write,zero]) (by simp [u,write,one])
    (by simp [u,write,two]) (by simp [u,write,key]) (write_same ..) hj hv bits regs
  rw [Nat.and_comm] at inter
  have same (i : Nat) (hi : i < 5 ∨ 8 ≤ i ∧ i ≤ 10 ∨ 20 < i) : w i = m i :=
    (fr i (by omega) (by omega)).trans (write_other (by omega) _ _)
  let x := write w 7 (v - (v &&& j) : Nat)
  have sub := Eval.binary .sub (m:=w) (reg 7 (by decide)) (reg 5 (by decide))
    (reg 6 (by decide)) (fit (v-(v &&& j)) (by omega)) (by
      have val : w 5 = v := (fr _ (by decide) (by decide)).trans (write_same ..)
      rw [Bin.apply,val,inter,Int.natCast_sub Nat.and_le_left])
  have save (i : Nat) (hi : i < 5 ∨ 8 ≤ i ∧ i ≤ 10 ∨ 20 < i) : x i = m i :=
    (write_other (by omega) _ _).trans (same i hi)
  obtain ⟨y,inc,out,keep⟩ := update_eval (m:=x) ((save _ (by decide)).trans zero)
    ((save _ (by decide)).trans one) (write_same ..) ((save _ (by decide)).trans count)
    regs (size.down (by omega))
  have old (i : Nat) (hi : stable i ∨ i = 21 ∨ i = 22) : y i = m i := by
    unfold stable at hi
    exact (keep i (by omega)).trans (save i (by omega))
  obtain ⟨t,go,p,r',last⟩ := advance_eval ((old _ (by decide)).trans one)
    ((old _ (by decide)).trans ptr) ((old _ (by decide)).trans rem) regs next
    (size.down (by omega))
  rw [show 15*n+10 = 1+(15*n+4+(1+(2+2))) by omega]
  refine ⟨_,load.seq (run.seq (sub.seq (inc.seq go))),p,r',
    (last _ (by decide) (by decide)).trans out,?_⟩
  intro i hi
  exact (last i (by unfold stable at hi; omega) (by unfold stable at hi; omega)).trans
    (old i (.inl hi))

end MSSC.RAM.Flow.PayKernelK
