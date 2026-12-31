import MSSC.FlowInc

/-! Read the prefix minimum and both tag counts at each output.
A full scan visits three consecutive cells per output, writes the
updated minimum, and advances the cursor by three. -/
namespace MSSC.RAM.Flow.Refine
variable {H W ptr L : Nat} {m : Mem}

structure Regs (m : Mem) (L ptr : Nat) : Prop where
  z : m 2 = 0
  one : m 3 = 1
  count : m 4 = L
  dest : m 5 = ptr
  two : m 11 = 2
  three : m 12 = 3

def newValue (m : Mem) (i : Nat) := 2*m i + inc (m (i+1)) (m (i+2))

def writable (W : Nat) (m : Mem) (ptr : Nat) :=
  (∀ j : Nat, j ≤ 2 → Data W (m (ptr+j))) ∧
  (∀ b : Int, 0 ≤ b → b ≤ 2 → Data W (2*m ptr+b))

def advanceBody : Cmd :=
  .seq readBit (.seq (.op (.add 5 5 12)) (.op (.sub 4 4 3)))

def sweep : Cmd := .loop 4 2 advanceBody

def Static (j : Nat) := j ≠ 4 ∧ j ≠ 5 ∧ j ≠ 6 ∧ j ≠ 7 ∧ j ≠ 10

theorem advanceBody_eval (h : Regs m (L+1) ptr) (far : 12 < ptr)
    (last : Addr H W (ptr+3*(L+1))) (ok : writable W m ptr) :
    ∃ t, Eval H W advanceBody m t 13 ∧ Regs t L (ptr+3) ∧
      t ptr = newValue m ptr ∧ ∀ j, Static j → j ≠ ptr → t j = m j := by
  obtain ⟨s,ev,val,keep⟩ := readBit_eval far (last.down (by omega)) h.z h.one h.two h.dest
    ok.1 ok.2
  have same (j : Nat) (hj : j ≤ 12) (a : j ≠ 6) (b : j ≠ 7) (c : j ≠ 10) :
      s j = m j := keep j a b c (by omega)

  have a₅ : Addr H W 5 := last.down (by omega)
  have a₄ : Addr H W 4 := last.down (by omega)
  have next := Eval.binary .add (m:=s) a₅ a₅ (show Addr H W 12 from last.down (by omega))
    (show Addr H W (ptr+3) from last.down (by omega)).data (by
      simp only [Bin.apply,same 5 (by decide) (by decide) (by decide) (by decide),
        same 12 (by decide) (by decide) (by decide) (by decide),h.dest,h.three]
      omega)
  let u := write s 5 ((ptr+3 : Nat) : Int)
  have dec := Eval.binary .sub (m:=u) a₄ a₄ (show Addr H W 3 from last.down (by omega))
    (show Addr H W L from last.down (by omega)).data (by
      simp [u,write,Bin.apply,same 4 (by decide) (by decide) (by decide) (by decide),
        same 3 (by decide) (by decide) (by decide) (by decide),h.count,h.one])

  have eq (j : Nat) (st : Static j) (ne : j ≠ ptr) : write u 4 L j = m j := by
    obtain ⟨a,b,c,d,e⟩ := st
    rw [write_other a,show u j = s j from write_other b _ _,keep j c d e ne]
  refine ⟨_,ev.seq (next.seq dec),?_,?_,eq⟩
  · exact ⟨(eq 2 (by unfold Static; decide) (by omega)).trans h.z,
      (eq 3 (by unfold Static; decide) (by omega)).trans h.one,by simp,by simp [u,write],
      (eq 11 (by unfold Static; decide) (by omega)).trans h.two,
      (eq 12 (by unfold Static; decide) (by omega)).trans h.three⟩
  · rw [write_other (show ptr ≠ 4 by omega),show u ptr = s ptr from write_other (by omega) _ _]
    exact val

theorem writable_congr {t : Mem} (same : ∀ j, ptr ≤ j → t j = m j)
    (ok : writable W m ptr) : writable W t ptr := by
  constructor
  · intro j hj
    rw [same _ (by omega)]
    exact ok.1 j hj
  · rw [same _ (by omega)]
    exact ok.2

theorem sweep_eval (h : Regs m L ptr) (far : 12 < ptr)
    (last : Addr H W (ptr+3*L)) (ok : ∀ i, i < L → writable W m (ptr+3*i)) :
    ∃ t, Eval H W sweep m t (15*L+1) ∧ Regs t 0 (ptr+3*L) ∧
      (∀ i, i < L → t (ptr+3*i) = newValue m (ptr+3*i)) ∧
      (∀ j, Static j → (j < ptr ∨ ptr+3*L ≤ j) → t j = m j) := by
  induction L generalizing m ptr with
  | zero =>
    refine ⟨m,.done (last.down (by omega)) (by rw [h.count]; decide),h,?_,?_⟩
    · intro i hi; omega
    · intros; rfl
  | succ L ih =>
    obtain ⟨s,ev,regs,val,same⟩ := advanceBody_eval h far last (ok 0 (by omega))
    have tail (i : Nat) (hi : L > i) : writable W s (ptr+3+3*i) := by
      apply writable_congr (m:=m)
      · intro j hj
        exact same _ (by unfold Static; omega) (by omega)
      · rw [show ptr+3+3*i = ptr+3*(i+1) by omega]
        exact ok _ (by omega)
    have endEq : ptr+3+3*L = ptr+3*(L+1) := by omega
    obtain ⟨t,more,done,values,out⟩ := ih regs (by omega) (last.down (by omega)) tail
    rw [endEq] at done out
    refine ⟨t,?_,done,?_,?_⟩
    · rw [show 15*(L+1)+1 = 1+13+1+(15*L+1) by omega]
      exact .again (last.down (by omega)) (by rw [h.count]; omega) ev (last.down (by omega))
        (by rw [regs.z]; decide) more
    · intro i hi
      cases i with
      | zero => exact (out ptr (by unfold Static; omega) (Or.inl (by omega))).trans val
      | succ i =>
        rw [show ptr+3*(i+1) = ptr+3+3*i by omega,values i (by omega)]
        have eq (j : Nat) (hj : ptr < j) : s j = m j :=
          same _ (by unfold Static; omega) (by omega)
        unfold newValue
        rw [eq _ (by omega),eq _ (by omega),eq _ (by omega)]
    · intro j st beyond
      rw [out j st (by omega),same j st (by omega)]

end MSSC.RAM.Flow.Refine
