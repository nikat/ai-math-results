import MSSC.WalkDecodeStep

/-! Append the decoded bits, decrement the remaining length and
repeat. The number of completed digits bounds each accumulator. -/
namespace MSSC.RAM.Flow.Walk
variable {n H W t a b d r : Nat} {m : Mem}

structure Decoding (m : Mem) (r t a b : Nat) : Prop where
  zero : m 2 = 0
  one : m 3 = 1
  left : m 14 = a
  right : m 15 = b
  counter : m 16 = t
  remaining : m 17 = r
  three : m 18 = 3

def appendBits : Cmd :=
  .seq (.op (.add 14 14 14))
  (.seq (.op (.add 14 14 21))
  (.seq (.op (.add 15 15 15))
  (.seq (.op (.add 15 15 22))
        (.op (.sub 17 17 3)))))

theorem append_bound (t j : Nat) (small : a < 2^d) : 2*a + tritFlag t j < 2^(d+1) := by
  have h := tritFlag_le t j
  rw [Nat.pow_succ]
  omega

private theorem append_eval (reg : Addr H W 23) (bits : 2*n+14 ≤ W)
    (h : Decoding m (r+1) (t/3) a b)
    (x : m 21 = ↑(tritFlag t 0)) (y : m 22 = ↑(tritFlag t 1))
    (size : d+(r+1) = n) (ha : a < 2^d) (hb : b < 2^d) :
    ∃ u, Eval H W appendBits m u 5 ∧
      Decoding u r (t/3) (2*a+tritFlag t 0) (2*b+tritFlag t 1) ∧
      ∀ j, j < 14 ∨ 24 ≤ j → u j = m j := by
  have a₃ : Addr H W 3 := reg.down (by decide)
  have a₁₄ : Addr H W 14 := reg.down (by decide)
  have a₁₅ : Addr H W 15 := reg.down (by decide)
  have a₁₇ : Addr H W 17 := reg.down (by decide)
  have a₂₁ : Addr H W 21 := reg.down (by decide)
  have a₂₂ : Addr H W 22 := reg.down (by decide)
  have up : 2^(d+1) ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
  have l := Nat.lt_of_lt_of_le (append_bound t 0 ha) up
  have v := Nat.lt_of_lt_of_le (append_bound t 1 hb) up
  have low : r ≤ 2^n := Nat.le_trans (by omega : r ≤ n) (Nat.le_of_lt Nat.lt_two_pow_self)
  have e₁ := Eval.binary .add (m:=m) a₁₄ a₁₄ a₁₄
    (data_mask bits (by omega : 2*a ≤ 2^n)) (by simp [Bin.apply,h.left]; omega)
  let m₁ := write m 14 (↑(2*a : Nat))
  have e₂ := Eval.binary .add (m:=m₁) a₁₄ a₁₄ a₂₁ (data_mask bits (Nat.le_of_lt l))
    (by simp [Bin.apply,m₁,write,x])
  let m₂ := write m₁ 14 (↑(2*a+tritFlag t 0 : Nat))
  have e₃ := Eval.binary .add (m:=m₂) a₁₅ a₁₅ a₁₅
    (data_mask bits (by omega : 2*b ≤ 2^n)) (by simp [Bin.apply,m₂,m₁,write,h.right]; omega)
  let m₃ := write m₂ 15 (↑(2*b : Nat))
  have e₄ := Eval.binary .add (m:=m₃) a₁₅ a₁₅ a₂₂ (data_mask bits (Nat.le_of_lt v))
    (by simp [Bin.apply,m₃,m₂,m₁,write,y])
  let m₄ := write m₃ 15 (↑(2*b+tritFlag t 1 : Nat))
  have e₅ := Eval.binary .sub (m:=m₄) a₁₇ a₁₇ a₃ (data_mask bits low)
    (by simp [Bin.apply,m₄,m₃,m₂,m₁,write,h.remaining,h.one])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq e₅))),?_,?_⟩
  · constructor <;> simp [m₄,m₃,m₂,m₁,write,h.zero,h.one,h.counter,h.three]
  · intro j hj
    simp [m₄,m₃,m₂,m₁,write,show j ≠ 14 by omega,show j ≠ 15 by omega,show j ≠ 17 by omega]

def decodeBody : Cmd := .seq takeDigit appendBits

theorem decodeBody_eval (reg : Addr H W 23) (bits : 2*n+14 ≤ W)
    (h : Decoding m (r+1) t a b) (size : d+(r+1) = n) (small : t < 3^(r+1))
    (ha : a < 2^d) (hb : b < 2^d) :
    ∃ u, Eval H W decodeBody m u 13 ∧
      Decoding u r (t/3) (2*a+tritFlag t 0) (2*b+tritFlag t 1) ∧
      ∀ j, j < 14 ∨ 24 ≤ j → u j = m j := by
  have le := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : r+1 ≤ n)
  obtain ⟨v,ev,num,x,y,keep⟩ := takeDigit_eval reg bits h.zero h.one h.three h.counter
    (Nat.lt_of_lt_of_le small le)
  have h' : Decoding v (r+1) (t/3) a b :=
    ⟨(keep 2 (by decide) (by decide)).trans h.zero,
     (keep 3 (by decide) (by decide)).trans h.one,
     (keep 14 (by decide) (by decide)).trans h.left,
     (keep 15 (by decide) (by decide)).trans h.right,num,
     (keep 17 (by decide) (by decide)).trans h.remaining,
     (keep 18 (by decide) (by decide)).trans h.three⟩
  obtain ⟨u,step,next,frame⟩ := append_eval reg bits h' x y size ha hb
  exact ⟨u,ev.seq step,next,fun j hj => (frame j hj).trans (keep j (by omega) (by omega))⟩

def decodeLoop : Cmd := .loop 17 2 decodeBody

theorem decodeLoop_eval (reg : Addr H W 23) (bits : 2*n+14 ≤ W)
    (h : Decoding m r t a b) (size : d+r = n) (small : t < 3^r)
    (ha : a < 2^d) (hb : b < 2^d) :
    ∃ u, Eval H W decodeLoop m u (15*r+1) ∧
      u 14 = ↑(2^r*a + classValue r t 0 : Nat) ∧
      u 15 = ↑(2^r*b + classValue r t 1 : Nat) ∧
      ∀ j, j < 14 ∨ 24 ≤ j → u j = m j := by
  induction r generalizing m d t a b with
  | zero =>
    refine ⟨m,.done (reg.down (by decide)) (by simp [h.remaining]),?_,?_,fun _ _ => rfl⟩
    · simpa [classValue,Covering.mask] using h.left
    · simpa [classValue,Covering.mask] using h.right
  | succ r ih =>
    obtain ⟨v,ev,next,keep⟩ := decodeBody_eval reg bits h size small ha hb
    have sm : t/3 < 3^r := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by
      rw [← Nat.pow_succ]; exact small)
    obtain ⟨u,rest,x,y,frame⟩ := ih next (by omega : d+1+r = n) sm
      (append_bound _ _ ha) (append_bound _ _ hb)
    refine ⟨u,?_,?_,?_,fun j hj => (frame j hj).trans (keep j hj)⟩
    · rw [show 15*(r+1)+1 = 1+13+1+(15*r+1) by omega]
      exact .again (reg.down (by decide)) (by rw [h.remaining]; omega)
        ev (reg.down (by decide)) (by simp [next.zero]) rest
    · rw [classValue_step,x]
    · rw [classValue_step,y]

end MSSC.RAM.Flow.Walk
