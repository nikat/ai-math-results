import MSSC.PackExchange

/-! Assemble the index identities into a shared-input substitution. -/
namespace MSSC.Pack.Exchange
variable {a b c d t : Nat}

def encode (fit : a+b+d ≤ c*t) (pt : 0 < t) : P a b c d → Row (U b c t)
  | .inl (i,j) => fun _ f =>
      (if h : i.val < c then f (⟨i.val,h⟩,⟨j.val,by omega⟩) else 0) -
      (if h : 0 < i.val then f (⟨i.val-1,by omega⟩,⟨j.val+t,by omega⟩) else 0)
  | .inr y => fun q f => q * f (block fit pt y)

def test (a b c d t : Nat) : Q a b c d → V a b c t → Int → Int
  | .inl (i,u), (j,v) => fun q => q * full c t i.val u.val j.val v.val
  | .inr l, (j,v) => fun _ => mid a b d t l.val j.val v.val

def decode (a b c d t : Nat) (z : Q a b c d) : Row (V a b c t) :=
  fun q f => accum (entries c (a+(b+t))) (fun p => test a b c d t z p q * f p)

theorem linear_encode (fit : a+b+d ≤ c*t) (pt : 0 < t) (y : P a b c d) :
    Linear 1 (encode fit pt y) := by
  rcases y with ⟨i,j⟩ | y
  · apply Linear.mono (d:=0) _ (by decide)
    apply Linear.sub
    · by_cases h : i.val < c
      · simp only [dite_eq_left h]; exact Linear.probe _
      · simp only [dite_eq_right h]; exact Linear.zero
    · by_cases h : 0 < i.val
      · simp only [dite_eq_left h]; exact Linear.probe _
      · simp only [dite_eq_right h]; exact Linear.zero
  · have e : Degree 1 (fun q => q) := by simpa [Int.pow_one] using monomial 1 1 (Nat.le_refl 1)
    exact Linear.scale e (Linear.probe _)

theorem linear_decode (z : Q a b c d) : Linear 1 (decode a b c d t z) := by
  refine Linear.sum _ (fun p q f => test a b c d t z p q * f p) ?_
  intro p _
  apply Linear.scale (d:=0) (e:=1) _ (Linear.probe _)
  rcases z with ⟨i,u⟩ | l
  · simp only [test]; simpa [Int.mul_comm,Int.pow_one] using
      monomial 1 (full c t i.val u.val p.1.val p.2.val) (Nat.le_refl 1)
  · exact Degree.const _ _

def probe (x : Fin a) (y : U b c t) : V a b c t := (y.1,⟨x.val+y.2.val,by omega⟩)

theorem decoded (q : Int) (x : Fin a) (y : U b c t) (z : Q a b c d) :
    decode a b c d t z q (source a b c t x y) = test a b c d t z (probe x y) q := by
  refine Eq.trans (accum_congr ?_) (entries_sum y.1 (probe x y).2
    (fun p => test a b c d t z p q))
  intro p _
  simp only [probe,Prod.ext_iff,source,mulForm]
  grind

theorem full_outputs (fit : a+b+d ≤ c*t) (pt : 0 < t)
    (x : Fin a) (m : Fin (c+1)) (y : Fin b) (z : Q a b c d) (q : Int) :
    encode fit pt (.inl (m,y)) q (fun p => test a b c d t z (probe x p) q) =
      q * target a b c d x (.inl (m,y)) z := by
  rcases z with ⟨i,u⟩ | l
  · have h := full_diff (c:=c) (t:=t) i.val m.val u.val (x.val+y.val) (by omega) (by omega) (by omega)
    simp only [encode,test,probe,target,mulForm,← Fin.val_inj,← Nat.add_assoc]
    rw [← h,Int.mul_sub]
    by_cases h' : m.val < c <;> by_cases h'' : 0 < m.val <;> simp [h',h'']
  · have h := mid_diff (a:=a) (b:=b) m.val (x.val+y.val) l.val (by omega)
      (by omega) l.isLt fit
    simp only [encode,test,probe,target,Int.mul_zero,← Nat.add_assoc]
    exact h

def exchange (fit : a+b+d ≤ c*t) (pt : 0 < t) :
    Shared (source a b c t) (target a b c d) where
  deg := 1
  level := 1
  b := encode fit pt
  c := decode a b c d t
  hb := linear_encode fit pt
  hc := linear_decode
  matchT := by
    intro x y z q _
    simp only [decoded,Int.pow_one]
    rcases y with ⟨m,y⟩ | y
    · exact ⟨0,by simp only [full_outputs,Int.mul_zero,Int.add_zero]⟩
    · rcases z with ⟨i,u⟩ | l
      · exact ⟨full c t i.val u.val (block fit pt y).1.val (x.val+(block fit pt y).2.val),
          by simp only [encode,test,probe,target,Int.zero_add]⟩
      · exact ⟨0,by simp only [encode,test,probe,target,mid_block,Int.mul_zero,Int.add_zero]⟩

end MSSC.Pack.Exchange
