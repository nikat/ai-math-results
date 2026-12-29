import ClockSpectra.EqualAffineSibling

/-! A lifting argument on a binary tree of words. All residuals and
digits are integers. The proof uses the recursion at two consecutive
levels and works with ordinary divisibility by powers of two. -/
namespace ClockSpectra.EqualAffine

abbrev Domain := W → Prop
abbrev Value := W → Int

def Closed (P : Rules) (F : Domain) := ∀ w, F w → ∀ x, F (sec P w x)
def Lower (P : Rules) (F : Domain) (w : W) := ∃ v x, F v ∧ w = sec P v x

structure Digit (P : Rules) (F : Domain) (a r : Value) : Prop where
  low : ∀ w, F w → r w = a w + 2*r (sec P w false)
  high : ∀ w, F w → r w = -a w + 2*r (sec P w true)

variable {P : Rules} {F : Domain} {a b r s : Value} {k : Int}

theorem Closed.lower (hf : Closed P F) {w : W} (hw : Lower P F w) : F w := by
  obtain ⟨v,x,hv,rfl⟩ := hw
  exact hf _ hv x

theorem below {w : W} (hw : F w) (P : Rules) (x : Bool) : Lower P F (sec P w x) :=
  ⟨w,x,hw,rfl⟩

theorem Digit.residual (h : Digit P F a r) (hf : Closed P F) (n : Nat)
    (ha : ∀ w, Lower P F w → (2:Int)^n ∣ a w) :
    ∀ w, Lower P F w → (2:Int)^n ∣ r w := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro w hw
    have hv := hf.lower hw
    obtain ⟨l,hl⟩ := ha w hw
    obtain ⟨t,ht⟩ := ih (fun v h' => Int.dvd_trans ⟨2,Int.pow_succ _ _⟩ (ha v h'))
      _ (below hv _ false)
    refine ⟨l+t,?_⟩
    rw [h.low w hv,hl,ht,Int.pow_succ];grind

theorem Digit.link (h : Digit P F a r) (hf : Closed P F) (n : Nat)
    (ha : ∀ w, Lower P F w → (2:Int)^n ∣ a w) (w : W) (hw : F w) :
    (2:Int)^(n+1) ∣ a w - a (sec P w false) - a (sec P w true) := by
  have hr := h.residual hf n ha
  have h₀ := hf w hw false
  have h₁ := hf w hw true
  have hlo := h.low _ hw
  have hhi := h.high _ hw
  have hl := h.high _ h₀
  have hh := h.low _ h₁
  obtain ⟨x,hx⟩ := hr _ (below h₀ _ true)
  obtain ⟨y,hy⟩ := hr _ (below h₁ _ false)
  refine ⟨y-x,?_⟩
  rw [Int.pow_succ];grind

def Siblings (P : Rules) (F : Domain) (a b : Value) (k : Int) :=
  ∀ w, F w → ∀ x, ∃ t : Bool, ∃ l : Int, l%2 = 1 ∧
    b (sec P w x) = direction t * a (sec P w (!x)) - k*l

theorem Siblings.reduce (h : Siblings P F a b k) {n : Nat}
    (hk : (2:Int)^n ∣ k) (ha : ∀ w, Lower P F w → (2:Int)^n ∣ a w)
    (w : W) (hw : F w) (x : Bool) :
    (2:Int)^(n+1) ∣ b (sec P w x) - a (sec P w (!x)) + k := by
  obtain ⟨t,l,ho,he⟩ := h w hw x
  obtain ⟨u,hu⟩ := ha _ (below hw P (!x))
  obtain ⟨v,hv⟩ := hk
  have hl : l = 2*(l/2)+1 := by omega
  rw [he,Int.pow_succ]
  cases t
  · refine ⟨-v*(l/2),?_⟩
    simp [direction];grind
  · refine ⟨-u-v*(l/2),?_⟩
    simp [direction];grind

theorem lift_power (hf : Closed P F) (hex : ∃ w, F w) (ha : Digit P F a r)
    (hb : Digit P F b s) (hs : Siblings P F a b k) (n : Nat) :
    (2:Int)^n ∣ k ∧ ∀ w, Lower P F w → (2:Int)^n ∣ a w := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hk,hm⟩ := ih
    have hr := hs.reduce hk hm
    have hm' (w : W) (hw : Lower P F w) : (2:Int)^n ∣ b w := by
      obtain ⟨v,x,hv,rfl⟩ := hw
      obtain ⟨t,l,_,he⟩ := hs v hv x
      rw [he]
      exact Int.dvd_sub (Int.dvd_mul_of_dvd_right (hm _ (below hv P _)))
        (Int.dvd_mul_of_dvd_left hk)
    have agree (w : W) (hw : F w) : (2:Int)^(n+1) ∣ b w - a w := by
      obtain ⟨x,hx⟩ := ha.link hf n hm w hw
      obtain ⟨y,hy⟩ := hb.link hf n hm' w hw
      obtain ⟨i,hi⟩ := hr w hw false
      obtain ⟨j,hj⟩ := hr w hw true
      obtain ⟨l,hl⟩ := hk
      simp only [Bool.not_true,Bool.not_false,Int.pow_succ] at hx hy hi hj ⊢
      exact ⟨y-x+i+j-l,by grind⟩
    have constant (w : W) (hw : F w) : (2:Int)^(n+1) ∣ a w + k := by
      obtain ⟨x,hx⟩ := ha.link hf n hm w hw
      obtain ⟨i,hi⟩ := hr w hw false
      obtain ⟨j,hj⟩ := agree _ (hf _ hw false)
      obtain ⟨l,hl⟩ := hm _ (below hw P true)
      simp only [Bool.not_false,Int.pow_succ] at hx hi hj ⊢
      exact ⟨x+i-j+l,by grind⟩
    obtain ⟨v,hv⟩ := hex
    have hk' : (2:Int)^(n+1) ∣ k := by
      obtain ⟨i,hi⟩ := constant v hv
      obtain ⟨j,hj⟩ := constant _ (hf v hv false)
      obtain ⟨l,hl⟩ := constant _ (hf v hv true)
      obtain ⟨x,hx⟩ := ha.link hf n hm v hv
      exact ⟨j+l-i+x,by grind⟩
    refine ⟨hk',fun w hw => ?_⟩
    simpa using Int.dvd_sub (constant w (hf.lower hw)) hk'

theorem lift_zero (hf : Closed P F) (hex : ∃ w, F w) (ha : Digit P F a r)
    (hb : Digit P F b s) (hs : Siblings P F a b k) :
    k = 0 ∧ ∀ w, Lower P F w → a w = 0 := by
  have hv := lift_power hf hex ha hb hs
  have zero (z : Int) (hz : ∀ n : Nat, (2:Int)^n ∣ z) : z = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hz z.natAbs)
    rw [Int.natAbs_pow]; exact Nat.lt_two_pow_self
  exact ⟨zero k (fun n => (hv n).1),fun w hw => zero _ (fun n => (hv n).2 w hw)⟩

end ClockSpectra.EqualAffine
