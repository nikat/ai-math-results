import ClockSpectra.TraceFourDescent

/-!
# Odd identities force an equal or concentrated split

Write k(w) for the number of X's. Subtract a k(w) from physical
length. On an identity this statistic satisfies a scalar recurrence
on children. Cancel common factors of two before using the recurrence
modulo two. This works even after a long chain of descents.
-/
namespace ClockSpectra.Trace.Four.Stage
variable {P : Rules} {s : Stage P} {w : Word}

def k (w : Word) : Int := w.count 1
def l (w : Word) : Int := w.count 0
def score (s : Stage P) (w : Word) := (weight s.u w : Int) - s.a*k w

theorem kl (s : Stage P) (w : Word) :
    k (s.sub false w) + k (s.sub true w) = l w ∧
    l (s.sub false w) + l (s.sub true w) = 4*k w := by
  have := s.counts w
  unfold k l
  omega

theorem Good.recursion (hw : s.Good w) (x : Bool) :
    2*s.score (s.sub x w) = s.score w + s.a*k w + 2*s.b*l (s.sub x w) := by
  have h := congrArg Int.ofNat (hw.balance x)
  unfold score k l
  simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul,show ((2:Nat):Int)=2 by rfl] at h
  rw [Int.mul_sub,←Int.mul_assoc]
  omega

def Eqn (s : Stage P) (t : Word → Bool → Int) (f : Word → Int) (a b : Int) :=
  ∀ w, s.Good w → ∀ x, 2*f (s.sub x w) = f w + a*k w + b*t w x

theorem reduce {t : Word → Bool → Int} {f : Word → Int} {a b : Int}
    (h : s.Eqn t f a b) (ha : 0 < a) :
    ∃ g d e, s.Eqn t g d e ∧ (d%2 = 1 ∨ e%2 = 1) ∧ (b = 0 → e = 0) := by
  suffices ∀ n, a.natAbs ≤ n →
      ∃ g d e, s.Eqn t g d e ∧ (d%2 = 1 ∨ e%2 = 1) ∧ (b = 0 → e = 0) from
    this _ (Nat.le_refl _)
  intro n
  induction n generalizing f a b with
  | zero => intro; omega
  | succ n ih =>
    intro hn
    by_cases ho : a%2 = 1 ∨ b%2 = 1
    · exact ⟨_,_,_,h,ho,id⟩
    have h' (u : Word) (hu : s.Good u) (x : Bool) :
        2*f (s.sub x u) = f u + 2*(a/2*k u) + 2*(b/2*t u x) := by
      rw [←Int.mul_assoc,←Int.mul_assoc 2 (b/2),
        show 2*(a/2)=a by omega,show 2*(b/2)=b by omega]
      exact h u hu x
    have he : s.Eqn t (fun u => f u / 2) (a/2) (b/2) := by
      intro u hu x
      dsimp only
      have := h' u hu x
      have := h' _ (hu.step x) false
      omega
    obtain ⟨g,d,e,hg,hd,hb⟩ := ih he (by omega) (by omega)
    exact ⟨g,d,e,hg,hd,fun hz => hb (by omega)⟩

theorem times_odd {i : Int} (hi : i%2=1) (j : Int) : (i*j)%2 = j%2 := by
  rw [Int.mul_emod,hi,Int.one_mul,Int.emod_emod]

theorem times_even {i : Int} (hi : i%2=0) (j : Int) : (i*j)%2 = 0 := by
  rw [Int.mul_emod,hi,Int.zero_mul]; rfl

theorem odd_rows (ho : ∀ x, s.q x % 2 = 1) (w : Word) (x : Bool) :
    l (s.sub x w)%2 = k w%2 := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    specialize ih (x ^^ ClockSpectra.parity (s.u i))
    unfold k l at *
    rw [sub,List.count_append,List.count_cons]
    by_cases hi : i = 1
    · subst i
      have h : (s.r 1 x).count 0 % 2 = 1 := ho x
      simp only [beq_self_eq_true,ite_true]; omega
    · simp [s.noY hi,hi,ih]

theorem odd_impossible (ho : ∀ x, s.q x % 2 = 1) (hw : s.Good w) : k w%2 = 0 := by
  let t := fun u x => (l (s.sub x u) - k u)/2
  have ht (u : Word) (x : Bool) : l (s.sub x u) = k u + 2*t u x := by
    have := odd_rows ho u x
    unfold t; omega
  have sum (u : Word) : t u false + t u true = k u := by
    have := (s.kl u).2
    have := ht u false
    have := ht u true
    omega
  have eq : s.Eqn t s.score (s.a + 2*(s.b : Int)) (4*(s.b:Int)) := by
    intro u hu x
    rw [hu.recursion,ht]
    grind
  obtain ⟨f,d,e,he,hd,_⟩ := reduce eq (by have := s.pos; omega)
  by_cases hp : e%2=1
  · have := he w hw false
    have := he w hw true
    have := times_odd hp (t w false)
    have := times_odd hp (t w true)
    have := sum w
    omega
  have hd' := hd.resolve_right hp
  have aux (u : Word) (hu : s.Good u) : f u%2 = k u%2 := by
    have := he u hu false
    have := times_odd hd' (k u)
    have := times_even (i := e) (by omega) (t u false)
    omega
  have rel (u : Word) (hu : s.Good u) : l u %2 = (e/2 * k u)%2 := by
    have h (x : Bool) := he u hu x
    have hs := h false
    have ht' := h true
    have heq : e/2 * k u = e/2 * t u false + e/2 * t u true := by
      rw [←Int.mul_add,sum]
    have em (x : Bool) : e*t u x = 2*(e/2*t u x) := by
      rw [←Int.mul_assoc,show 2*(e/2)=e by omega]
    have := aux _ (hu.step false)
    have := aux _ (hu.step true)
    have := (s.kl u).1
    have := em true
    have := em false
    omega
  have := rel w hw
  have := rel _ (hw.step false)
  have := rel _ (hw.step true)
  have := (s.kl w).1
  have := odd_rows ho w false
  have := odd_rows ho w true
  by_cases hm : e/2%2 = 0
  · have := times_even hm (k (s.sub false w))
    omega
  · have hn : e/2%2 = 1 := by omega
    have := times_odd hn (k w)
    have := times_odd hn (k (s.sub false w))
    have := times_odd hn (k (s.sub true w))
    omega

end ClockSpectra.Trace.Four.Stage

