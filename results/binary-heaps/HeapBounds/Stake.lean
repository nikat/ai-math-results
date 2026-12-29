import HeapBounds.Accepted

/-! Common initial integer stake for a finite lottery. A branch divides
the stake exactly, or the run returns none. No rational denominators
are combined on the return path. The destination type can be a table
of counters, with correctness tested one linear functional at a time. -/
namespace HeapBounds.Truncation.Concrete.Stake
noncomputable section

structure Game {S : Type} (d : Dist S) where
  run : {A : Type} → (A → A → A) → (S → ℕ → Option A) → ℕ → Option A
  ok : ∀ {A : Type} {join : A → A → A} {f : S → ℕ → Option A}
      {n : ℕ} {a : A} (v : A → ℝ) (price : S → ℝ),
    (∀ x y, v (join x y) = v x + v y) →
    (∀ x k p, f x k = some p → v p = k*price x) →
    run join f n = some a → v a = n*d.eval price

namespace Game
variable {S T : Type} {d e : Dist S}

def point (x : S) : Game (Dist.point x) where
  run _ f := f x
  ok _ _ _ leaf := leaf x _ _

def map (x : Game d) (g : S → T) : Game (d.map g) where
  run op f := x.run op (fun s => f (g s))
  ok v p add leaf := x.ok v (fun s => p (g s)) add (fun s => leaf (g s))

def bind (x : Game d) {g : S → Dist T} (y : ∀ z, Game (g z)) : Game (d.bind g) where
  run op f := x.run op (fun s => (y s).run op f)
  ok v p add leaf := x.ok v (fun s => (g s).eval p) add (fun s _ _ => (y s).ok v p add leaf)

def splitAt {A : Type} (op : A → A → A) (i j : ℕ) (x y : ℕ → Option A)
    (n : ℕ) : Option A :=
  let k := n*i/j
  if Nat.beq (k*j) (n*i) then
    match x k, y (n-k) with
    | some a, some b => some (op a b)
    | _,_ => none
  else none

theorem real_split {i j n k : ℕ} (h : i ≤ j) (p : 0 < j) (e : k*j = n*i) (x y : ℝ) :
    k*x + ((n-k:ℕ):ℝ)*y = n*(Prob.ratio i j h).combine x y := by
  have hk : k ≤ n := (Nat.mul_le_mul_right_iff p).mp (e.le.trans (Nat.mul_le_mul_left n h))
  have q : (k:ℝ)*j = n*(i:ℝ) := by exact_mod_cast e
  have nz : (j:ℝ) ≠ 0 := by exact_mod_cast p.ne'
  rw [Nat.cast_sub hk]
  simp only [Prob.ratio,Prob.combine]
  have eq : (k:ℝ) = n*(i:ℝ)/j := (eq_div_iff nz).mpr q
  rw [eq]
  ring

def mix (i j : ℕ) (h : i ≤ j) (p : 0 < j) (x : Game d) (y : Game e) :
    Game (Dist.mix (Prob.ratio i j h) d e) where
  run op f := splitAt op i j (x.run op f) (y.run op f)
  ok := by
    intro A op f n a v price add leaf pass
    unfold splitAt at pass
    dsimp only at pass
    split at pass
    · rename_i he
      split at pass
      · rename_i b c hb hc
        cases pass
        rw [add,x.ok v price add leaf hb,y.ok v price add leaf hc]
        exact real_split h p (Nat.beq_eq.mp he) _ _
      · contradiction
    · contradiction

def split (n : ℕ) (p : 0 < n) (x : Game d) (y : Game e) :
    Game (Dist.mix (Prob.reciprocal n) d e) where
  run := (mix 1 n p p x y).run
  ok := by
    intro A op f k a v price add leaf pass
    have he : Prob.reciprocal n = Prob.ratio 1 n p := by simp [Prob.reciprocal,Prob.ratio]
    rw [he]
    exact (mix 1 n p p x y).ok v price add leaf pass

def fair (x : Game d) (y : Game e) : Game (Dist.mix Prob.half d e) :=
  split 2 (by decide) x y

end Game
end
end HeapBounds.Truncation.Concrete.Stake
