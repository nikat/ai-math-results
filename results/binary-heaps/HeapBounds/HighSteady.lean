import HeapBounds.HighSplit

/-!
# Repeated high calls

After the first high call, a further high call leaves the entire state
unchanged. This includes pending children. All high words of positive
length therefore have an affine price, even with a fixed suffix.
-/
namespace HeapBounds.Truncation.Concrete.Count.High
open Boundary
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 1100000
set_option Elab.async false

namespace Steady

def Fixed {S : Type} (k : S → Dist S) (s : S) := ∀ f : S → ℝ, (k s).eval f = f s

def Settles {S : Type} (k : S → Dist S) :=
  ∀ (s : S) (f g : S → ℝ), (∀ t, Fixed k t → f t = g t) → (k s).eval f = (k s).eval g

variable {n v c p : ℕ} {a : Level n v c p}

structure Stable (a : Level n v c p) : Prop where
  known : ∀ b, Settles fun x => (a.J b x).out
  whole : ∀ b, Settles fun x => (a.high b x).out
  waits : ∀ b, Settles fun x => (a.pendingH b x).out

theorem start : Stable triple where
  known := by
    intro _ x f g h
    exact h x (fun _ => rfl)
  whole := by
    intro b x f g h
    cases x with
    | inl x => exact h (.inl x) (fun _ => rfl)
    | inr x =>
      cases b
      · exact h (.inl x) (fun _ => rfl)
      · exact h (.inr x) (fun _ => rfl)
  waits := by
    intro _ x f g h
    exact h x (fun _ => rfl)

theorem liftKnown (h : Stable a) (b : Bool) : Settles (fun t => (a.j b t).out) := by
  intro t f g e
  cases t with
  | d x y =>
    apply h.whole b x (fun z => f (.d z y)) (fun z => g (.d z y))
    intro z hz
    exact e (.d z y) (fun w => hz (fun u => w (.d u y)))
  | e i x y =>
    apply h.known b x (fun z => f (.e i z y)) (fun z => g (.e i z y))
    intro z hz
    exact e (.e i z y) (fun w => hz (fun u => w (.e i u y)))

theorem liftWhole (h : Stable a) (hp : p ≤ v+1) (b : Bool) :
    Settles (fun t => ((a.next hp).high b t).out) := by
  intro t f g e
  cases t with
  | inl x =>
    apply liftKnown h b x (fun z => f (.inl z)) (fun z => g (.inl z))
    intro z hz
    exact e (.inl z) (fun w => hz (fun u => w (.inl u)))
  | inr t =>
    cases t with
    | u x y =>
      have go (l r : a.S) :
          (a.high b l).out.eval (fun z => f (.inl (.d z r))) =
          (a.high b l).out.eval (fun z => g (.inl (.d z r))) := by
        apply h.whole b l
        intro z hz
        exact e (.inl (.d z r)) (fun w => hz (fun u => w (.inl (.d u r))))
      exact congrArg₂ Prob.half.combine (go x y) (go y x)
    | q x y =>
      apply h.waits (Level.delayAtQ n) x (fun z => f (.inr (.q z y))) (fun z => g (.inr (.q z y)))
      intro z hz
      exact e (.inr (.q z y)) (fun w => hz (fun u => w (.inr (.q u y))))

theorem advance (h : Stable a) (hp : p ≤ v+1) : Stable (a.next hp) where
  known := liftKnown h
  whole := liftWhole h hp
  waits := by
    intro b x f g e
    apply h.whole b x.1 (fun z => f (z,x.2)) (fun z => g (z,x.2))
    intro z hz
    exact e (z,x.2) (fun w => hz (fun u => w (u,x.2)))

theorem at63 : Stable unsealed :=
  advance (advance (advance (advance start (by decide)) (by decide)) (by decide)) (by decide)

def read (tail : Guard.Word) (n : ℕ) (x : unsealed.S) :=
  run5.quote x (word n ++ tail)

theorem read_next (tail : Guard.Word) (k : ℕ) (x : unsealed.S) :
    read tail (k+1) x = (unsealed.high true x).price (read tail k) := by
  unfold read word
  erw [List.replicate_succ,List.cons_append,Machine.price]
  cases x <;> rfl

theorem read_fixed (tail : Guard.Word) (x : unsealed.S)
    (hx : Fixed (fun z => (unsealed.high true z).out) x) (k : ℕ) :
    read tail k x = read tail 0 x + k*(unsealed.high true x).fee := by
  induction k with
  | zero => rw [Nat.cast_zero,zero_mul,add_zero]
  | succ k ih =>
    rw [read_next,Step.price,hx,ih]
    push_cast
    ring

theorem progression (tail : Guard.Word) (k : ℕ) (x : unsealed.S) :
    read tail (k+1) x = read tail 1 x + k*(read tail 2 x - read tail 1 x) := by
  have e := at63.whole true x (read tail k)
    (fun t => read tail 0 t + k*(read tail 1 t - read tail 0 t)) (by
      intro t ht
      rw [read_fixed tail t ht k,read_fixed tail t ht 1]
      push_cast
      ring)
  rw [read_next tail k,read_next tail 0,read_next tail 1]
  simp only [Step.price,e,Dist.add,Dist.mul,Dist.sub]
  ring

theorem average (d : Dist layer5.S) (tail : Guard.Word) (k : ℕ) :
    plainCost d (word (k+1) ++ tail) =
      plainCost d (.H :: tail) + k*(plainCost d (.H :: .H :: tail)-plainCost d (.H :: tail)) := by
  have e (x : layer5.S) :
      run5.quote x (word (k+1) ++ tail) =
      run5.quote x (.H :: tail) + k*(run5.quote x (.H :: .H :: tail)-run5.quote x (.H :: tail)) :=
    progression tail k x
  unfold plainCost
  rw [funext e,Dist.add,Dist.mul,Dist.sub]

theorem substring (d : Dist layer5.S) (front tail : Guard.Word) (k : ℕ) :
    plainCost d (front ++ (word (k+1) ++ tail)) =
      plainCost d (front ++ .H :: tail) +
        k*(plainCost d (front ++ .H :: .H :: tail)-plainCost d (front ++ .H :: tail)) := by
  have e (x : layer5.S) :
      run5.quote x (front ++ (word (k+1) ++ tail)) =
      run5.quote x (front ++ .H :: tail) +
        k*(run5.quote x (front ++ .H :: .H :: tail)-run5.quote x (front ++ .H :: tail)) := by
    induction front generalizing x with
    | nil => exact progression tail k x
    | cons b front ih =>
      simp only [List.cons_append,Machine.price,Step.price,ih,Dist.add,Dist.mul,Dist.sub]
      ring
  unfold plainCost
  rw [funext e,Dist.add,Dist.mul,Dist.sub]

end Steady
end
end HeapBounds.Truncation.Concrete.Count.High
