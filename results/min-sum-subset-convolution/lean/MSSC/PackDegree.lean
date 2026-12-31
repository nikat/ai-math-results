import MSSC.PackPolynomial

/-!
The degree bound is uniform over all entries of a factor. Replacing
a list of monomials by its coefficients need not preserve its length.
The new length depends only on the largest degree.
-/
namespace MSSC.Pack

variable {α β : Type} {m n d : Nat}

theorem cross_mem {xs : List α} {ys : List β} {x : α × β} :
    x ∈ cross xs ys ↔ x.1 ∈ xs ∧ x.2 ∈ ys := by
  rcases x with ⟨x,y⟩
  simp [cross, List.mem_flatMap]

@[simp] theorem accum_eq_single (xs : List Nat) (i : Nat) (f : Nat → Int) (hn : xs.Nodup) :
    accum xs (fun j => if i = j then f j else 0) = if i ∈ xs then f i else 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at hn
    rw [accum_cons, ih hn.2]
    by_cases h : i = a
    · subst i; simp [hn.1]
    · simp [h]

def curve (n : Nat) (a : Nat → Int) (q : Int) := eval (List.range (n+1)) id a q

def Degree (n : Nat) (f : Int → Int) : Prop :=
  ∃ a : Nat → Int, f = curve n a

theorem compress (xs : List α) (k : α → Nat) (a : α → Int) (h : ∀ i ∈ xs, k i ≤ d) :
    eval xs k a = curve d (coeff xs k a) := by
  funext q
  unfold curve eval coeff
  simp only [← accum_mul, id_eq]
  rw [accum_swap (List.range (d+1)) xs
    (fun j i => (if k i = j then a i else 0)*q^j)]
  apply accum_congr
  intro i hi
  have mem : k i ∈ List.range (d+1) := List.mem_range.mpr (by have := h i hi; omega)
  have one := accum_eq_single (List.range (d+1)) (k i) (fun j => a i * q^j)
    List.nodup_range
  rw [ite_eq_left mem] at one
  rw [← one]
  apply accum_congr
  intro j _
  split <;> simp

theorem monomial (k : Nat) (z : Int) (h : k ≤ n) :
    Degree n (fun q => z * q^k) := by
  have m := compress (d:=n) [k] id (fun _ => z) (by simpa)
  refine ⟨coeff [k] id (fun _ => z), ?_⟩
  exact Eq.trans (by funext q; simp [eval, accum]) m

variable {f g : Int → Int}

theorem Degree.const (n : Nat) (z : Int) : Degree n (fun _ => z) := by
  simpa using monomial 0 z (Nat.zero_le n)

theorem Degree.mono (a : Degree m f) (h : m ≤ n) : Degree n f := by
  obtain ⟨c,rfl⟩ := a
  exact ⟨_, compress (List.range (m+1)) id c (by
    intro i hi; simp at hi ⊢; omega)⟩

theorem Degree.add (a : Degree n f) (b : Degree n g) : Degree n (fun q => f q + g q) := by
  obtain ⟨c,rfl⟩ := a
  obtain ⟨e,rfl⟩ := b
  refine ⟨fun j => c j + e j, ?_⟩
  funext q
  simp only [curve, eval, Int.add_mul, accum_add]

theorem Degree.mul (a : Degree m f) (b : Degree n g) :
    Degree (m+n) (fun q => f q * g q) := by
  obtain ⟨c,rfl⟩ := a
  obtain ⟨e,rfl⟩ := b
  let xs := List.range (m+1)
  let ys := List.range (n+1)
  have p := compress (d:=m+n) (cross xs ys)
    (fun i => i.1+i.2) (fun i => c i.1 * e i.2) (by
      intro i hi
      simp only [cross_mem,xs,ys,List.mem_range] at hi
      omega)
  refine ⟨_, Eq.trans ?_ p⟩
  funext q
  change accum xs (fun j => c j * q^j) * accum ys (fun j => e j * q^j) = _
  rw [← accum_pairs]
  apply accum_congr
  intro i _
  rw [Int.pow_add]
  dsimp; ac_rfl

theorem Degree.sum (xs : List α) (F : α → Int → Int) (ok : ∀ i ∈ xs, Degree n (F i)) :
    Degree n (fun q => accum xs (fun i => F i q)) := by
  induction xs with
  | nil => exact Degree.const n 0
  | cons a xs ih =>
    exact (ok a (by simp)).add (ih fun i h => ok i (List.mem_cons_of_mem _ h))

theorem Degree.neg (a : Degree m f) : Degree m (fun q => -f q) := by
  simpa using a.mul (Degree.const 0 (-1))

theorem Degree.sub (a : Degree n f) (b : Degree n g) : Degree n (fun q => f q - g q) := by
  simpa only [Int.sub_eq_add_neg] using a.add b.neg

theorem Degree.shift (k : Nat) (a : Degree n f) : Degree (n+k) (fun q => f q*q^k) := by
  simpa using a.mul (monomial k 1 (Nat.le_refl k))

theorem contribution (n k : Nat) (a : Nat → Int) (h : k ≤ n) :
    coeff (List.range (n+1)) id a k = a k := by
  have eq := accum_eq_single (List.range (n+1)) k a List.nodup_range
  rw [ite_eq_left (List.mem_range.mpr (by omega : k < n+1))] at eq
  unfold coeff
  rw [← eq]
  apply accum_congr
  intro i _
  simp [eq_comm]

end MSSC.Pack
