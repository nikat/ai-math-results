import MSSC.Powers
import MSSC.Profile

/-!
Apply a list of integral rank-one terms to two arrays of word-indexed
coefficients. Lists can be empty and can repeat indices. No conditions
are imposed on how a coefficient depends on the positions of its word.
The length statement counts products between transformed input values.
It leaves the costs of the linear maps and of materializing lists open.
-/
namespace MSSC.Tensor

universe u v w

variable {I : Type u} {X : Type u} {Y : Type v} {Z : Type w}
variable {k m : Nat} {T : X → Y → Z → Int}

/-- Each occurrence is weighted separately, including repeated indices. -/
def dot (xs : List (I × Int)) (f : I → Int) : Int :=
  (xs.map (fun a => a.2 * f a.1)).sum

theorem dot_cons (a : I × Int) (xs : List (I × Int)) (f : I → Int) :
    dot (a :: xs) f = a.2 * f a.1 + dot xs f := rfl

theorem dot_append (xs ys : List (I × Int)) (f : I → Int) :
    dot (xs ++ ys) f = dot xs f + dot ys f := by
  rw [dot, List.map_append, List.sum_append]
  rfl

theorem dot_merge (x : I) (a b : Int) (xs : List (I × Int)) (f : I → Int) :
    dot ((x,a) :: (x,b) :: xs) f = dot ((x,a+b) :: xs) f := by
  simp only [dot_cons, Int.add_mul, Int.add_assoc]

private theorem dot_zero (xs : List (I × Int)) : dot xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [dot_cons, ih, Int.mul_zero, Int.add_zero]

private theorem dot_add (xs : List (I × Int)) (f g : I → Int) :
    dot xs (fun i => f i + g i) = dot xs f + dot xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [dot_cons, ih, dot_cons, dot_cons, Int.mul_add]
    ac_rfl

private theorem dot_left (xs : List (I × Int)) (b : Int) (f : I → Int) :
    dot xs (fun i => b * f i) = b * dot xs f := by
  induction xs with
  | nil => exact (Int.mul_zero b).symm
  | cons a xs ih =>
    rw [dot_cons, ih, dot_cons, Int.mul_add, Int.mul_left_comm a.2 b]

private theorem dot_right (xs : List (I × Int)) (f : I → Int) (b : Int) :
    dot xs (fun i => f i * b) = dot xs f * b := by
  induction xs with
  | nil => exact (Int.zero_mul b).symm
  | cons a xs ih =>
    rw [dot_cons, ih, dot_cons, Int.add_mul, Int.mul_assoc]

/-- A sparse or dense array indexed by entire words. -/
abbrev Inputs (X : Type u) (m : Nat) := List ((Fin m → X) × Int)

/-- One pair of linear transforms and one scalar product per term.
Keep the output vectors with these products for reuse at all outputs. -/
def prepare (A : List (Term X Y Z m)) (xs : Inputs X m) (ys : Inputs Y m) :
    List (((Fin m → Z) → Int) × Int) :=
  A.map (fun t => (t.output, dot xs t.left * dot ys t.right))

theorem prepare_length (A : List (Term X Y Z m)) (xs : Inputs X m) (ys : Inputs Y m) :
    (prepare A xs ys).length = A.length := by
  rw [prepare, List.length_map]

/-- Two consecutive occurrences at the same index can be replaced by their sum. -/
theorem prepare_merge_left (A : List (Term X Y Z m)) (xs : Inputs X m) (ys : Inputs Y m)
    (x : Fin m → X) (a b : Int) :
    prepare A ((x,a) :: (x,b) :: xs) ys = prepare A ((x,a+b) :: xs) ys := by
  simp only [prepare, dot_merge]

theorem prepare_merge_right (A : List (Term X Y Z m)) (xs : Inputs X m) (ys : Inputs Y m)
    (y : Fin m → Y) (a b : Int) :
    prepare A xs ((y,a) :: (y,b) :: ys) = prepare A xs ((y,a+b) :: ys) := by
  simp only [prepare, dot_merge]

def applyList (A : List (Term X Y Z m)) (xs : Inputs X m) (ys : Inputs Y m) :
    (Fin m → Z) → Int :=
  let rows := prepare A xs ys
  fun z => dot rows (fun f => f z)

/-- The defining double sum, with no supplied factorization. -/
def dense (F : X → Y → Z → Int) (xs : Inputs X m) (ys : Inputs Y m)
    (z : Fin m → Z) : Int :=
  dot xs (fun x => dot ys (fun y => product m (fun i => F (x i) (y i) (z i))))

private theorem apply_cons (t : Term X Y Z m) (A : List (Term X Y Z m))
    (xs : Inputs X m) (ys : Inputs Y m) (z : Fin m → Z) :
    applyList (t :: A) xs ys z =
      dot xs t.left * dot ys t.right * t.output z + applyList A xs ys z := rfl

private theorem expandList (A : List (Term X Y Z m)) (xs : Inputs X m)
    (ys : Inputs Y m) (z : Fin m → Z) :
    applyList A xs ys z =
      dot xs (fun x => dot ys (fun y => (A.map (fun t => t.entry x y z)).sum)) := by
  induction A with
  | nil =>
    simp only [List.map_nil, List.sum_nil, dot_zero]
    rfl
  | cons t A ih =>
    rw [apply_cons, ih]
    simp only [List.map_cons, List.sum_cons, dot_add]
    have term : dot xs (fun x => dot ys (fun y => t.entry x y z)) =
        dot xs t.left * dot ys t.right * t.output z := by
      simp only [Term.entry, dot_right, dot_left]
    rw [term]

theorem applyList_correct {A : List (Term X Y Z m)} (ha : Represents T A)
    (xs : Inputs X m) (ys : Inputs Y m) (z : Fin m → Z) :
    applyList A xs ys z = dense T xs ys z := by
  rw [expandList]
  unfold Represents at ha
  simp only [ha, dense]

/-- Compute the products once for a whole list of requested outputs. -/
def applyMany (A : List (Term X Y Z m)) (xs : Inputs X m) (ys : Inputs Y m)
    (zs : List (Fin m → Z)) : List Int :=
  let rows := prepare A xs ys
  zs.map (fun z => dot rows (fun f => f z))

theorem applyMany_correct {A : List (Term X Y Z m)} (ha : Represents T A)
    (xs : Inputs X m) (ys : Inputs Y m) (zs : List (Fin m → Z)) :
    applyMany A xs ys zs = zs.map (dense T xs ys) := by
  change zs.map (applyList A xs ys) = _
  rw [funext (applyList_correct ha xs ys)]

/-- Route output weights to the left or right input by cycling the axes. -/
def rotate (A : List (Term X Y Z m)) : List (Term Y Z X m) :=
  A.map (fun t => ⟨t.right, t.output, t.left⟩)

theorem rotate_correct {A : List (Term X Y Z m)} (ha : Represents T A) :
    Represents (fun y z x => T x y z) (rotate A) := by
  intro y z x
  have entry (t : Term X Y Z m) :
      t.right y * t.output z * t.left x = t.left x * t.right y * t.output z := by
    ac_rfl
  rw [← ha x y z]
  simp only [rotate, List.map_map, Function.comp_def, Term.entry, entry]

private theorem pairing_cons (t : Term X Y Z m) (A : List (Term X Y Z m))
    (xs : Inputs X m) (ys : Inputs Y m) (zs : Inputs Z m) :
    dot zs (applyList (t :: A) xs ys) =
      dot xs t.left * dot ys t.right * dot zs t.output + dot zs (applyList A xs ys) := by
  rw [show applyList (t :: A) xs ys =
    (fun j => dot xs t.left * dot ys t.right * t.output j + applyList A xs ys j) from rfl]
  rw [dot_add, dot_left]

/-- Transposition holds even before choosing the tensor represented by A. -/
theorem pairing_rotate (A : List (Term X Y Z m)) (xs : Inputs X m)
    (ys : Inputs Y m) (zs : Inputs Z m) :
    dot zs (applyList A xs ys) = dot xs (applyList (rotate A) ys zs) := by
  induction A with
  | nil =>
    change dot zs (fun _ => 0) = dot xs (fun _ => 0)
    rw [dot_zero, dot_zero]
  | cons t A ih =>
    rw [pairing_cons, ih]
    change _ = dot xs (applyList (⟨t.right, t.output, t.left⟩ :: rotate A) ys zs)
    rw [pairing_cons]
    dsimp
    ac_rfl

theorem weighted_correct {A : List (Term X Y Z m)} (ha : Represents T A)
    (xs : Inputs X m) (ys : Inputs Y m) (zs : Inputs Z m) :
    dot zs (dense T xs ys) = dot xs (applyList (rotate A) ys zs) ∧
    dot zs (dense T xs ys) = dot ys (applyList (rotate (rotate A)) zs xs) := by
  rw [← funext (applyList_correct ha xs ys)]
  have first := pairing_rotate A xs ys zs
  exact ⟨first, first.trans (pairing_rotate (rotate A) ys zs xs)⟩

theorem apply_assembled (hk : 0 < k) {A : List (Term X Y Z k)}
    {D : (r : Fin k) → List (Term X Y Z r.val)}
    (ha : Represents T A) (hd : ∀ r, Represents T (D r)) (n : Nat)
    (xs : Inputs X n) (ys : Inputs Y n) (z : Fin n → Z) :
    applyList (assemble hk A D n) xs ys z = dense T xs ys z :=
  applyList_correct (assemble_correct hk ha hd n) xs ys z

/-- A single choice of block works for every input and output word,
conditional on the stated external rank estimate for the fixed tensor. -/
theorem apply_profile {U V W : Type} {F : U → V → W → Int}
    {first : List (Term U V W 1)} (h : Represents F first) (rank : Profile.RankInput F) :
    ∃ (j : Nat) (hj : 0 < j) (A : List (Term U V W j)),
      ∀ (n : Nat) (xs : Inputs U n) (ys : Inputs V n),
        let D := fun r : Fin j => Profile.shortPlan first r.val
        let L := assemble hj A D n
        (prepare L xs ys).length ≤ remainderCap D * (2 ^ Profile.budgetBits) ^ n ∧
        ∀ z, applyList L xs ys z = dense F xs ys z := by
  obtain ⟨j, hj, A, _, _, good⟩ := Profile.uniformBlock F h rank
  refine ⟨j, hj, A, ?_⟩
  intro n xs ys
  obtain ⟨correct, bound⟩ := good n
  exact ⟨Nat.le_trans (Nat.le_of_eq (prepare_length _ xs ys)) bound,
    applyList_correct correct xs ys⟩

end MSSC.Tensor
