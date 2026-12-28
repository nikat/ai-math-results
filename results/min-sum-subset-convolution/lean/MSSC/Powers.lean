import Std

/-!
Given a list of rank-one terms at a fixed positive block size and a list
for each shorter remainder, construct the list at every power. All words
have finite lengths, and the three alphabets need no extra structure.
-/
namespace MSSC.Tensor

universe u v w

variable {X : Type u} {Y : Type v} {Z : Type w} {a b k : Nat}

/-- Product of the entries of a word, with empty product one. -/
def product : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 1
  | n + 1, f => product n (fun i => f i.castSucc) * f (Fin.last n)

theorem product_add (m n : Nat) (f : Fin (m + n) → Int) :
    product (m + n) f = product m (fun i => f (i.castAdd n)) *
      product n (fun i => f (i.natAdd m)) := by
  induction n with
  | zero =>
    change product m f = product m f * 1
    rw [Int.mul_one]
  | succ n ih =>
    change product (m + n) (fun i => f i.castSucc) * f (Fin.last (m + n)) = _
    rw [ih, Int.mul_assoc]
    rfl

/-- A rank-one tensor on three word alphabets. Zero factors are allowed. -/
structure Term (X : Type u) (Y : Type v) (Z : Type w) (n : Nat) where
  left : (Fin n → X) → Int
  right : (Fin n → Y) → Int
  output : (Fin n → Z) → Int

def Term.entry (t : Term X Y Z a) (x : Fin a → X) (y : Fin a → Y) (z : Fin a → Z) :=
  t.left x * t.right y * t.output z

def Represents (T : X → Y → Z → Int) (A : List (Term X Y Z a)) : Prop :=
  ∀ (x : Fin a → X) (y : Fin a → Y) (z : Fin a → Z),
    (A.map (fun t => t.entry x y z)).sum = product a (fun i => T (x i) (y i) (z i))

def headWord (n : Nat) (x : Fin (a + n) → X) : Fin a → X := fun i => x (i.castAdd n)

def tailWord (m : Nat) (x : Fin (m + b) → X) : Fin b → X := fun i => x (i.natAdd m)

def join (f : (Fin a → X) → Int) (g : (Fin b → X) → Int) (x : Fin (a + b) → X) :=
  f (headWord b x) * g (tailWord a x)

def pairTerm (s : Term X Y Z a) (t : Term X Y Z b) : Term X Y Z (a + b) :=
  ⟨join s.left t.left, join s.right t.right, join s.output t.output⟩

def tensorList (A : List (Term X Y Z a)) (D : List (Term X Y Z b)) :=
  A.flatMap (fun s => D.map (pairTerm s))

theorem tensorList_length (A : List (Term X Y Z a)) (D : List (Term X Y Z b)) :
    (tensorList A D).length = A.length * D.length := by
  unfold tensorList
  induction A with
  | nil => simp
  | cons s A ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, ih,
        List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem sumPairs {R : Type u} {S : Type v} (A : List R) (D : List S)
    (p : R → Int) (q : S → Int) :
    (A.flatMap (fun s => D.map (fun t => p s * q t))).sum =
      (A.map p).sum * (D.map q).sum := by
  have row (s : R) : (D.map (fun t => p s * q t)).sum = p s * (D.map q).sum := by
    induction D with
    | nil => simp
    | cons t D ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons,
                          List.sum_cons, Int.mul_add]
  induction A with
  | nil => simp
  | cons s A ih =>
    rw [List.flatMap_cons, List.sum_append, row, ih, List.map_cons,
        List.sum_cons, Int.add_mul]

variable {T : X → Y → Z → Int}

theorem tensorList_correct {A : List (Term X Y Z a)} {D : List (Term X Y Z b)}
    (ha : Represents T A) (hd : Represents T D) : Represents T (tensorList A D) := by
  intro x y z
  let p := fun s : Term X Y Z a => s.entry (headWord b x) (headWord b y) (headWord b z)
  let q := fun t : Term X Y Z b => t.entry (tailWord a x) (tailWord a y) (tailWord a z)
  have pair (s : Term X Y Z a) (t : Term X Y Z b) :
      (pairTerm s t).entry x y z = p s * q t := by
    unfold p q Term.entry pairTerm join
    dsimp
    ac_rfl
  unfold tensorList
  simp only [List.map_flatMap, List.map_map, Function.comp_def, pair]
  rw [sumPairs A D p q, product_add]
  unfold p q
  rw [ha, hd]
  rfl

/-- All choices of a term for each one of the full blocks. -/
def blocks (A : List (Term X Y Z k)) : (d : Nat) → List (Term X Y Z (k * d))
  | 0 => [⟨fun _ => 1, fun _ => 1, fun _ => 1⟩]
  | d + 1 => tensorList (blocks A d) A

theorem blocks_correct {A : List (Term X Y Z k)} (ha : Represents T A) (d : Nat) :
    Represents T (blocks A d) := by
  induction d with
  | zero => intro _ _ _; rfl
  | succ d ih => exact tensorList_correct ih ha

theorem blocks_length (A : List (Term X Y Z k)) (d : Nat) :
    (blocks A d).length = A.length ^ d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [blocks, tensorList_length, ih, Nat.pow_succ]

def transport (h : a = b) (A : List (Term X Y Z a)) : List (Term X Y Z b) :=
  h ▸ A

/-- Use all full blocks, followed by the specified short decomposition. -/
def assemble (hk : 0 < k) (A : List (Term X Y Z k))
    (D : (r : Fin k) → List (Term X Y Z r.val)) (m : Nat) : List (Term X Y Z m) :=
  transport (Nat.div_add_mod m k)
    (tensorList (blocks A (m / k)) (D ⟨m % k, Nat.mod_lt m hk⟩))

theorem assemble_correct (hk : 0 < k) {A : List (Term X Y Z k)}
    {D : (r : Fin k) → List (Term X Y Z r.val)}
    (ha : Represents T A) (hd : ∀ r, Represents T (D r)) (m : Nat) :
    Represents T (assemble hk A D m) := by
  have move {i j : Nat} (h : i = j) (L : List (Term X Y Z i)) :
      Represents T L → Represents T (transport h L) := by
    cases h
    exact fun hL => hL
  apply move
  exact tensorList_correct (blocks_correct ha _) (hd _)

theorem assemble_length (hk : 0 < k) (A : List (Term X Y Z k))
    (D : (r : Fin k) → List (Term X Y Z r.val)) (m : Nat) :
    (assemble hk A D m).length =
      A.length ^ (m / k) * (D ⟨m % k, Nat.mod_lt m hk⟩).length := by
  have move {i j : Nat} (h : i = j) (L : List (Term X Y Z i)) :
      (transport h L).length = L.length := by
    cases h
    rfl
  rw [assemble, move, tensorList_length, blocks_length]

theorem allPowers (hk : 0 < k) {A : List (Term X Y Z k)}
    {D : (r : Fin k) → List (Term X Y Z r.val)}
    {B C : Nat} (hB : 0 < B) (ha : Represents T A) (hd : ∀ r, Represents T (D r))
    (short : A.length ≤ B ^ k) (tails : ∀ r, (D r).length ≤ C) (m : Nat) :
    Represents T (assemble hk A D m) ∧ (assemble hk A D m).length ≤ C * B ^ m := by
  refine ⟨assemble_correct hk ha hd m, ?_⟩
  rw [assemble_length, Nat.mul_comm]
  have size : k * (m / k) ≤ m := by
    have total := Nat.div_add_mod m k
    omega
  apply Nat.mul_le_mul (tails _)
  exact Nat.le_trans (Nat.pow_le_pow_left short _) (by
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right hB size)

/-- An explicit constant obtained by checking only the supplied remainders. -/
def remainderCap (D : (r : Fin k) → List (Term X Y Z r.val)) : Nat :=
  (0 :: (List.finRange k).map (fun r => (D r).length)).max (by simp)

theorem remainder_le (D : (r : Fin k) → List (Term X Y Z r.val)) (r : Fin k) :
    (D r).length ≤ remainderCap D := by
  have member : (D r).length ∈ 0 :: (List.finRange k).map (fun j => (D j).length) :=
    List.mem_cons.mpr (Or.inr (List.mem_map_of_mem (f := fun j => (D j).length)
      (List.mem_finRange r)))
  exact List.le_max_of_mem member

theorem allPowersWithCap (hk : 0 < k) {A : List (Term X Y Z k)}
    {D : (r : Fin k) → List (Term X Y Z r.val)}
    {B : Nat} (hB : 0 < B) (ha : Represents T A) (hd : ∀ r, Represents T (D r))
    (short : A.length ≤ B ^ k) (m : Nat) :
    Represents T (assemble hk A D m) ∧
      (assemble hk A D m).length ≤ remainderCap D * B ^ m :=
  allPowers hk hB ha hd short (remainder_le D) m

end MSSC.Tensor
