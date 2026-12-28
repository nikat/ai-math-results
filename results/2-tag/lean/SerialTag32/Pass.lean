import SerialTag32.Table

/-! A pass of pair deletion, including a final deletion across the join. -/
namespace SerialTag32
open Letter

def parity : Bool → Word → Bool
  | p, [] => p
  | p, _ :: u => parity (!p) u

def scan : Bool → Word → Word
  | _, [] => []
  | true, _ :: u => scan false u
  | false, x :: u => prod x ++ scan true u

def clean (u : Word) : Prop := ∀ x ∈ u, x ≠ L ∧ x ≠ X

theorem clean_tail {x : Letter} {u : Word} (h : clean (x :: u)) : clean u :=
  fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem clean_cons (x : Letter) (u : Word) :
    clean (x :: u) ↔ (x ≠ L ∧ x ≠ X) ∧ clean u := by
  simp [clean]

def trim (odd : Bool) (w : Word) : Word := if odd then w.tail else w

theorem scan_append (p : Bool) (u v : Word) :
    scan p (u ++ v) = scan p u ++ scan (parity p u) v := by
  induction u generalizing p with
  | nil => simp [scan, parity]
  | cons x u ih => cases p <;> simp [scan, parity, ih, List.append_assoc]

theorem parity_append (p : Bool) (u v : Word) :
    parity p (u ++ v) = parity (parity p u) v := by
  induction u generalizing p with
  | nil => rfl
  | cons x u ih => simp [parity, ih]

private theorem safe {x y : Letter} {u : Word} (hx : x ≠ L) :
    marker (x :: y :: u) = false := by
  cases x <;> simp_all [marker]

/-- The old block is at the front. The nonempty suffix consists of letters
emitted earlier in this pass. Odd length consumes exactly one suffix letter. -/
theorem sweep (u acc : Word) (h : clean u) (ha : acc ≠ []) :
    Quiet ((u.length + 1) / 2) (u ++ acc)
      (trim (parity false u) (acc ++ scan false u)) := by
  match u with
  | [] => simpa [parity, trim, scan] using Quiet.zero acc
  | [x] =>
    match acc with
    | [] => contradiction
    | y :: r =>
      simp [parity, trim, scan]
      exact Quiet.cons (safe (h x (by simp)).1) (Quiet.zero _)
  | x :: y :: t =>
    have hw := sweep t (acc ++ prod x) (clean_tail (clean_tail h)) (by simp [ha])
    have eq : ((x :: y :: t).length + 1) / 2 = (t.length + 1) / 2 + 1 := by
      simp; omega
    rw [eq]
    simpa only [List.cons_append, parity, Bool.not_false, Bool.not_true, scan,
      List.append_assoc] using
      (Quiet.cons (x := x) (y := y) (u := t ++ acc)
        (safe (h x (by simp)).1) (by simpa only [List.append_assoc] using hw) :
        Quiet ((t.length+1)/2+1) (x :: y :: (t ++ acc))
          (trim (parity false t) ((acc ++ prod x) ++ scan false t)))

theorem pairPass (x y : Letter) (u : Word) (hx : x ≠ L) (hp : prod x ≠ [])
    (h : clean u) :
    Progress (x :: y :: u) (trim (parity false u) (prod x ++ scan false u)) :=
  ⟨_, Nat.zero_lt_succ _, Quiet.cons (safe hx) (sweep u (prod x) h hp)⟩

theorem singlePass (x : Letter) (u : Word) (hu : u ≠ []) (hp : prod x ≠ [])
    (h : clean u) :
    Progress (x :: u) (trim (parity true u) (prod x ++ scan true u)) := by
  match u with
  | [] => contradiction
  | y :: t =>
    have hy := (h y (by simp)).2
    refine ⟨_, Nat.zero_lt_succ _, Quiet.cons ?_ (sweep t (prod x) (clean_tail h) hp)⟩
    cases x <;> first | rfl | (cases y <;> first | rfl | contradiction)

end SerialTag32
