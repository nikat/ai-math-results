import ClockSpectra.Interleaving

/-!
# Parity obstruction for token products

A translation has the same root flip at every vertex of a fixed depth.
At any positive depth the xor of these flips therefore vanishes. If the
root functional on tokens lies in the span of the first two such sums,
the root flip vanishes too. Every section is again a token product.
-/

namespace ClockSpectra.Cost

def r0 (P : Table (Fin 3)) (i : Fin 3) := parity (P i)
def r1 (P : Table (Fin 3)) (i : Fin 3) := parity ((P i).flatMap P)
def r2 (P : Table (Fin 3)) (i : Fin 3) := parity (((P i).flatMap P).flatMap P)

def obstructed (P : Table (Fin 3)) : Bool :=
  [false,true].any fun a => [false,true].any fun b =>
    ([0,1,2] : List (Fin 3)).all fun i =>
      r0 P i == ((a && r1 P i) ^^ (b && r2 P i))

private theorem split_sum {α : Type} (P : Table α) (f : List α → Bool)
    (h₀ : f [] = false) (hf : ∀ u v, f (u ++ v) = (f u ^^ f v)) (w : List α) :
    f (w.flatMap P) = (f (sweep P false w) ^^ f (sweep P true w)) := by
  induction w with
  | nil => simp [sweep,h₀]
  | cons i w ih =>
    change f (P i ++ w.flatMap P) = (f (P i ++ sweep P true w) ^^ f (sweep P false w))
    rw [hf,hf,ih]
    exact (by decide : ∀ a b c : Bool, (a ^^ (b ^^ c)) = ((a ^^ c) ^^ b)) _ _ _

private theorem sum_one {α : Type} {P : Table α} {w : List α} {m : Mask}
    (h : Realizes P w m) : parity (w.flatMap P) = false := by
  have hl : parity (sweep P false w) = m 1 := h.2 [false]
  have hr : parity (sweep P true w) = m 1 := h.2 [true]
  rw [split_sum P parity rfl parity_append,hl,hr,Bool.xor_self]

private theorem sum_two {α : Type} {P : Table α} {w : List α} {m : Mask}
    (h : Realizes P w m) : parity ((w.flatMap P).flatMap P) = false := by
  have d := split_sum P (fun v => parity (v.flatMap P)) rfl
    (by intro u v; simp only [List.flatMap_append,parity_append]) w
  rw [d,sum_one (realizes_step h false),sum_one (realizes_step h true),Bool.xor_self]

private theorem token_relation (P : Table (Fin 3)) (a b : Bool)
    (h : ∀ i, r0 P i = ((a && r1 P i) ^^ (b && r2 P i))) (u : List (Fin 3)) :
    parity (u.flatMap P) =
      ((a && parity ((u.flatMap P).flatMap P)) ^^
       (b && parity (((u.flatMap P).flatMap P).flatMap P))) := by
  induction u with
  | nil => simp
  | cons i u ih =>
    have hi := h i
    unfold r0 r1 r2 at hi
    simp only [List.flatMap_cons,List.flatMap_append,parity_append]
    rw [hi,ih]
    exact (by decide : ∀ a b i j x y : Bool,
      (((a && i) ^^ (b && j)) ^^ ((a && x) ^^ (b && y))) =
      ((a && (i ^^ x)) ^^ (b && (j ^^ y)))) _ _ _ _ _ _

theorem parity_case (P : Table (Fin 3)) (hp : obstructed P = true)
    {m : Mask} {n : Nat} (h : TokenLength P m n) : m = zero := by
  unfold obstructed at hp
  obtain ⟨a,_,ha⟩ := List.any_eq_true.mp hp
  obtain ⟨b,_,hb⟩ := List.any_eq_true.mp ha
  have rel (i : Fin 3) : r0 P i = ((a && r1 P i) ^^ (b && r2 P i)) := by
    exact beq_iff_eq.mp (List.all_eq_true.mp hb i
      ((by decide : ∀ i : Fin 3, i ∈ ([0,1,2] : List (Fin 3))) i))
  obtain ⟨u,hu,hw⟩ := h
  clear hu
  funext j
  change m j = false
  induction j generalizing m u with
  | zero =>
    have e := token_relation P a b rel u
    rw [sum_one hw,sum_two hw] at e
    simpa using (show m 0 = parity (u.flatMap P) from (hw.2 []).symm).trans e
  | succ j ih =>
    have hx := realizes_step hw false
    rw [sweep_stripe] at hx
    exact ih _ hx

end ClockSpectra.Cost
