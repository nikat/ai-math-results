import MSSC.PackMenuPerm

/-! A correct guess of the remaining colours is converted to a
specified order by matching equal-coloured positions by rank.
Incorrect guesses still produce permutations. -/
namespace MSSC.Edition2.Rows
open Covering

def inverse (n : Nat) (p : List Nat) := (List.range n).map p.idxOf

theorem inverse_perm {n : Nat} {p : List Nat} (hp : (List.range n).Perm p) :
    (List.range n).Perm (inverse n p) := by
  have nd := hp.nodup List.nodup_range
  have len : p.length = n := hp.length_eq.symm.trans List.length_range
  have eq : p.map p.idxOf = List.range n := by
    apply List.ext_getElem (by simp [len])
    intro i hi _
    rw [List.length_map] at hi
    rw [List.getElem_map,nd.idxOf_getElem i hi,List.getElem_range]
  have h := (hp.map p.idxOf).symm
  rw [eq] at h
  exact h

theorem inverse_read {A : Type} [Inhabited A] {p : List Nat} (xs : List A)
    (hp : (List.range xs.length).Perm p) :
    readOrder (inverse xs.length p) (readOrder p xs) = xs := by
  apply List.ext_getElem (by simp [readOrder,inverse])
  intro i _ hi
  have mem := hp.mem_iff.mp (List.mem_range.mpr hi)
  have lt := List.idxOf_lt_length_of_mem mem
  simp only [readOrder,inverse,List.getElem_map,List.getElem_range]
  rw [List.getElem?_eq_getElem (by rw [List.length_map];exact lt),List.getElem_map,
    List.getElem_idxOf lt,List.getElem?_eq_getElem hi,Option.getD_some,Option.getD_some]

def bucket (f : Nat → Tint) (xs : List Nat) (c : Tint) := xs.filter fun i => f i == c

def ordered (f : Nat → Tint) (xs : List Nat) :=
  bucket f xs 0 ++ bucket f xs 1 ++ bucket f xs 2

theorem ordered_perm (f : Nat → Tint) (xs : List Nat) : (ordered f xs).Perm xs := by
  induction xs with
  | nil => exact .nil
  | cons i xs ih =>
    have h : f i = 0 ∨ f i = 1 ∨ f i = 2 := by
      have ht : ∀ v : Fin 3, v=0 ∨ v=1 ∨ v=2 := by intro v; omega
      exact ht _
    rcases h with h|h|h
    · simpa [ordered,bucket,h] using ih.cons i
    · simp only [ordered,bucket] at *
      simp [h]
      rw [List.append_assoc] at ih
      exact List.perm_middle.trans (ih.cons i)
    · simp only [ordered,bucket] at *
      simp [h]
      rw [← List.append_assoc]
      exact List.perm_middle.trans (ih.cons i)

theorem bucket_map (f : Nat → Tint) (xs : List Nat) (c : Tint) :
    (bucket f xs c).map f = List.replicate ((xs.map f).count c) c := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    unfold bucket at *
    by_cases h : f i = c <;> simp [h,ih,List.replicate_succ]

def byColour (v : Word) := ordered (fun i => v[i]?.getD default) (List.range v.length)

theorem byColour_perm (v : Word) : (List.range v.length).Perm (byColour v) :=
  (ordered_perm ..).symm

theorem byColour_read (v : Word) : readOrder (byColour v) v = canonical v := by
  simp only [byColour,readOrder,ordered,List.map_append,bucket_map,range_get v rfl]
  rfl

def assign (v w : Word) (xs : List Nat) :=
  readOrder (inverse w.length (byColour w)) (readOrder (byColour v) xs)

theorem assign_perm {v w : Word} {xs : List Nat} (h : xs.length = v.length)
    (e : xs.length = w.length) : xs.Perm (assign v w xs) := by
  have p := readOrder_perm (w:=xs) (order:=byColour v) (by rw [h]; exact byColour_perm _)
  exact p.trans (readOrder_perm (by rw [← p.length_eq,e]; exact inverse_perm (byColour_perm w)))

theorem assign_correct {f : Nat → Tint} {w : Word} {xs : List Nat}
    (h : (xs.map f).Perm w) :
    (assign (xs.map f) w xs).map f = w := by
  have p := byColour_perm (xs.map f)
  rw [List.length_map] at p
  have len : (readOrder (byColour (xs.map f)) xs).length = w.length :=
    (readOrder_perm p).length_eq.symm.trans (by simpa only [List.length_map] using h.length_eq)
  have q := inverse_perm (byColour_perm w)
  rw [← len] at q
  rw [assign,←len,readOrder_map q,readOrder_map p,byColour_read,canonical_eq_iff.mpr h,
    len,← byColour_read w,inverse_read _ (byColour_perm w)]

end MSSC.Edition2.Rows
