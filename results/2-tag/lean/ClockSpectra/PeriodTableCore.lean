import ClockSpectra.GeneralSameDefs
import ClockSpectra.CycleSearch

/-! Finite tables of uniform-depth prefix actions and integer tail shifts. -/
namespace ClockSpectra.PeriodTable
open Profile

abbrev Block (d : Nat) := {xs : List Bool // xs.length = d}

def blocks (d : Nat) : List (Block d) :=
  (Profile.words d).attach.map fun x => ⟨x.val,NonErase.wordLength x.property⟩

theorem mem_blocks {d} (x : Block d) : x ∈ blocks d := by
  have h : x.val ∈ Profile.words d := by
    simpa only [x.property] using Profile.words_mem x.val
  exact List.mem_map.mpr ⟨⟨_,h⟩,List.mem_attach ..,rfl⟩

def putList : List Bool → Mask → Mask
  | [], p => p
  | a :: xs, p => prepend a (putList xs p)

def put {d : Nat} (x : Block d) (p : Mask) : Mask := putList x.val p

theorem putList_eq {xs ys : List Bool} {p q : Mask} (hl : xs.length = ys.length)
    (h : putList xs p = putList ys q) : xs = ys ∧ p = q := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl,h⟩
    | cons => simp at hl
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      obtain ⟨rfl,h'⟩ := Same.prepend_eq h
      obtain ⟨rfl,rfl⟩ := ih (by simpa using hl) h'
      exact ⟨rfl,rfl⟩

theorem put_eq {d} {x y : Block d} {p q : Mask} (h : put x p = put y q) :
    x = y ∧ p = q := by
  have he := putList_eq (x.property.trans y.property.symm) h
  exact ⟨Subtype.ext he.1,he.2⟩

theorem put_surj (d : Nat) (m : Mask) : ∃ x : Block d, ∃ p, m = put x p := by
  induction d generalizing m with
  | zero => exact ⟨⟨[],rfl⟩,m,rfl⟩
  | succ d ih =>
    obtain ⟨x,p,h⟩ := ih (shift m)
    refine ⟨⟨m 0 :: x.val,by simp [x.property]⟩,p,?_⟩
    change m = prepend (m 0) (put x p)
    rw [←h]
    funext k
    cases k <;> rfl

structure Chart (P : Rules) where
  d : Nat
  deep : 2 ≤ d
  out : Fin 3 → Block d → Block d
  offset : Fin 3 → Block d → Int
  spec : ∀ i x p, Same.op P true (P i) (put x p) =
    put (out i x) (Same.T (offset i x) p)

end ClockSpectra.PeriodTable

