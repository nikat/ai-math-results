import MSSC.OrbitList

/-! A finite alphabet uses the first occurrence of a label, with
index zero reserved as a fallback. Address bits are read most significant first. -/
namespace MSSC.RAM.Flow.LetterK

section
variable {α : Type} [DecidableEq α] (xs : List α) (h : 0 < xs.length) (x : α)

def lookup : Fin xs.length :=
  if lt : xs.idxOf x < xs.length then ⟨xs.idxOf x,lt⟩ else ⟨0,h⟩

theorem lookup_get (mem : x ∈ xs) : xs[lookup xs h x] = x := by
  have lt := List.idxOf_lt_length_iff.mpr mem
  change xs.get (lookup xs h x) = x
  unfold lookup
  rw [dite_eq_left lt]
  exact List.getElem_idxOf lt

end

def address : (t : Nat) → Mask.Addr t → Fin (2^t)
  | 0, .nil => ⟨0,by decide⟩
  | t+1, .cons b a =>
    let k := address t a
    ⟨if b then 2^t+k.val else k.val,by
      have := k.isLt
      rw [Nat.pow_succ]
      split <;> omega⟩

def decode : (t : Nat) → Fin (2^t) → Mask.Addr t
  | 0, _ => .nil
  | t+1, i =>
    if lt : i.val < 2^t then .cons false (decode t ⟨i.val,lt⟩)
    else .cons true (decode t ⟨i.val-2^t,by
      have hi := i.isLt
      have eq := Nat.pow_succ (2 : Nat) t
      omega⟩)

theorem decode_address (t : Nat) (a : Mask.Addr t) : decode t (address t a) = a := by
  induction a with
  | nil => rfl
  | @cons t b a ih =>
    cases b
    · simp [address,decode,ih]
    · have ge := Nat.not_lt.mpr (Nat.le_add_right (2^t) (address t a).val)
      simp [address,decode,ge,ih]

end MSSC.RAM.Flow.LetterK
