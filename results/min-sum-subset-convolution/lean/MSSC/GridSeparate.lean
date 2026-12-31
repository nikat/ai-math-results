import MSSC.GridIndex

/-! Separate an encoded input position into a row offset and a column
position. Padding may be nonzero. It cancels in the offset. -/
namespace MSSC.RAM.Flow.GridK
open Kron FuseK

variable {α β : Type} {p n b k u v : Nat} (hk : 0 < k) (a₀ : Fin p)
    (A : α → β → Raw p n b (n/k+1)) (i₀ : α) (j₀ : β)

def row (i : α) (j : β) :=
  (index (encode (bundle hk a₀ (A i j))).1).val

theorem row_separate
    (rect : ∀ i j t, ((A i j).1 t).val + ((A i₀ j₀).1 t).val =
      ((A i₀ j).1 t).val + ((A i j₀).1 t).val)
    (suffix : ∀ i j, (A i j).2.1 = (A i₀ j).2.1)
    (least : ∀ i t, ((A i₀ j₀).1 t).val ≤ ((A i j₀).1 t).val)
    (i : α) (j : β) :
    row hk a₀ A i j = (row hk a₀ A i j₀ - row hk a₀ A i₀ j₀) + row hk a₀ A i₀ j := by
  have eq := bundle_rect hk a₀ (A i j) (A i₀ j₀) (A i₀ j) (A i j₀)
    (rect i j) (suffix i j) (suffix i j₀).symm
  have le := bundle_mono hk a₀ (A i₀ j₀) (A i j₀) (least i)
    (fun t => by rw [suffix i j₀]; exact Nat.le_refl _)
  unfold row
  omega

variable (X : α → Word u n) (Y : β → Word v n)

theorem pair_rect (i : α) (j : β) (t : Fin n) :
    (pairFin (X i t) (Y j t)).val + (pairFin (X i₀ t) (Y j₀ t)).val =
      (pairFin (X i₀ t) (Y j t)).val + (pairFin (X i t) (Y j₀ t)).val := by
  simp only [pairFin_val]
  omega

theorem pair_least (zero : ∀ t, (X i₀ t).val = 0) (i : α) (t : Fin n) :
    (pairFin (X i₀ t) (Y j₀ t)).val ≤ (pairFin (X i t) (Y j₀ t)).val := by
  rw [pairFin_val,pairFin_val,zero,Nat.zero_mul,Nat.zero_add]
  exact Nat.le_add_left ..

variable (a₀ : Fin (u*v)) (A : α → β → Raw (u*v) n b (n/k+1))

theorem row_pair
    (letters : ∀ i j t, (A i j).1 t = pairFin (X i t) (Y j t))
    (suffix : ∀ i j, (A i j).2.1 = (A i₀ j).2.1)
    (zero : ∀ t, (X i₀ t).val = 0) (i : α) (j : β) :
    row hk a₀ A i j = (row hk a₀ A i j₀ - row hk a₀ A i₀ j₀) + row hk a₀ A i₀ j := by
  refine row_separate hk a₀ A i₀ j₀ ?_ suffix ?_ i j
  · intro x y t
    simp only [letters]
    exact pair_rect i₀ j₀ X Y x y t
  · intro x t
    simp only [letters]
    exact pair_least i₀ j₀ X Y zero x t

def pairRaw (suffix : β → Word (2^b) (n/k+1)) (value mult : α → β → Int)
    (i : α) (j : β) : Raw (u*v) n b (n/k+1) :=
  (fun t => pairFin (X i t) (Y j t),suffix j,value i j,mult i j)

theorem pairRaw_separate (suffix : β → Word (2^b) (n/k+1)) (value mult : α → β → Int)
    (zero : ∀ t, (X i₀ t).val = 0) (i : α) (j : β) :
    let r := row hk a₀ (pairRaw (k:=k) X Y suffix value mult)
    r i j = (r i j₀ - r i₀ j₀) + r i₀ j :=
  row_pair hk i₀ j₀ X Y a₀ (pairRaw (k:=k) X Y suffix value mult)
    (fun _ _ _ => rfl) (fun _ _ => rfl) zero i j

end MSSC.RAM.Flow.GridK
