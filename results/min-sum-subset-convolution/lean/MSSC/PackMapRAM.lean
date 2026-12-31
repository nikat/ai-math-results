import MSSC.PackAllocation
import MSSC.PackConsume

/-! From three input counts to the matrix used by every split of
the selected profile. The local scores are fixed before reading
the input and can be tabulated once in the program. -/
namespace MSSC.Edition2.Profile
open Binary RAM.Flow

variable {r : Nat}

def pool (D : Design) (N r i l j : Nat) :=
  length D N i l j + r*copies D N i l j

def columns (D : Design) (N : Nat) (p q s : Metric r) (i l j : Nat) :=
  mixed p q s (zoneI D N i l j) (zoneJ D N i l j) (zoneL D N i l j)
    scale (outerU D i l j) (outerV D i l j) (copies D N i l j) (width D i l j) (by decide)

theorem columns_size (D : Design) (N : Nat) (p q s : Metric r) (i l j : Nat) :
    columns D N p q s i l j < 2^(pool D N r i l j*width D i l j) :=
  mixed_bound ..

variable {I : Type} {S : Scope I} {i l j : I → Nat}

theorem compute_columns (D : Design) (N : Nat) (p q s : Metric r)
    (x : Reads S i) (y : Reads S l) (z : Reads S j)
    (size : Poly S.n (fun a => i a+l a+j a)) :
    Scan S (fun a => ↑(columns D N p q s (i a) (l a) (j a)))
      (fun a => 2^(width D (i a) (l a) (j a) + pool D N r (i a) (l a) (j a))) := by
  obtain ⟨X,Y,Z,U,V,B,T⟩ := fields D N x y z
  exact mixed_generate p q s X Y Z (size.le fun _ => length_le ..)
    (.const _ scale) U V (fun _ => by decide) B (size.le fun _ => Nat.min_le_left ..)
    T (size.le fun _ => Nat.min_le_left ..)

theorem store_columns (D : Design) (N : Nat) (p q s : Metric r)
    (x : Reads S i) (y : Reads S l) (z : Reads S j)
    (size : Poly S.n (fun a => i a+l a+j a))
    {k : I → Nat} (idx : Reads S k) (inside : ∀ a, k a < S.h a) :
    Write S (fun a => write (S.data a) (k a) (↑(columns D N p q s (i a) (l a) (j a))))
      (fun a => 2^(width D (i a) (l a) (j a) + pool D N r (i a) (l a) (j a))) :=
  (compute_columns D N p q s x y z size).store idx inside

end MSSC.Edition2.Profile
