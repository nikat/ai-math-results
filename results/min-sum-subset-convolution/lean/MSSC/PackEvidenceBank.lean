import MSSC.PackEvidenceFeed

/-! All ordered histograms at a fixed dimension share one destination
array. Positivity is preserved when several profiles contribute. -/
namespace MSSC.Edition2.Evidence
open Dense Dense.Contraction Dense.Parcel

def Ordered (n : Nat) (l : Leg) (X Y Z : Feed) (j : Nat) : Prop :=
  ∃ a u b, a ≤ u ∧ u ≤ b ∧ a + u + b = n ∧ Hit n a b l X Y Z j

def Bank (g : Nat) (reserve duration : Nat → Nat) : Prop :=
  ∀ {I : Type} {S : Scope I} {n : I → Nat}, (∀ i, g ≤ n i) → (∀ i, 0 < n i) →
    Reads S n → Poly S.n n →
    ∀ (l : Leg) {X Y Z : I → Feed}, Parcel.Source S n X → Parcel.Source S n Y → Parcel.Source S n Z →
    ∀ {B : I → Nat}, Reads S B → Poly S.n B → (∀ i, 0 < B i) →
    (∀ i, Admissible (n i) (B i) (X i) (Y i) (Z i)) →
    ∀ {dest : I → Nat}, Reads S S.h → Reads S dest →
    (∀ i, 80 ≤ S.h i) → (∀ i j, j < 80 → S.data i j = 0) →
    (∀ i, S.h i + reserve (n i) ≤ dest i) →
    ∃ f, Increment S dest (fun i => 2^n i) (fun i => duration (n i)) f ∧
      ∀ i j, 0 ≤ f i j ∧ (0 < f i j ↔ Ordered (n i) l (X i) (Y i) (Z i) j)

end MSSC.Edition2.Evidence
