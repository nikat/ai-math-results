import MSSC.PackEvidenceFeed
import MSSC.PackDispatchCostMiddle
import MSSC.PackDispatchCostRead

/-! The interface for one sorted profile. The same command must
handle arbitrary actual feeds, orders of the output leg and levels. -/
namespace MSSC.Edition2.Profile.Fixed
noncomputable section
open MSSC.Edition2.Dense MSSC.Edition2.Dense.Contraction

variable {D : Design} {c digit : ℕ} (F : Fixed D c digit)

def reserve (n : ℕ) := 64 * (F.dispatchSpace n + 2^n + 1)
def duration (k n : ℕ) := F.dispatchTime k n * 2^(2*Rounds.h n)

def Worker (k : ℕ) : Prop :=
  ∀ {I : Type} {S : Scope I} {s : I → Sample D},
    (∀ i, (s i).N = F.base.N) → (∀ i, (s i).height k ^ 2 ≤ (s i).n) →
    Reads S (fun i => (s i).i) → Reads S (fun i => (s i).l) →
    Reads S (fun i => (s i).j) → Poly S.n (fun i => (s i).n) →
    ∀ (l : Leg) {X Y Z : I → Parcel.Feed}, Parcel.Source S (fun i => (s i).n) X →
    Parcel.Source S (fun i => (s i).n) Y → Parcel.Source S (fun i => (s i).n) Z →
    ∀ {B : I → ℕ}, Reads S B → Poly S.n B → (∀ i, 0 < B i) →
    (∀ i, Evidence.Admissible (s i).n (B i) (X i) (Y i) (Z i)) →
    ∀ {dest : I → ℕ}, Reads S S.h → Reads S dest →
    (∀ i, 80 ≤ S.h i) → (∀ i j, j < 80 → S.data i j = 0) →
    (∀ i, S.h i + F.reserve (s i).n ≤ dest i) →
    ∃ f, Increment S dest (fun i => 2^(s i).n) (fun i => F.duration k (s i).n) f ∧
      ∀ i j, 0 ≤ f i j ∧ (0 < f i j ↔
        Evidence.Hit (s i).n (s i).i (s i).j l (X i) (Y i) (Z i) j)

end
end MSSC.Edition2.Profile.Fixed
