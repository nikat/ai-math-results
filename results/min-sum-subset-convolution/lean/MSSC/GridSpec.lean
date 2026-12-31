import MSSC.GridValid

/-! It suffices to prepare the offset lists. Addresses on the input
axes determine the signed values and the histogram width. -/
namespace MSSC.RAM.Flow.GridK
open Covering Covering.Bundle Kron FuseK DonorK

variable {p d n β k q H W L y a b z : Nat} {f g h : Table n} {ρ : Roles} {m : Mem}
    {ι κ : Type} (as : List ι) (bs : List κ)
    (X : ι → Nat × Nat) (Y : κ → Nat × Nat) (A : ι → κ → HistK.Point p d)

structure Tables (H W y a b z : Nat) (m : Mem) : Prop where
  la : 80 ≤ a
  lb : 80 ≤ b
  sa : a+2*as.length ≤ y
  sb : b+2*bs.length ≤ y
  out : y ≤ z
  far : Addr H W (z+3*(as.length*bs.length))
  left : QuotaK.Tape m a (SweepK.pairs (as.map X))
  right : QuotaK.Tape m b (SweepK.pairs (bs.map Y))
  fit : ∀ i ∈ as, Data W ((X i).1 : Int) ∧ Data W ((X i).2 : Int)

theorem image_of_axes (fallback : Word p d) (prep : AxisK.Prepared β k q f g h ρ m)
    (hk : k ≤ β) (bits : AxisK.digits n β q+4 ≤ W) (sep : 135*2^n ≤ y)
    (size : Data W ↑(p^d : Nat)) (len : as.length*bs.length ≤ 2^L)
    (idx : ∀ i ∈ as, ∀ j ∈ bs, (index (A i j).1).val = (X i).1+(Y j).1)
    (axes : OnAxes as bs X Y A β k f g h ρ)
    (rd : Tables as bs X Y H W y a b z m) :
    let G := expand as bs X Y a b z m fallback
    Image H W L (AxisK.digits n β q) y m G ∧ G.items = as.flatMap fun i => bs.map (A i) := by
  have exact := exact_of_axes as bs X Y A prep hk bits sep size idx axes
  have valid := sound_of_axes as bs X Y A prep hk len axes
  exact ⟨exact.image as bs X Y A fallback rd.la rd.lb rd.sa rd.sb rd.out rd.far rd.left
    rd.right rd.fit valid,exact.items as bs X Y A fallback⟩

end MSSC.RAM.Flow.GridK
