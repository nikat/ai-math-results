import MSSC.FusePad

/-! Lift the padded tensor identity to the modular sum of all pairs.
The binary suffix is carried unchanged. -/
namespace MSSC.RAM.Flow.FuseK
open Kron HistK RingK SliceK FoldK

variable {p q s r b n Q u k w A B M L E H W x a c j h β : Nat}
variable {F : Factor p q s r} {T : Tensor3 p q s}

variable {d e J : Nat} {a₀ : Fin p} {b₀ : Fin q} {c₀ : Fin s} {plan : Plan p q s k}

abbrev Raw (p n b d : Nat) := Word p n × Word (2^b) d × Int × Int

def bundle (hk : 0 < k) (a₀ : Fin p) (x : Raw p n b (n/k+1)) :
    Item (p^k) b (n/k+1) := (packWord hk a₀ x.1,x.2)

def rawSum (Q : Nat) (T : Tensor3 p q s) (xs : List (Raw p n b d))
    (ys : List (Raw q n b d)) (z : Word s n) (o : Word (2^b) d) (target : Int) : Int :=
  (xs.map fun x => (ys.map fun y =>
    if ExactFilter.hit Q (x.2.2.1+y.2.2.1-target) ∧ suffixDisjoint x.2.1 y.2.1 o then
      x.2.2.2*y.2.2.2*Tensor.product n (fun i => T (x.1 i) (y.1 i) (z i))
    else 0).sum).sum

variable {xs : List (Raw p n b (n/k+1))} {ys : List (Raw q n b (n/k+1))}

theorem bundle_eq (hk : 0 < k) (one : T a₀ b₀ c₀ = 1) (Q : Nat)
    (z : Word s n) (o : Word (2^b) (n/k+1)) (target : Int) :
    filtered Q (tensorBlock k T) (xs.map (bundle hk a₀)) (ys.map (bundle hk b₀))
      (packWord hk c₀ z) o target = rawSum Q T xs ys z o target := by
  simp only [filtered,rawSum,List.map_map,Function.comp_def,bundle,pack_coeff hk one]

theorem bundle_layer (hk : 0 < k) (a₀ : Fin p) (layer : ∀ e ∈ xs, suffixWeight e.2.1 = A) :
    Layer (xs.map (bundle hk a₀)) A := by
  intro e he
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
  exact layer _ hx

end MSSC.RAM.Flow.FuseK
