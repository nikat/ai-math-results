import MSSC.PackBundleAccess

/-! All three orientations of a contraction have one cost and one
upper limit on the temporary array. -/
namespace MSSC.Edition2.Dense
open CyclicBank Sparse MSSC.Edition2.Suffix

structure Contraction (a b c : Nat) where
  m : Nat
  d : Nat
  e : Nat
  x : Bundle a m
  y : Bundle b m
  z : Bundle c m
  u : Nat
  v : Nat
  cap : u+v ≤ d
  left : Layer x.list d u
  right : Layer y.list d v
  back : Layer z.list d (u+v)

namespace Contraction
variable {a b c K J digit : Nat} (t : Contraction a b c)
    (Z : CyclicBank.Plan a b c K J digit)

def first : Contraction b c a :=
  ⟨t.m,t.d,t.e,t.y,t.z.flip t.d,t.x.flip t.d,t.v,t.d-(t.u+t.v),by have := t.cap;omega,
    t.right,by rw [Bundle.flip_list];exact layer_dual t.back,
    by rw [Bundle.flip_list,show t.v+(t.d-(t.u+t.v)) = t.d-t.u by have := t.cap;omega]
       exact layer_dual t.left⟩

def second : Contraction c a b :=
  ⟨t.m,t.d,t.e,t.z.flip t.d,t.x,t.y.flip t.d,t.d-(t.u+t.v),t.u,by have := t.cap;omega,
    by rw [Bundle.flip_list];exact layer_dual t.back,t.left,
    by rw [Bundle.flip_list,show t.d-(t.u+t.v)+t.u = t.d-t.v by have := t.cap;omega]
       exact layer_dual t.right⟩

def writes := Bundle.writes t.x t.y t.z (2^t.e) Z.T t.d

def call (base : Nat) : Task a b :=
  ⟨t.m,t.d,t.e,base,base+3*t.x.n,base+3*t.x.n+3*t.y.n+7,t.u,t.v,t.x.list,t.y.list⟩

def price (digit J : Nat) := charged digit J (t.call 0)+t.x.n+t.y.n+t.z.n

def peak (digit J K base : Nat) :=
  base+3*t.x.n+3*t.y.n+3*t.z.n+7+footprint digit J K (t.call 0)+1

theorem cost (base : Nat) :
    time digit J (t.call base) + (t.writes Z).length = t.price digit J := by
  simp only [writes,Bundle.length,time,Task.D,call,Bundle.list,List.length_ofFn,price]
  rw [← Nat.add_assoc]
  rfl

theorem room {base high : Nat} (reg : 80 ≤ base) (bound : t.peak digit J K base ≤ high) :
    Room Z (t.call base) base high := by
  refine ⟨reg,Nat.le_refl _,?_,?_,?_⟩
  · simp only [call,Bundle.list,List.length_ofFn,Nat.le_refl]
  · simp only [call,Bundle.list,List.length_ofFn,Nat.le_refl]
  · unfold peak at bound
    change base+3*t.x.n+3*t.y.n+7+footprint digit J K (t.call 0) < high
    omega

theorem first_price : t.first.price digit J = t.price digit J := by
  change charged digit J (t.call 0)+t.y.n+t.z.n+t.x.n = _ + _ + _ + _
  ac_rfl

theorem second_price : t.second.price digit J = t.price digit J := by
  change charged digit J (t.call 0)+t.z.n+t.x.n+t.y.n = _ + _ + _ + _
  ac_rfl

theorem first_peak (base : Nat) : t.first.peak digit J K base = t.peak digit J K base := by
  change base+3*t.y.n+3*t.z.n+3*t.x.n+7+footprint digit J K (t.call 0)+1 = _
  unfold peak
  omega

theorem second_peak (base : Nat) : t.second.peak digit J K base = t.peak digit J K base := by
  change base+3*t.z.n+3*t.x.n+3*t.y.n+7+footprint digit J K (t.call 0)+1 = _
  unfold peak
  omega

end Contraction
end MSSC.Edition2.Dense
