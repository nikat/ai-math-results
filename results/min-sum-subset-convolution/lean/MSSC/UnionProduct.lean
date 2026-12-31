import MSSC.Transform
import MSSC.UnionMasks
import MSSC.AddressAlgebra

/-! The dense operation at an ordinary-suffix transform position. After
inversion a pair contributes exactly at its union. At the requested
weight this is equivalent to a disjoint cut. -/
namespace MSSC.Suffix
open Mask
variable {n : Nat}

def down (f : Addr n → Int) (s : Addr n) : Int :=
  addressSum n (fun a => if subset a s then f a else 0)

theorem Cube.atMask_zeta (x : Cube n) (s : Addr n) :
    x.zeta.atMask s = down x.atMask s := by
  induction x with
  | leaf x => cases s; rfl
  | fork l h il ih =>
    cases s with
    | cons b s =>
      cases b
      · change l.zeta.atMask s = _
        rw [il]
        simp [down,addressSum,subset,Cube.atMask,sum_zero]
      · change (Cube.zip (· + ·) h.zeta l.zeta).atMask s = _
        rw [Cube.atMask_zip,il,ih]
        simp [down,addressSum,subset,Cube.atMask,Int.add_comm]

def unionSum (f g : Addr n → Int) (s : Addr n) :=
  addressSum n fun a => addressSum n fun b =>
    if s = union a b then f a * g b else 0

theorem down_linear (s : Addr n) {m : Nat} (F : Addr m → Addr n → Int) :
    down (fun a => addressSum m (fun b => F b a)) s =
      addressSum m (fun b => down (F b) s) := by
  unfold down
  rw [sum_swap m n (fun b a => if subset a s then F b a else 0)]
  apply congrArg (addressSum n)
  funext a
  cases subset a s <;> simp [sum_zero]

theorem down_pair (a b s : Addr n) (v : Int) :
    down (fun u => if u = union a b then v else 0) s =
      if subset a s && subset b s then v else 0 := by
  unfold down
  rw [← subset_union, ← sum_ite (union a b) (fun u => if subset u s then v else 0)]
  apply congrArg (addressSum n)
  funext u
  by_cases e : u = union a b <;> simp [e]

theorem down_unionSum (f g : Addr n → Int) (s : Addr n) :
    down (unionSum f g) s = down f s * down g s := by
  unfold unionSum
  rw [down_linear s (fun a u => addressSum n fun b =>
    if u = union a b then f a * g b else 0)]
  unfold down
  rw [sum_mul]
  apply congrArg (addressSum n)
  funext a
  rw [show addressSum n (fun u => if subset u s then addressSum n
      (fun b => if u = union a b then f a * g b else 0) else 0) = _ from
    down_linear s (fun b u => if u = union a b then f a * g b else 0)]
  apply congrArg (addressSum n)
  funext b
  rw [down_pair]
  cases subset a s <;> cases subset b s <;> simp

def Cube.convolve (x y : Cube n) : Cube n :=
  (zip (· * ·) x.zeta y.zeta).mobius

theorem Cube.convolve_eq (x y : Cube n) :
    x.convolve y = init n (unionSum x.atMask y.atMask) := by
  have e : zip (· * ·) x.zeta y.zeta = (init n (unionSum x.atMask y.atMask)).zeta := by
    apply ext
    intro s
    simp only [atMask_zip,atMask_zeta,show (init n (unionSum x.atMask y.atMask)).atMask =
      unionSum x.atMask y.atMask from funext (atMask_init _ _),down_unionSum]
  rw [convolve,e,mobius_zeta]

def layer (u : Nat) (f : Addr n → Int) := fun a => if weight a = u then f a else 0

def cutSum (u v : Nat) (f g : Addr n → Int) (s : Addr n) :=
  addressSum n fun a => addressSum n fun b =>
    if s = union a b ∧ disjoint a b ∧ weight a = u ∧ weight b = v then f a * g b else 0

theorem restricted_union (u v : Nat) (f g : Addr n → Int) (s : Addr n)
    (hs : weight s = u+v) :
    unionSum (layer u f) (layer v g) s = cutSum u v f g s := by
  apply congrArg (addressSum n)
  funext a
  apply congrArg (addressSum n)
  funext b
  by_cases ha : weight a = u
  · by_cases hb : weight b = v
    · by_cases eq : s = union a b
      · simp [layer,ha,hb,eq,restricted_pair a b s ha hb hs eq.symm]
      · simp [eq]
    · simp [layer,hb]
  · simp [layer,ha]

theorem suffix_correct (u v : Nat) (f g : Addr n → Int) (s : Addr n)
    (hs : weight s = u+v) :
    ((Cube.init n (layer u f)).convolve (Cube.init n (layer v g))).atMask s =
      cutSum u v f g s := by
  rw [Cube.convolve_eq,Cube.atMask_init,
    show (Cube.init n (layer u f)).atMask = layer u f from funext (Cube.atMask_init _ _),
    show (Cube.init n (layer v g)).atMask = layer v g from funext (Cube.atMask_init _ _)]
  exact restricted_union u v f g s hs

end MSSC.Suffix
