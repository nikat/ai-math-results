import MSSC.PackPatternRead

/-! Read all row, address and ordinary suffix digits of two
streams without preparing auxiliary resident lists. -/
namespace MSSC.Edition2
open Kron

variable {I J : Type} {S : Scope I} {T : Scope J} {q : J → I}

theorem Reads.leftFin {a b : I → Nat} {v : ∀ i, Fin (a i*b i)}
    (r : Reads S (fun i => (v i).val)) (u : Reads S b) :
    Reads S (fun i => (Kron.leftFin (v i)).val) := r.div u

theorem Reads.rightFin {a b : I → Nat} {v : ∀ i, Fin (a i*b i)}
    (r : Reads S (fun i => (v i).val)) (u : Reads S b) :
    Reads S (fun i => (Kron.rightFin (v i)).val) := r.mod u

namespace Dense.Parcel
open Block Masks Sparse Combinations Covering.Quota

variable {m d r : Nat} {p : Sheet m d r} {w : I → Parcel p}

structure Input (S : Scope I) (w : I → Parcel p) : Prop where
  task : Pattern.Input S (fun i => (w i).v)
  j : Reads S (fun i => (w i).j)
  u : Reads S (fun i => (w i).u)
  start : Reads S (fun i => (w i).start)

namespace Input
variable (h : Input S w)
include h

theorem view (ctx : View S T q) : Input T (fun i => w (q i)) :=
  ⟨h.task.view ctx,h.j.view ctx,h.u.view ctx,h.start.view ctx⟩

theorem frame : Orbit.Input S (fun i => (w i).q) :=
  h.task.frame h.j fun i => (w i).size

theorem live : Reads S (fun i => (w i).live) := by
  have low : Reads S (fun i => min (w i).q.height (w i).u) :=
    (h.frame.height.ite_le h.u h.frame.height h.u).congr fun i => by
      split
      next e => exact (Nat.min_eq_left e).symm
      next e => exact (Nat.min_eq_right (Nat.le_of_not_ge e)).symm
  have cap : Poly S.n (fun i => min (w i).q.height (w i).u) := by
    apply h.frame.cap.le
    intro i
    exact Nat.le_trans (Nat.min_le_left ..) (Nat.sub_le ..)
  exact (Reads.const S 2).power low cap

theorem addresses : Reads S (fun i => 2^(w i).v.t) := (Reads.const S 2).power h.task.t h.task.T

theorem X : Reads S (fun i => ways (w i).v.D (w i).v.X) :=
  read_ways h.task.d h.task.x h.task.D

theorem Y : Reads S (fun i => ways (w i).v.D (w i).v.Y) :=
  read_ways h.task.d h.task.y h.task.D

theorem fx : Reads S (fun i => p.L.xs.length^(w i).v.b) :=
  (Reads.const _ _).power h.task.b h.task.B

theorem fy : Reads S (fun i => p.L.ys.length^(w i).v.b) :=
  (Reads.const _ _).power h.task.b h.task.B

theorem xLen : Reads S (fun i => (w i).xLen) := ((h.live.mul h.addresses).mul h.fx).mul h.X

theorem yLen : Reads S (fun i => (w i).yLen) := h.fy.mul h.Y

variable {v a : I → Nat}

theorem donor (idx : Reads S v) (adr : Reads S a) (hi : ∀ i, v i < (w i).live) :
    Reads S (fun i => (w i).donor (v i) (a i)) :=
  h.task.z.scatter h.frame.active
    (h.frame.donor (idx.add (h.live.mul h.start)) adr fun i => (w i).row_range (hi i)) h.task.Z

theorem row {k : ∀ i, Fin (w i).live} (idx : Reads S (fun i => (k i).val)) :
    Letters S (fun i => (w i).v.b) (fun i => (w i).row (k i)) :=
  Letters.of_code (v:=fun i => ⟨(k i).val,Nat.lt_of_lt_of_le (k i).isLt (w i).available⟩)
    h.task.b h.task.B idx

end Input
end Dense.Parcel
end MSSC.Edition2
