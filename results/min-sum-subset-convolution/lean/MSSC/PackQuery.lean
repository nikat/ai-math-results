import MSSC.PackTargetSum
import MSSC.PackContractionRoles

/-! Physical inputs use mask destinations. Each query supplies a
separate destination for its cell and offset. -/
namespace MSSC.Edition2.Dense
open Block MSSC.Edition2.Suffix Contraction Parcel

variable {m d r : Nat} {p : Sheet m d r} {w : Parcel p}

structure Query (w : Parcel p) where
  z : Target w
  dest : Nat
  data : Int × Int

structure Queries (w : Parcel p) where
  n : Nat
  get : Fin n → Query w

def mask (X : Feed) (j : Nat) : Feed :=
  fun i => ((X i).1,if i=j then (X i).2 else 0)

def Parcel.xsAt (w : Parcel p) (X : Feed) : Bundle p.A w.v.b :=
  ⟨w.xLen,w.left X,w.A⟩

def Parcel.ysAt (w : Parcel p) (Y : Feed) : Bundle p.B w.v.b :=
  ⟨w.yLen,w.right Y,w.B⟩

theorem Parcel.xs_mask (w : Parcel p) (X : Feed) (j : Nat) :
    ((w.xsAt X).select j).list = w.xs (mask X j) := by
  apply congrArg List.ofFn
  funext a
  simp only [Bundle.select,Bundle.gate,xsAt,left,mask]
  by_cases eq : w.A a = j <;> simp [eq]

theorem Parcel.ys_mask (w : Parcel p) (Y : Feed) (j : Nat) :
    ((w.ysAt Y).select j).list = w.ys (mask Y j) := rfl

namespace Queries
variable (q : Queries w) (X Y : Feed) (e : Nat)

def zsAt : Bundle p.C w.v.b :=
  ⟨q.n,fun i => (q.get i).z.record (q.get i).data,fun i => (q.get i).dest⟩

theorem layer : Layer q.zsAt.list w.v.D (w.v.X+w.v.Y) := by
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  exact ⟨(q.get i).z.cap,(q.get i).z.weight⟩

def job : Contraction p.A p.B p.C :=
  ⟨w.v.b,w.v.D,e,w.xsAt X,w.ysAt Y,q.zsAt,w.v.X,w.v.Y,
    Nat.le_add_right ..,w.layerX X,w.layerY Y,q.layer⟩

theorem indexedX : (q.job X Y e).indexed .x (2^w.v.n) := fun _ => Pattern.first_lt ..
theorem indexedY : (q.job X Y e).indexed .y (2^w.v.n) := fun _ => Pattern.second_lt ..
theorem indexedZ {L : Nat} (h : ∀ i, (q.get i).dest < L) : (q.job X Y e).indexed .z L := h

end Queries

namespace Query
variable (q : Query w)

def loc (l : Leg) (b : Target.Occ w) :=
  match l with
  | .x => q.z.A b
  | .y => q.z.B b
  | .z => q.dest

def contribution (Q : Nat) (X Y : Feed) (l : Leg) (j : Nat) (b : Target.Occ w) :=
  if q.loc l b = j then q.z.amount Q X Y q.data b else 0

def select (j : Nat) : Query w :=
  ⟨q.z,q.dest,q.data.1,if q.dest=j then q.data.2 else 0⟩

theorem maskX (Q : Nat) (X Y : Feed) (j : Nat) (b : Target.Occ w) :
    q.z.amount Q (mask X j) Y q.data b = q.contribution Q X Y .x j b := by
  by_cases e : q.z.A b = j <;> simp [Target.amount,mask,contribution,loc,e]

theorem maskY (Q : Nat) (X Y : Feed) (j : Nat) (b : Target.Occ w) :
    q.z.amount Q X (mask Y j) q.data b = q.contribution Q X Y .y j b := by
  by_cases e : q.z.B b = j <;> simp [Target.amount,mask,contribution,loc,e]

theorem maskZ (Q : Nat) (X Y : Feed) (j : Nat) (b : Target.Occ w) :
    (q.select j).z.amount Q X Y (q.select j).data b = q.contribution Q X Y .z j b := by
  by_cases e : q.dest = j <;> simp [Target.amount,select,contribution,loc,e]

end Query
end MSSC.Edition2.Dense
