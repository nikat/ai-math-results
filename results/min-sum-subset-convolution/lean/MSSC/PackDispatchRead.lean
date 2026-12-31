import MSSC.PackTrialBound

/-! Both loop counters and the source programs of every batch
are computed from the original pattern and its order. -/
namespace MSSC.Edition2.Dense
open Block Masks Parcel Combinations Covering.Quota Contraction FloorFilter.Packed

variable {m d r K J digit : Nat} {p : Sheet m d r} {I U : Type} {S : Scope I}
    {D : Scope U} {q : U → I} {w : I → Parcel p} {s : I → Dispatch p}
    {t : I → Trial} {dest : I → Nat} {Z : CyclicBank.Plan p.A p.B p.C K J digit}

theorem Trial.Input.increment (h : Trial.Input S (fun i => (w i).v.n)
    (fun i => (w i).v.cellCount) t)
    (data : Parcel.Input S w) (format : p.Format) (bin : Sparse.Binary Z)
    (kernel : Z.T = p.L.T.tensor) (o : Output) (l : Leg)
    (room : ∀ i, (w i).peak (bits (t i).cs) (t i).cs.length digit J K (S.h i) ≤ dest i) :
    Increment S dest (fun i => Back.size o (w i).v l)
      (fun i => (w i).price (bits (t i).cs) (t i).cs.length digit J)
      (fun i => (t i).batch o l (w i)) := by
  refine ⟨h.thin data o l,?_⟩
  intro U D q ctx H area
  exact (h.grow ctx.toExtends).run (data.grow ctx.toExtends) format bin kernel o l area
    fun i => by rw [ctx.same];exact room _

namespace Dispatch

structure Input (S : Scope I) (s : I → Dispatch p) : Prop where
  pat : Pattern.Input S (fun i => (s i).v)
  second : Reads S (fun i => (s i).v.z.j)
  cap : Reads S (fun i => (s i).u)

namespace Input
variable (h : Input S s)
include h

theorem view (ctx : View S D q) : Input D (fun i => s (q i)) :=
  ⟨h.pat.view ctx,h.second.view ctx,h.cap.view ctx⟩

theorem count : Reads S (fun i => (s i).count) := read_ways h.pat.z h.second h.pat.Z

theorem mask {j : ∀ i, (s i).Group} (idx : Reads S (fun i => (j i).val)) :
    Reads S (fun i => (s i).mask (j i)) :=
  read_unrank h.pat.z h.second idx h.pat.Z (fun i => (j i).isLt)

theorem batches {j : ∀ i, (s i).Group} (idx : Reads S (fun i => (j i).val)) :
    Reads S (fun i => (s i).batches (j i)) :=
  let f := h.pat.frame (h.mask (j:=j) idx) (fun i => unrank_lt (j i).isLt)
  (Reads.const _ 2).power (f.height.sub h.cap)
    (f.cap.le (fun _ => Nat.le_trans (Nat.sub_le ..) (Nat.sub_le ..)))

theorem parcel {j : ∀ i, (s i).Group} {k : ∀ i, (s i).Batch (j i)}
    (idx : Reads S (fun i => (j i).val)) (key : Reads S (fun i => (k i).val)) :
    Parcel.Input S (fun i => (s i).parcel (j i) (k i)) :=
  ⟨h.pat,h.mask (j:=j) idx,h.cap,key⟩

end Input
end Dispatch
end MSSC.Edition2.Dense
