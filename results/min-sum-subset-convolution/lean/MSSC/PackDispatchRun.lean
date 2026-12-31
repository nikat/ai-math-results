import MSSC.PackDispatchRead

/-! An entire trial on a fixed order. Both variable-length loops
reuse the same temporary interval. The destination is independent
of the current second mask, row number and batch size. -/
namespace MSSC.Edition2.Dense.Dispatch
open Block Parcel Contraction FloorFilter.Packed

variable {m d r K J digit : Nat} {p : Sheet m d r}

def price (s : Dispatch p) (e len digit J : Nat) :=
  fee s.count fun j => fee (s.batches j) fun k =>
    (s.parcel j k).price e len digit J

def Space (s : Dispatch p) (e len digit J K base dest : Nat) :=
  base ≤ dest ∧ ∀ j k, (s.parcel j k).peak e len digit J K base ≤ dest

variable {I : Type} {S : Scope I} {s : I → Dispatch p}
    {t : I → Trial} {dest H : I → Nat} {Z : CyclicBank.Plan p.A p.B p.C K J digit}

theorem Input.increment (h : Input S s)
    (data : Trial.Input S (fun i => (s i).v.n) (fun i => (s i).v.cellCount) t)
    (format : p.Format) (bin : Sparse.Binary Z) (kernel : Z.T = p.L.T.tensor)
    (o : Output) (l : Leg)
    (space : ∀ i, (s i).Space (FloorFilter.Packed.bits (t i).cs) (t i).cs.length digit J K (S.h i) (dest i)) :
    Increment S dest (fun i => Back.size o (s i).v l)
      (fun i => (s i).price (FloorFilter.Packed.bits (t i).cs) (t i).cs.length digit J)
      (fun i => (t i).result (s i).v o l) := by
  let nc := fun i => (s i).count
  let nb := fun i : Cursor nc => (s i.1).batches i.2
  let ctx := View.pick S nc
  let ctx' := View.pick (S.pick nc) nb
  have idx := h.count.index
  have count : Reads (S.pick nc) nb := (h.view ctx).batches (j:=fun i => i.2) idx
  have streams := (h.view (ctx.trans ctx')).parcel
    (j:=fun i => i.1.2) (k:=fun i => i.2) (idx.view ctx') count.index
  have src := data.grow (ctx.trans ctx').extendsTo
  have body := src.increment (dest:=fun i => dest i.1.1) streams format bin kernel o l
    (fun i => (space i.1.1).2 i.1.2 i.2)
  have inner := Increment.loop (S:=S.pick nc) (k:=nb) (dest:=fun i => dest i.1)
    (L:=fun i => Back.size o (s i.1).v l) count body (fun i => (space i.1).1)
  have outer := Increment.loop (S:=S) (k:=nc) (dest:=dest) (L:=fun i => Back.size o (s i).v l)
    h.count inner (fun i => (space i).1)
  exact outer.congr fun i j => (s i).trial (t i) o l j

theorem Input.update (h : Input S s)
    (data : Trial.Input S (fun i => (s i).v.n) (fun i => (s i).v.cellCount) t)
    (format : p.Format) (bin : Sparse.Binary Z) (kernel : Z.T = p.L.T.tensor)
    (o : Output) (l : Leg)
    (area : Contraction.Array S dest (fun i => Back.size o (s i).v l) H)
    (space : ∀ i, (s i).Space (FloorFilter.Packed.bits (t i).cs) (t i).cs.length digit J K (S.h i) (dest i)) :
    ∃ out, Write (S.grow H) out
      (fun i => (s i).price (FloorFilter.Packed.bits (t i).cs) (t i).cs.length digit J) ∧
      Effect S dest (fun i => Back.size o (s i).v l)
        (fun i => (t i).result (s i).v o l) out :=
  (h.increment data format bin kernel o l space).write area

end MSSC.Edition2.Dense.Dispatch
