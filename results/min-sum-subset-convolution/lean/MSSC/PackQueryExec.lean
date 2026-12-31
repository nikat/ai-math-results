import MSSC.PackQueryAccess

/-! Full execution from the order, matrix, feeds and offset programs.
Enumeration and query records need no initial scratch contents. -/
namespace MSSC.Edition2.Dense.Parcel
open Block Contraction RAM RAM.Flow

variable {m d r K J digit : Nat} {p : Sheet m d r}

def compactEnd (w : Parcel p) (base : Nat) := base+2*w.candidates+1

def invoice (w : Parcel p) (a : Back) (o : Output) (X Y : Feed) (e digit J : Nat) :=
  w.candidates + ((a.queries o w).job X Y e).price digit J

def temporary (w : Parcel p) (a : Back) (o : Output) (X Y : Feed) (e digit J K base : Nat) :=
  ((a.queries o w).job X Y e).peak digit J K (w.compactEnd base)

theorem compact_le (w : Parcel p) (a : Back) (o : Output) (X Y : Feed) (e digit J K base : Nat) :
    w.compactEnd base ≤ w.temporary a o X Y e digit J K base := by
  unfold temporary Contraction.peak
  omega

variable {I : Type} {S : Scope I} {w : I → Parcel p} {a : I → Back}
    {X Y : I → Feed} {e dest H : I → Nat} {Z : CyclicBank.Plan p.A p.B p.C K J digit}

theorem Input.update (h : Input S w)
    (first : Source S (fun i => (w i).v.n) X)
    (second : Source S (fun i => (w i).v.n) Y)
    (back : Back.Input S (fun i => (w i).v.n) (fun i => (w i).v.cellCount) a)
    (width : Reads S e) (cap : Poly S.n e)
    (format : p.Format) (bin : Sparse.Binary Z) (kernel : Z.T = p.L.T.tensor)
    (o : Output) (l : Leg)
    (area : Contraction.Array S dest (fun i => Back.size o (w i).v l) H)
    (enough : ∀ i, (w i).temporary (a i) o (X i) (Y i) (e i) digit J K (S.h i) ≤ dest i) :
    ∃ out, Write (S.grow H) out (fun i => (w i).invoice (a i) o (X i) (Y i) (e i) digit J) ∧
      Effect S dest (fun i => Back.size o (w i).v l)
        (fun i => ((a i).queries o (w i)).result (X i) (Y i) (e i) l) out := by
  let top := fun i => (w i).compactEnd (S.h i)
  have start : Reads S top :=
    (area.start.add ((Reads.const _ 2).mul h.candidates)).add (.const _ 1)
  have hi (i : I) : top i ≤ dest i := Nat.le_trans (compact_le ..) (enough i)
  have lo (i : I) : S.h i ≤ top i := by unfold top compactEnd;omega
  obtain ⟨mid,build,frame,kept⟩ := h.compact area.start (H:=top) (fun _ => Nat.le_refl _)
  let D := (S.grow top).update mid
  let ext : Extends S D id := ⟨id,fun _ _ => rfl,fun _ => rfl,lo,
    fun i j hj => frame i j (.inl hj)⟩
  have reg (i : I) : 80 ≤ top i := Nat.le_trans (area.reg i) (lo i)
  have above (i j : Nat) := Nat.le_add_right i j
  have edge (i : I) (j : Nat) : mid i (dest i + j) = S.data i (dest i + j) :=
    frame i _ (.inr (Nat.le_trans (hi i) (above ..)))
  have space : Contraction.Array D dest (fun i => Back.size o (w i).v l) H := by
    refine ⟨start.grow ext,area.output.grow ext,area.len.grow ext,area.room,reg,?_,?_⟩
    · intro i j lt
      exact (frame i j (.inl (Nat.lt_of_lt_of_le lt (area.reg _)))).trans (area.init _ _ lt)
    · obtain ⟨b,B,bound⟩ := area.bound
      exact ⟨b,B,fun i j hj => Nat.le_trans (Nat.le_of_eq (congrArg Int.natAbs (edge i j))) (bound i j hj)⟩
  have ready : Ready D w := ⟨h.grow ext,kept⟩
  have z := ready.queries (back.grow ext h.task.masks) o
  obtain ⟨out,cmd,eff⟩ := ready.input.collect (X:=X) (Y:=Y)
    (Source.grow (X:=X) first ext h.task.masks) (Source.grow (X:=Y) second ext h.task.masks)
    z (width.grow ext) cap format bin kernel l space enough
    (fun i => (a i).indexed o _ _ _ _ _)
  have next := build.grow (H:=H) (fun i => Nat.le_trans (hi i)
    (Nat.le_trans (Nat.le_add_right ..) (area.room i)))
  refine ⟨out,next.seq cmd,?_,?_⟩
  · intro i j hj
    exact (eff.1 i j hj).trans (congrArg (·+_) (edge i j))
  · intro i j hj
    rcases hj with l|r
    · exact (eff.2 i j (.inl (Nat.lt_of_lt_of_le l (lo i)))).trans (frame _ _ (.inl l))
    · exact (eff.2 i j (.inr r)).trans
        (frame _ _ (.inr (Nat.le_trans (hi i) (Nat.le_trans (Nat.le_add_right ..) r))))

end MSSC.Edition2.Dense.Parcel
