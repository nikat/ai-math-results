import MSSC.PackWordRead
import MSSC.PackGrowArray

/-! The three columns of a stream have one physical layout. Reads
are required only for indices actually present in the list. -/
namespace MSSC.Edition2.Sparse
open RAM RAM.Flow Kron CyclicBank

variable {p m k d : Nat} (h : 0 < k) (a : Fin p)

def point (d : Nat) (x : Suffix.Record p m) :=
  (slot h a x.1,Suffix.insert d x.2.1 x.2.2.1,x.2.2.2)

def field (x : Nat × Int × Int) (j : Nat) : Int :=
  if j < 1 then x.1 else if j < 2 then x.2.1 else x.2.2

def entry (d : Nat) (xs : List (Suffix.Record p m)) (j : Nat) :=
  if hj : j/3 < xs.length then field (point h a d xs[j/3]) (j%3) else 0

theorem entry_get (xs : List (Suffix.Record p m)) (i : Fin xs.length) {j : Nat} (hj : j < 3) :
    entry h a d xs (3*i.val+j) = field (point h a d (xs.get i)) j := by
  have q : (3*i.val+j)/3 = i.val := by omega
  have r : (3*i.val+j)%3 = j := by omega
  simp only [entry,q,r,dite_eq_left i.isLt,List.get_eq_getElem]

theorem stream {xs : List (Suffix.Record p m)} {mem : Mem} {pos : Nat}
    (stored : ∀ i : Fin xs.length, ∀ j < 3, mem (pos+3*i.val+j) =
      field (point h a d (xs.get i)) j) :
    HistK.Stream mem pos (points h a d xs) := by
  induction xs generalizing pos with
  | nil => trivial
  | cons x xs ih =>
    have e (j : Nat) (lt : j < 3) : mem (pos+j) = field (point h a d x) j := by
      exact stored (⟨0,by simp⟩) j lt
    refine ⟨?_,?_,?_,ih ?_⟩
    · exact e 0 (by decide)
    · exact e 1 (by decide)
    · exact e 2 (by decide)
    · intro i j hj
      have t := stored i.succ j hj
      rw [show pos+3+3*i.val+j = pos+3*(i.val+1)+j by omega]
      exact t

theorem region_stream (xs : List (Suffix.Record p m)) (mem : Mem) (pos d : Nat) :
    HistK.Stream (region mem pos (3*xs.length) (entry h a d xs)) pos (points h a d xs) := by
  apply stream
  intro i j hj
  rw [Nat.add_assoc,region_at _ _ _ (by have := i.isLt;omega),entry_get _ _ _ _ hj]

variable {I : Type} {S : Scope I} {w : I → Nat}
    {x : I → Nat × Int × Int}

structure Triple (S : Scope I) (x : I → Nat × Int × Int) : Prop where
  slot : Reads S (fun i => (x i).1)
  key : Read S (fun i => (x i).2.1)
  value : Read S (fun i => (x i).2.2)

theorem Triple.field_read (r : Triple S x) (j : Reads S w) :
    Read S (fun i => field (x i) (w i)) :=
  (((Read.literal _ 1).sub j).ifPos r.slot
      (((Read.literal _ 2).sub j).ifPos r.key r.value)).congr fun _ => by
    unfold field
    split <;> split <;> first | rfl | omega | (split <;> split <;> first | rfl | omega)

end MSSC.Edition2.Sparse
