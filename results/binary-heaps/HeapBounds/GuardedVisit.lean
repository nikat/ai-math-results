import HeapBounds.PlainVisit

/-!
# Vacant root and guard invariants

The result has the original keys plus the one free key. Each branch
keeps the old root above the chosen side, or uses a comparison to find
the new root. The two guarded cases may have different winning sides.
-/
namespace HeapBounds.HeldVisit
open HeapBounds.Shuffle HeapBounds.Shuffle.Early HeapBounds.Seven
open HeapBounds.EarlyProgram HeapBounds.MarkedBuild
noncomputable section

abbrev Finish (v : Val) (S : Word) (P : Tree → Prop) (d : ℕ) (keys : Word)
    (k : Heap → Prog) := ∀ z, Valid v d z → z.keys.Perm keys → Check v S P (k z)

variable {v : Val} {S : Word} {P : Tree → Prop}
    {a b z : Heap} {d x y : ℕ} {m : Mark} {k : Heap → Prog}

theorem Finish.reorder {s t : Word} (f : Finish v S P d s k) (p : t.Perm s) :
    Finish v S P d t k := fun z valid perm => f z valid (perm.trans p)

theorem Finish.place {s : Word} (f : Finish v S P (d+1) s k)
    (l : Valid v d a) (r : Valid v d b) (u : v a.root ≤ v x) (w : v b.root ≤ v x)
    (ne : Recorded v d a b m) (perm : (x :: (a.keys ++ b.keys)).Perm s) :
    Check v S P (k (.node x m a b)) :=
  f _ (.node l r u w ne) (by rw [Heap.keys_node]; exact perm)

theorem promoted (h : z.keys.Perm (y :: a.descKeys)) :
    (a.root :: (z.keys ++ b.keys)).Perm (y :: (a.keys ++ b.keys)) :=
  ((h.append_right _).cons _).trans (List.Perm.swap _ _ _)

theorem promoted_swap (h : z.keys.Perm (y :: a.descKeys)) :
    (a.root :: (b.keys ++ z.keys)).Perm (y :: (a.keys ++ b.keys)) :=
  (List.perm_append_comm.cons _).trans (promoted h)

theorem directed_valid
    (side : Plain v 3 a) (other : Valid v 3 b) (dir : v b.root ≤ v a.root)
    (ia : a.keys ⊆ S) (iy : y ∈ S)
    (f : Finish v S P 4 (y :: (a.keys ++ b.keys)) k) :
    Check v S P (directed y a b k) := by
  unfold directed
  apply ordinary_valid side ia iy
  intro ret t u
  cases ret with
  | high =>
    obtain ⟨p,h,r,up⟩ := u.high
    exact f.place h.valid other (by rw [r]; exact up) (dir.trans up)
      (by change v b.root ≤ v t.root; rw [r]; exact dir) ((p.append_right _).cons _)
  | low =>
    obtain ⟨p,h,r⟩ := u.low
    exact f.place h other r dir trivial (promoted p)
  | issue => exact False.elim (by have := u.issue.2.2.1; omega)

theorem retained (caseB : Bool)
    (guard : v b.root ≤ v a.root) (other : Valid v 3 b)
    (hd : Plain v 3 z) (put : Valid v 3 (z.set a.root))
    (ordered : openDirected z) (wins : v b.root ≤ v y) (dir : if caseB then crown v z ≤ v b.root else v b.root ≤ crown v z)
    (eq : z.root = y) (perm : z.keys.Perm (y :: a.descKeys))
    (ia : a.root ∈ S) (iy : y ∈ S)
    (f : Finish v S P 4 (y :: (a.keys ++ b.keys)) k) :
    Check v S P (greater y a.root
      (k (.node y (if caseB then .E1 else .E0) (z.set a.root) b))
      (k (.node a.root (if caseB then .E1 else .E0) z b))) := by
  have ne : Recorded v 3 z b (if caseB then .E1 else .E0) := by
    have le : v b.root ≤ v z.root := eq.symm ▸ wins
    cases caseB <;> exact ⟨le,dir,rfl,ordered⟩
  have nr : Recorded v 3 (z.set a.root) b (if caseB then .E1 else .E0) := by
    have le : v b.root ≤ v (z.set a.root).root := by cases z <;> exact guard
    have cr := crown_set v z a.root 2 hd
    cases caseB
    · exact ⟨le,by rw [cr]; exact dir,rfl,openDirected_set _ ordered⟩
    · exact ⟨le,by rw [cr]; exact dir,rfl,openDirected_set _ ordered⟩
  apply check_gt iy ia
  · intro win
    have core : (z.set a.root).keys.Perm a.keys := by
      rw [Heap.keys_set]
      rw [Heap.keys,eq] at perm
      exact (List.Perm.cons_inv perm).cons _
    exact f.place put other (by cases z <;> exact win.le) (guard.trans win.le)
      nr ((core.append_right _).cons _)
  · intro lose
    exact f.place hd.valid other (by rw [eq]; exact lose) guard ne (promoted perm)

theorem guard_valid (caseB : Bool)
    (side : Plain v 3 a) (other : Valid v 3 b) (guard : v b.root ≤ v a.root)
    (dir : if caseB then crown v a ≤ v b.root else v b.root ≤ crown v a)
    (ia : a.keys ⊆ S) (ib : b.root ∈ S) (iy : y ∈ S)
    (f : Finish v S P 4 (y :: (a.keys ++ b.keys)) k) :
    Check v S P (guardFill y caseB a b k) := by
  unfold guardFill
  apply ordinary_valid side ia iy
  intro ret t u
  cases ret with
  | high =>
    have p : t.keys.Perm (y :: a.descKeys) := by simpa using u.perm
    have eq : t.root = y := u.info.2.1
    obtain ⟨valid,cr,ordered⟩ := u.info.2.2.2 rfl
    have same : if caseB then crown v t ≤ v b.root else v b.root ≤ crown v t := by
      rw [cr]; exact dir
    have test (wins : v b.root ≤ v y) :=
      retained caseB guard other u.info.1 valid ordered wins same eq p (ia a.mem) iy f
    simp only [ite_true]
    split
    · rename_i yes
      apply check_gt ib iy
      · intro win
        exact f.place other u.info.1.valid guard (by rw [eq]; exact win.le.trans guard)
          (by change v t.root ≤ v b.root; rw [eq]; exact win.le) (promoted_swap p)
      · intro le
        simpa only [yes,ite_true] using test le
    · rename_i no
      have a' : v b.root ≤ crown v t := by simpa [no] using same
      have b' := u.info.1.crown_le
      rw [eq] at b'
      simpa [no] using test (a'.trans b')
  | low =>
    obtain ⟨p,h,r⟩ := u.low
    simp only [reduceCtorEq,ite_false]
    split
    · rename_i yes
      have m := u.info.2.2 rfl
      exact f.place other h guard r
        (by change v t.root ≤ v b.root; rw [m]; simpa [yes] using dir) (promoted_swap p)
    · rename_i no
      have m := u.info.2.2 rfl
      exact f.place h other r guard
        (by change v b.root ≤ v t.root; rw [m]; simpa [no] using dir) (promoted p)
  | issue => exact False.elim (by have := u.issue.2.2.1; omega)

end
end HeapBounds.HeldVisit
#print axioms HeapBounds.HeldVisit.guard_valid
