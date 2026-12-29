import HeapBounds.ExactReplay

/-!
# The actual conditioning event as a uniform marked draw
-/
namespace HeapBounds.HeldVisit.Posterior
open HeapBounds.Shuffle HeapBounds.Shuffle.Early HeapBounds.Seven
open HeapBounds.EarlyProgram HeapBounds.MarkedBuild Finset
open HeapBounds.Truncation.Concrete
open scoped Classical
noncomputable section
namespace Exact
open HeapBounds.OrdinaryFifteen (down7 put7)

def Different (v : Val) (l : Word) := (l.map v).Nodup

namespace Different
variable {v : Val} {h : Log} {x y : ℕ} {l r : Word}

theorem head (d : Different v (x::l)) (a : y ∈ l) (e : v y ≤ v x) : v x > v y :=
  lt_of_le_of_ne e (fun t => (List.nodup_cons.mp d).1 (List.mem_map.mpr ⟨_,a,t⟩))

theorem tail (d : Different v (x::l)) : Different v l := (List.nodup_cons.mp d).2

theorem sides (d : Different v (l++r)) : Different v l ∧ Different v r := by
  rw [Different,List.map_append,List.nodup_append] at d
  exact ⟨d.1,d.2.1⟩

theorem cross (d : Different v (l++r)) (i : x ∈ l) (j : y ∈ r) (e : v y ≤ v x) : v x > v y := by
  rw [Different,List.map_append,List.nodup_append] at d
  exact lt_of_le_of_ne e (Ne.symm (d.2.2 _ (List.mem_map_of_mem i) _ (List.mem_map_of_mem j)))

theorem dominates (d : Different v (x::l)) (t : Heard v h) (c : Covers h x (x::l)) :
    Higher v x l :=
  fun y hy => d.head hy (Adaptive.Above.le (c.dominates y (List.mem_cons_of_mem _ hy)) t)

theorem at3 {a : Triple} (d : Different v a.keys) (t : Heard v h) (e : TEdges h a) :
    L3 a v :=
  ⟨d.dominates t e.cover, fun j => d.tail.head List.mem_cons_self (Adaptive.Above.le (e.dir j) t)⟩

theorem at7 {w : Block} (d : Different v w.keys) (t : Heard v h) (e : BEdges h w) :
    L7 w v :=
  ⟨d.dominates t e.cover,⟨d.tail.sides.1.at3 t e.l,d.tail.sides.2.at3 t e.r⟩,
    fun j => d.tail.cross List.mem_cons_self List.mem_cons_self (Adaptive.Above.le (e.dir j) t)⟩

theorem at15 {z : Ready} (d : Different v z.keys) (t : Heard v h) (e : REdges h z) :
    L15 z v :=
  ⟨d.dominates t e.cover,⟨d.tail.sides.1.at7 t e.l,d.tail.sides.2.at7 t e.r⟩,
    fun j => d.tail.cross List.mem_cons_self List.mem_cons_self (Adaptive.Above.le (e.dir j) t)⟩

end Different

variable {i : Inventory31} {z : Staged} {h : Log} {σ : Ranks 31}
  (e : Executes i.make (value σ) h z) (u : Prepared z h)

theorem forward {τ : Ranks 31} (t : Heard (value τ) h) (p : z.labels.Perm (List.range 31))
    (parts : Prepared z h) : L31 z (value τ) := by
  have nd : Different (value τ) z.labels := by
    apply List.Nodup.map_on _ (p.symm.nodup List.nodup_range)
    intro i hi j hj a
    rw [value,dite_eq_left (List.mem_range.mp (p.mem_iff.mp hi)),
      value,dite_eq_left (List.mem_range.mp (p.mem_iff.mp hj))] at a
    exact congrArg Fin.val (τ.injective (Fin.ext a))
  obtain ⟨l,held,r,ready,sub⟩ := parts.held
  have tl : Heard (value τ) l := fun _ he => t _ ((sub _).mpr (.inl he))
  have tr : Heard (value τ) r := fun _ he => t _ ((sub _).mpr (.inr he))
  have a := nd.tail.tail.sides.1
  exact ⟨⟨⟨a.sides.1.at7 tl held.first,a.sides.2.at7 tl held.second⟩,
    fun _ => a.cross List.mem_cons_self List.mem_cons_self (Adaptive.Above.le held.larger tl)⟩,
      nd.tail.tail.sides.2.at15 tr ready.edges⟩

include e u in
theorem iff_path (τ : Ranks 31) :
    τ ∈ paths 31 (i.make stop) h ↔ L31 z (value τ) := by
  have pre : h <+: trace (i.make stop) (value σ) := by unfold stop; rw [e.log,trace,List.append_nil]
  rw [mem_paths,replay pre]
  exact ⟨fun a => forward a u.labels u,reverse e _⟩

include e u in
theorem draw : Draw (paths 31 (i.make stop) h) z.labels (L31 z) := by
  have eq : fibre 31 (i.make stop) h = familyOf z.labels (L31 z) := by
    ext w
    constructor
    · intro hw
      obtain ⟨τ,q,rfl⟩ := mem_image.mp hw
      exact (Draw.ok (local31 z) (sorted_word τ)).mpr
        ⟨(word_perm τ).trans u.labels.symm,(iff_path e u τ).mp q⟩
    · intro hw
      obtain ⟨τ,rfl⟩ := word_surjective ((Draw.mem.mp hw).1.trans u.labels)
      exact mem_image.mpr ⟨τ,(iff_path e u τ).mpr ((Draw.ok (local31 z)
        (sorted_word τ)).mp hw).2,rfl⟩
  exact ⟨u.labels.symm.nodup List.nodup_range,local31 z,
    ⟨(View.ambient (u.frame (reach e u stop))).transport
      (((u.frame (reach e u stop)).full_support).symm.trans eq)⟩⟩
end Exact
end
end HeapBounds.HeldVisit.Posterior
#print axioms HeapBounds.HeldVisit.Posterior.Exact.draw
