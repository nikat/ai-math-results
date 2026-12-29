import HeapBounds.HeldSelected

/-!
# Drawing two fully prepared fifteens

The rank assignment on a pair of ordinary rows is conditioned by
the two exact transcripts. The marks retain all inequalities from
the completed insertions. The final key is still unrestricted.
-/
namespace HeapBounds.HeldVisit.Posterior
open HeapBounds.Shuffle HeapBounds.Shuffle.Early HeapBounds.Seven
open HeapBounds.EarlyProgram HeapBounds.MarkedBuild Finset
open HeapBounds.Truncation.Concrete
open scoped Classical
noncomputable section
namespace Exact
open HeapBounds.OrdinaryFifteen (down7 put7)
open Encoding
open Boundary (u d)
open HeapBounds.Truncation.Concrete.Swap

namespace Twin31

structure Input where
  y : ℕ
  left : ReadyInput
  right : ReadyInput

abbrev Pair := Ready × Ready

def Input.keys (i : Input) := i.y :: (i.left.keys ++ i.right.keys)
def Input.build (i : Input) : Cmd Pair :=
  fun k => i.left.make fun a => i.right.make fun b => k (a,b)

def labels (y : ℕ) (t : Pair) := y :: (t.1.keys ++ t.2.keys)

def both (t : Pair) : Condition := fun v => L15 t.1 v ∧ L15 t.2 v

def Built (i : Input) (t : Pair) (h : Log) :=
  (labels i.y t).Perm (List.range 31) ∧ Storage.Sound t.1 ∧ Storage.Sound t.2 ∧
  ∃ l r, h = l ++ r ∧ Finished t.1 l ∧ Finished t.2 r ∧
    (∀ v, L15 t.1 v → Heard v l) ∧ (∀ v, L15 t.2 v → Heard v r)

variable {i : Input} {h : Log} {σ : Ranks 31} {t : Pair}

theorem one (v : Val) (j : ReadyInput) :
    ∃ a l, Executes j.make v l a ∧ Finished a l ∧ a.keys.Perm j.keys ∧
      Storage.Sound a ∧ (∀ u, L15 a u → Heard u l) := by
  obtain ⟨a,l,e,f,p⟩ := j.build v
  obtain ⟨b,m,g,r⟩ := build15 v j
  have same := (trace_stop e (fun _ => .nil)).symm.trans (trace_stop g (fun _ => .nil))
  obtain ⟨rfl,rfl⟩ := unique_return e g (by rw [same])
  refine ⟨a,l,e,f,p,?_,r⟩
  let probe := fun z : Ready => Prog.pure (if Storage.Sound z then .nil else leaf 0)
  have ok : (j.make probe).run v = .nil := by
    apply Storage.ready_sound
    intro x hx
    simp only [probe,hx,ite_true,Prog.run]
  rw [e.out] at ok
  by_contra neg
  simp [probe,neg,Prog.run,leaf] at ok

theorem prepare (v : Val) (lab : i.keys.Perm (List.range 31)) :
    ∃ t h, Executes i.build v h t ∧ Built i t h := by
  obtain ⟨a,l,e,g,p,s,u⟩ := one v i.left
  obtain ⟨b,r,f,k,q,w,j⟩ := one v i.right
  let cont := fun (x : Ready) (k : Pair → Prog) => i.right.make fun y => k (x,y)
  have next : Executes (cont a) v r (a,b) :=
    ⟨fun m => f.out (fun y => m (a,y)),fun m => f.log (fun y => m (a,y))⟩
  exact ⟨(a,b),_,e.seq (f:=cont) next,((p.append q).cons _).trans lab,s,w,
    l,r,rfl,g,k,u,j⟩

theorem distinct (p : (labels i.y t).Perm (List.range 31)) (τ : Ranks 31) :
    Different (value τ) (labels i.y t) := by
  apply List.Nodup.map_on _ (p.symm.nodup List.nodup_range)
  intro i hi j hj a
  rw [value,dite_eq_left (List.mem_range.mp (p.mem_iff.mp hi)),
    value,dite_eq_left (List.mem_range.mp (p.mem_iff.mp hj))] at a
  exact congrArg Fin.val (τ.injective (Fin.ext a))

variable (e : Executes i.build (value σ) h t) (b : Built i t h)

include b in
theorem inside : Inside (List.range 31) h := by
  obtain ⟨p,_,_,l,r,rfl,j,k,_⟩ := b
  exact (j.uses.sub (fun _ hm => p.mem_iff.mp
      (List.mem_cons_of_mem _ (List.mem_append_left _ hm)))).join
    (k.uses.sub (fun _ hm => p.mem_iff.mp
      (List.mem_cons_of_mem _ (List.mem_append_right _ hm))))

include e b in
theorem iff_path (τ : Ranks 31) :
    τ ∈ paths 31 (i.build stop) h ↔ both t (value τ) := by
  have pre : h <+: trace (i.build stop) (value σ) := by unfold stop; rw [e.log,trace,List.append_nil]
  rw [mem_paths,replay pre]
  obtain ⟨p,_,_,l,r,rfl,j,k,u,w⟩ := b
  have nd := (distinct p τ).tail.sides
  exact ⟨fun m => ⟨nd.1.at15 (fun _ hm => m _ (List.mem_append_left _ hm)) j.edges,
    nd.2.at15 (fun _ hm => m _ (List.mem_append_right _ hm)) k.edges⟩,
    fun m => (u _ m.1).append (w _ m.2)⟩

include e b in
theorem draw : Draw (paths 31 (i.build stop) h) (labels i.y t) (both t) := by
  have ok : LocalTo (labels i.y t) (both t) := ((local15 _).both (local15 _)).free _
  have eq : fibre 31 (i.build stop) h = familyOf (labels i.y t) (both t) := by
    ext w
    constructor
    · intro hw
      obtain ⟨τ,q,rfl⟩ := mem_image.mp hw
      exact (Draw.ok ok (sorted_word τ)).mpr
        ⟨(word_perm τ).trans b.1.symm,(iff_path e b τ).mp q⟩
    · intro hw
      obtain ⟨τ,rfl⟩ := word_surjective ((Draw.mem.mp hw).1.trans b.1)
      exact mem_image.mpr ⟨τ,(iff_path e b τ).mpr ((Draw.ok ok (sorted_word τ)).mp hw).2,rfl⟩
  refine ⟨b.1.symm.nodup List.nodup_range,ok,?_⟩
  rw [← eq]
  exact ⟨⟨word,1,fun τ _ => sorted_word τ,fun _ ht => mem_image_of_mem _ ht,
    by intros; rw [conditional_event_card,one_mul]⟩⟩

end Twin31
end Exact
end
end HeapBounds.HeldVisit.Posterior
#print axioms HeapBounds.HeldVisit.Posterior.Exact.Twin31.prepare
#print axioms HeapBounds.HeldVisit.Posterior.Exact.Twin31.draw
