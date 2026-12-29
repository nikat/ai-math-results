import HeapBounds.HeldJoint

/-!
# Splitting a ready partner after a real build transcript

In a ready fifteen whose direction was lost, the promotion that lost it
also removes all comparisons between the surviving sevens. We prove this
from the actual placement and recover the two independent order families
on every reachable cut.
-/
namespace HeapBounds.HeldVisit.Partner
open HeapBounds.Shuffle HeapBounds.Shuffle.Early HeapBounds.Seven
open HeapBounds.EarlyProgram HeapBounds.MarkedBuild
noncomputable section

def both (e : Obs) (l : Word) : Prop := e.left ∈ l ∧ e.right ∈ l

def isolated (a : Ready) (e : Obs) : Prop :=
  a.known = false → e.left ≠ a.root → e.right ≠ a.root →
    both e a.first.keys ∨ both e a.other.keys

def placementCut (w u : Block) (h : Log) (a : Ready) : Prop :=
  ∀ e, e ∈ h ∨ both e w.keys ∨ both e u.keys ∨
      e.left = w.root ∨ e.right = w.root → isolated a e

theorem localCut {x : ℕ} {w u z : Block} {g : Log}
    (d : Align x w g z) {l : Log} (extra : ∀ e ∈ l, e.left = w.root) :
    placementCut w u (g ++ l) ⟨w.root,z,u,false⟩ := by
  intro e he _ left right
  have incl : x :: below7 w ⊆ z.keys := fun _ hi => d.perm.mem_iff.mpr hi
  rcases he with hl | ht | ht | ht | ht
  · rcases List.mem_append.mp hl with j|j
    · exact .inl ((d.uses.sub incl) e j)
    · exact False.elim (left (extra e j))
  · exact .inl ⟨incl (List.mem_cons_of_mem _ ((List.mem_cons.mp ht.1).resolve_left left)),
      incl (List.mem_cons_of_mem _ ((List.mem_cons.mp ht.2).resolve_left right))⟩
  · exact .inr ht
  · exact False.elim (left ht)
  · exact False.elim (right ht)

theorem placed (v : Val) (x : ℕ) (w u : Block) :
    ∃ a m, Executes (fun k => align7 x w (fun z => placeReady x w u z k)) v m a ∧
      placementCut w u m a := by
  obtain ⟨z,l,pre,d⟩ := align7_edges v x w
  let f := placeReady x w u
  by_cases known : z.known
  · have a : f z = fun k => greater x w.root (k ⟨x,{z with root := w.root},u,true⟩)
        (k ⟨w.root,z,u,false⟩) := by funext k; simp only [f,placeReady,known,ite_true]
    by_cases win : v x > v w.root
    · have ok : Executes (f z) v [⟨w.root,x,false⟩] ⟨x,{z with root := w.root},u,true⟩ := by
        rw [a]
        exact (Executes.ret _ _).gt win _
      exact ⟨_,_,pre.seq (f := f) ok,fun _ _ => by simp [isolated]⟩
    · have ok : Executes (f z) v [⟨w.root,x,true⟩] ⟨w.root,z,u,false⟩ := by
        rw [a]
        exact (Executes.ret _ _).le win _
      exact ⟨_,_,pre.seq (f := f) ok,localCut d (by simp)⟩
  · have ok : Executes (f z) v [] ⟨w.root,z,u,false⟩ := by
      have a : f z = fun k => k ⟨w.root,z,u,false⟩ := by funext k; simp [f,placeReady,known]
      rw [a]
      exact Executes.ret _ _
    exact ⟨_,_,pre.seq (f := f) ok,localCut d (by simp)⟩

theorem placedBoth (v : Val) (x : ℕ) (a b : Block) :
    ∃ u m, Executes (fillReady x a b) v m u ∧
      ∀ e, e ∈ m ∨ both e a.keys ∨ both e b.keys → isolated u e := by
  by_cases win : v a.root > v b.root
  · obtain ⟨u,l,e,d⟩ := placed v x a b
    refine ⟨u,_,e.gt win _,?_⟩
    intro t h
    apply d
    rw [List.mem_cons] at h
    rcases h with (rfl|m)|m|m
    · exact .inr (.inr (.inr (.inr rfl)))
    · exact .inl m
    · exact .inr (.inl m)
    · exact .inr (.inr (.inl m))
  · obtain ⟨u,l,e,d⟩ := placed v x b a
    refine ⟨u,_,e.le win _,?_⟩
    intro t h
    apply d
    rw [List.mem_cons] at h
    rcases h with (rfl|m)|m|m
    · exact .inr (.inr (.inr (.inl rfl)))
    · exact .inl m
    · exact .inr (.inr (.inl m))
    · exact .inr (.inl m)

theorem placedReady (v : Val) (a : ReadyInput) :
    ∃ z h, Executes a.make v h z ∧ ∀ e ∈ h, isolated z e := by
  obtain ⟨i,l,f,bi,_⟩ := a.a.build v
  obtain ⟨j,r,g,bj,_⟩ := a.b.build v
  obtain ⟨z,m,e,d⟩ := placedBoth v a.x i j
  refine ⟨z,_,f.seq (f := fun i k => a.b.make fun j => fillReady a.x i j k)
    (g.seq (f := fillReady a.x i) e),?_⟩
  intro t ht
  simp only [List.mem_append] at ht
  apply d
  rcases ht with x|x|x
  · exact .inr (.inl (bi.uses _ x))
  · exact .inr (.inr (bj.uses _ x))
  · exact .inl x

variable {i : Inventory31} {z : Staged} {h : Log} {v : Val}

theorem partIsolated (e : Executes i.make v h z)
    (t : Obs) (mem : t ∈ withinSide (opposite (tag z.held.keys)) h) :
    isolated z.ready t := by
  obtain ⟨d,l,f,a,_⟩ := orientTwo_build i.a i.b v
  obtain ⟨b,r,g,parts⟩ := placedReady v i.partner
  let k := fun (m : Duo) (t : Staged → Prog) => i.partner.make (fun y => t ⟨i.x,i.y,m,y⟩)
  have q : Executes (k d) v r ⟨i.x,i.y,d,b⟩ :=
    ⟨fun j => g.out (fun y => j ⟨i.x,i.y,d,y⟩),fun j => g.log (fun y => j ⟨i.x,i.y,d,y⟩)⟩
  have run : Executes i.make v (l++r) ⟨i.x,i.y,d,b⟩ := f.seq (f := k) q
  have same := (trace_stop e (fun _ => .nil)).symm.trans (trace_stop run (fun _ => .nil))
  obtain ⟨rfl,rfl⟩ := unique_return e run (by rw [same])
  obtain ⟨mem,side⟩ := List.mem_filter.mp mem
  rcases List.mem_append.mp mem with j|j
  · have d' : tag d.keys t.left = true := tag_on _ _ (a.uses t j).1
    change opposite (tag d.keys) t.left = true at side
    simp [opposite,d'] at side
  · exact parts t j

theorem trim {a b r : ℕ} {w : Word} (edge : Above h a b)
    (c : Compatible (r :: w) h) (ne : a ≠ r) :
    Above (withoutKey r h) a b := by
  have other {i j : ℕ} (e : Above h i j) (hi : i ≠ r) : j ≠ r := by
    intro eq
    have z := e.correct c
    simp [eq,List.idxOf_cons_ne _ hi.symm] at z
  induction edge with
  | refl x => exact .refl x
  | yes e => exact .yes (by simp [withoutKey,e,ne,other (.yes e) ne])
  | no e => exact .no (by simp [withoutKey,e,ne,other (.no e) ne])
  | trans f _ a b => exact .trans (a ne) (b (other f ne))

theorem localize {a b : ℕ} {s : Side} (edge : Above h a b)
    (sep : Internal s h) (l : s a = true) : Above (withinSide s h) a b ∧ s b = true := by
  induction edge with
  | refl x => exact ⟨.refl x,l⟩
  | yes e => exact ⟨.yes (List.mem_filter.mpr ⟨e,l⟩),(sep _ e).symm.trans l⟩
  | no e =>
    have k := (sep _ e).trans l
    exact ⟨.no (List.mem_filter.mpr ⟨e,k⟩),k⟩
  | trans _ _ f g =>
    obtain ⟨e,p⟩ := f l
    obtain ⟨m,q⟩ := g p
    exact ⟨.trans e m,q⟩

def core (z : Staged) (h : Log) :=
  withoutKey z.ready.root (withinSide (opposite (tag z.held.keys)) h)

def lane (z : Staged) := tag z.ready.first.keys
def L (z : Staged) (h : Log) := orders z.ready.first.keys (withinSide (lane z) (core z h))
def R (z : Staged) (h : Log) :=
  orders z.ready.other.keys (withinSide (opposite (lane z)) (core z h))

theorem readyNodup (u : Prepared z h) : z.ready.keys.Nodup := by
  have nd := u.labels.symm.nodup List.nodup_range
  exact (List.nodup_append.mp (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2).2.1

theorem readyDisjoint (u : Prepared z h) :
    List.Disjoint z.ready.first.keys z.ready.other.keys := by
  intro i hi hj
  exact (List.nodup_append.mp (List.nodup_cons.mp (readyNodup u)).2).2.2 i hi i hj rfl

theorem internal (e : Executes i.make v h z) (u : Prepared z h)
    (lost : z.ready.known = false) : Internal (lane z) (core z h) := by
  intro t ht
  obtain ⟨mem,ne⟩ := List.mem_filter.mp ht
  simp only [Bool.and_eq_true,bne_iff_ne] at ne
  rcases partIsolated e t mem lost ne.1 ne.2 with l|r
  · exact (tag_on _ _ l.1).trans (tag_on _ _ l.2).symm
  · exact (tag_off (readyDisjoint u) _ r.1).trans (tag_off (readyDisjoint u) _ r.2).symm

theorem leftFamily (z : Staged) (h : Log) : Family (lane z) true 7 (L z h) :=
  orders_family _ (tag_on _) rfl

theorem rightFamily (u : Prepared z h) : Family (lane z) false 7 (R z h) :=
  orders_family _ (tag_off (readyDisjoint u)) rfl

variable {p : Prog} (e : Executes i.make v h z) (u : Prepared z h) (seen : Seen 31 p h)

include e in
theorem support (lost : z.ready.known = false) :
    (u.frame seen).held.V = pool (L z h) (R z h) := by
  have eq : (u.frame seen).held.V = orders (z.ready.first.keys ++ z.ready.other.keys)
      (core z h) := (u.frame seen).partner_residual
  rw [eq,orders_split (tag_on _) (tag_off (readyDisjoint u)) (internal e u lost)]
  rfl

include e u seen in
theorem maxima (lost : z.ready.known = false) :
    Top (L z h) z.ready.first.root ∧ Top (R z h) z.ready.other.root := by
  let d := u.frame seen
  obtain ⟨w,hw⟩ := d.existsOrders.2
  have hh : w.head? = some z.ready.root := d.maxU _ hw
  cases w with
  | nil => simp at hh
  | cons j w =>
    simp at hh
    subst j
    have c := ((mem_orders _).mp hw).2
    have ex := (List.nodup_cons.mp (readyNodup u)).1
    have l : z.ready.first.root ≠ z.ready.root :=
      fun eq => ex (eq ▸ (List.mem_append_left _ (List.mem_cons_self :
        z.ready.first.root ∈ z.ready.first.keys)))
    have r : z.ready.other.root ≠ z.ready.root :=
      fun eq => ex (eq ▸ (List.mem_append_right _ (List.mem_cons_self :
        z.ready.other.root ∈ z.ready.other.keys)))
    have sep := internal e u lost
    constructor
    · apply top_of_paths
      intro j hj
      have edge := u.ready_part.l.cover.dominates j (List.mem_cons_of_mem _ hj)
      exact (localize (trim edge c l) sep (tag_on _ _ List.mem_cons_self)).1
    · apply top_of_paths
      intro j hj
      have edge := u.ready_part.r.cover.dominates j (List.mem_cons_of_mem _ hj)
      have sep' : Internal (opposite (lane z)) (core z h) := by
        intro t ht; simp only [opposite,sep t ht]
      have off : opposite (lane z) z.ready.other.root = true := by
        unfold opposite lane
        rw [tag_off (readyDisjoint u) _ List.mem_cons_self]
        rfl
      exact (localize (trim edge c r) sep' off).1

open Finset

def winsR (z : Staged) (w : Word) : Prop :=
  w.idxOf z.ready.other.root ≤ w.idxOf z.ready.first.root

instance (z : Staged) : DecidablePred (winsR z) := fun w => by unfold winsR; infer_instance

include e in
theorem fair_child (lost : z.ready.known = false) :
    2 * ((u.frame seen).held.V.filter (winsR z)).card = (u.frame seen).held.V.card := by
  have a : Family (opposite (lane z)) true 7 (R z h) := opposite_family (rightFamily u)
  have b : Family (opposite (lane z)) false 7 (L z h) := opposite_family (leftFamily z h)
  obtain ⟨l,r⟩ := maxima e u seen lost
  have eq : (pool (R z h) (L z h)).filter (winsR z) =
      (pool (R z h) (L z h)).filter (fun w => w.head? = some z.ready.other.root) := by
    apply filter_congr
    intro w hw
    obtain ⟨m,n⟩ := head_iff a b r l w hw
    exact m.trans n
  rw [support e u seen lost,pool_flip (leftFamily z h) (rightFamily u),eq]
  have c := chosen_count a b r l
  omega

theorem remove_filter {A : Orders} {x : ℕ} (t : Top A x)
    (P : Word → Prop) [DecidablePred P] :
    (A.filter P).card = ((residual A x).filter fun w => P (x :: w)).card := by
  have fill : A.filter (fun w => w.head? = some x) = A := filter_true_of_mem t
  have eq : A = (residual A x).image (x :: ·) := fill.symm.trans (residual_image _ _)
  nth_rw 1 [eq]
  rw [filter_image,card_image_of_injective _ (cons_injective x)]

theorem remove_top {A : Orders} {x : ℕ} (t : Top A x) :
    A.card = (residual A x).card :=
  (congrArg Finset.card (filter_true_of_mem t)).symm.trans (head_card _ _)

include e in
theorem fair (lost : z.ready.known = false) :
    2 * ((u.frame seen).U.filter (winsR z)).card = (u.frame seen).U.card := by
  let d := u.frame seen
  have top : Top d.U z.ready.root := d.maxU
  have ex := (List.nodup_cons.mp (readyNodup u)).1
  have l : z.ready.root ≠ z.ready.first.root :=
    fun eq => ex (eq.symm ▸ (List.mem_append_left _ (List.mem_cons_self :
      z.ready.first.root ∈ z.ready.first.keys)))
  have r : z.ready.root ≠ z.ready.other.root :=
    fun eq => ex (eq.symm ▸ (List.mem_append_right _ (List.mem_cons_self :
      z.ready.other.root ∈ z.ready.other.keys)))
  rw [remove_filter top,remove_top top]
  have eq : (d.held.V.filter fun w => winsR z (z.ready.root :: w)) = d.held.V.filter (winsR z) := by
    apply filter_congr
    intro w _
    simp [winsR,List.idxOf_cons_ne _ l,List.idxOf_cons_ne _ r]
  change 2 * (d.held.V.filter fun w => winsR z (z.ready.root :: w)).card = d.held.V.card
  rw [eq]
  exact fair_child e u seen lost

end
end HeapBounds.HeldVisit.Partner
#print axioms HeapBounds.HeldVisit.Partner.support
#print axioms HeapBounds.HeldVisit.Partner.fair
