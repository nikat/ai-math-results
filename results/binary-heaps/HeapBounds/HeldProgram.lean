import HeapBounds.MarkedReady

/-!
# The held comparison prefix

Build two sevens without using their parent key, expose the larger root,
and attach a ready fifteen. The resulting transcript determines the two
maxima and exactly the separation conditions in the early comparison
calculation. The four seven-key inputs can come from different sites.
-/
namespace HeapBounds.MarkedBuild
open HeapBounds.Shuffle HeapBounds.Shuffle.Early HeapBounds.Seven
open HeapBounds.OrdinaryFifteen HeapBounds.EarlyProgram HeapBounds.Inventory.Lower
open HeapBounds.Inventory.Lower.Fifteen
noncomputable section

structure Duo where
  win : Block
  alt : Block

def Duo.keys (a : Duo) := a.win.keys ++ a.alt.keys

structure Oriented (d : Duo) (h : Log) : Prop where
  uses : Inside d.keys h
  first : BEdges h d.win
  second : BEdges h d.alt
  larger : Above h d.win.root d.alt.root
  split : ∀ e ∈ h, e.left ≠ d.win.root → e.right ≠ d.win.root →
    (e.left ∈ below7 d.win ∧ e.right ∈ below7 d.win) ∨
    (e.left ∈ d.alt.keys ∧ e.right ∈ d.alt.keys)

theorem orient {l r h : Log} {a b : Block} (u : Built l a) (z : Built r b)
    (s : l ⊆ h) (t : r ⊆ h) (gt : Above h a.root b.root)
    (part : ∀ e ∈ h, e ∈ l ∨ e ∈ r ∨
      (e.left = a.root ∧ e.right = b.root) ∨ (e.left = b.root ∧ e.right = a.root)) :
    Oriented ⟨a,b⟩ h := by
  have ia : a.root ∈ a.keys ++ b.keys := List.mem_append_left _ List.mem_cons_self
  have ib : b.root ∈ a.keys ++ b.keys := List.mem_append_right _ List.mem_cons_self
  refine ⟨?_,u.edges.sub s,z.edges.sub t,gt,?_⟩
  · intro e he
    rcases part e he with j|j|⟨f,g⟩|⟨f,g⟩
    · exact ⟨List.mem_append_left _ (u.uses _ j).1,List.mem_append_left _ (u.uses _ j).2⟩
    · exact ⟨List.mem_append_right _ (z.uses _ j).1,List.mem_append_right _ (z.uses _ j).2⟩
    · exact ⟨f.symm ▸ ia,g.symm ▸ ib⟩
    · exact ⟨f.symm ▸ ib,g.symm ▸ ia⟩
  · intro e he ne ne'
    rcases part e he with j|j|⟨f,g⟩|⟨f,g⟩
    · exact .inl ⟨(List.mem_cons.mp (u.uses _ j).1).resolve_left ne,
        (List.mem_cons.mp (u.uses _ j).2).resolve_left ne'⟩
    · exact .inr (z.uses _ j)
    · exact False.elim (ne f)
    · exact False.elim (ne' g)

def orientTwo (a b : SevenInput) : Cmd Duo := fun k =>
  a.make fun j => b.make fun m =>
    greater j.root m.root (k ⟨j,m⟩) (k ⟨m,j⟩)

def SevenInput.view (a : SevenInput) (v : Val) :=
  Seven.build [v a.x,v a.a,v a.b,v a.i,v a.j,v a.s,v a.t]

theorem seven_kind {a : SevenInput} {v : Val} {l : Log} {t : Block}
    (run : Executes a.make v l t) : kind t = kind (a.view v) := by
  let k : Block → Prog := fun b => .pure (leaf (kind b))
  obtain ⟨z,e,r,_⟩ := fill7_spec a.x a.a a.b a.i a.j a.s a.t k v
  have p := (run.out k).symm.trans r
  have eq : kind t = kind z := by simpa [k,Prog.run,leaf] using p
  rw [eq,SevenInput.view,← e]
  rfl

theorem orientTwo_build (a b : SevenInput) (v : Val) :
    ∃ d h, Executes (orientTwo a b) v h d ∧ Oriented d h ∧
      d.keys.Perm (a.keys ++ b.keys) ∧
      [kind d.win,kind d.alt].Perm [kind (a.view v),kind (b.view v)] := by
  obtain ⟨u,l,f,s,p⟩ := a.build v
  obtain ⟨w,r,g,t,q⟩ := b.build v
  let choose := fun (j m : Block) (k : Duo → Prog) =>
    greater j.root m.root (k ⟨j,m⟩) (k ⟨m,j⟩)
  by_cases win : v u.root > v w.root
  · have cmp : Executes (choose u w) v [⟨w.root,u.root,false⟩] ⟨u,w⟩ :=
      (Executes.ret _ _).gt win _
    refine ⟨_,_,f.seq (f := fun i k => b.make (fun j => choose i j k))
      (g.seq (f := choose u) cmp),?_,p.append q,?_⟩
    · apply orient s t (fun _ he => by simp [he]) (fun _ he => by simp [he]) (.no (by simp))
      intro e he
      simp only [List.mem_append,List.mem_singleton] at he
      rcases he with a|a|rfl
      · exact .inl a
      · exact .inr (.inl a)
      · exact .inr (.inr (.inr ⟨rfl,rfl⟩))
    · rw [← seven_kind f,← seven_kind g]
  · have cmp : Executes (choose u w) v [⟨w.root,u.root,true⟩] ⟨w,u⟩ :=
      (Executes.ret _ _).le win _
    refine ⟨_,_,f.seq (f := fun i k => b.make (fun j => choose i j k))
      (g.seq (f := choose u) cmp),?_,List.perm_append_comm.trans (p.append q),?_⟩
    · apply orient t s (fun _ he => by simp [he]) (fun _ he => by simp [he]) (.yes (by simp))
      intro e he
      simp only [List.mem_append,List.mem_singleton] at he
      rcases he with a|a|rfl
      · exact .inr (.inl a)
      · exact .inl a
      · exact .inr (.inr (.inl ⟨rfl,rfl⟩))
    · rw [← seven_kind f,← seven_kind g]
      exact .swap _ _ _

structure Inventory31 where
  x : ℕ
  y : ℕ
  a : SevenInput
  b : SevenInput
  partner : ReadyInput

structure Staged where
  x : ℕ
  y : ℕ
  held : Duo
  ready : Ready

def Inventory31.labels (i : Inventory31) := i.y :: i.x :: ((i.a.keys ++ i.b.keys) ++ i.partner.keys)

def Inventory31.make (i : Inventory31) : Cmd Staged := fun k =>
  orientTwo i.a i.b fun d => i.partner.make fun u => k ⟨i.x,i.y,d,u⟩

def Inventory31.picked (i : Inventory31) (v : Val) :=
  kind (i.a.view v) = 2 ∧ kind (i.b.view v) = 2

def Staged.labels (z : Staged) := z.y :: z.x :: (z.held.keys ++ z.ready.keys)

structure Prepared (z : Staged) (h : Log) : Prop where
  labels : z.labels.Perm (List.range 31)
  held : ∃ l, Oriented z.held l ∧ ∃ r, Finished z.ready r ∧
    ∀ e, e ∈ h ↔ e ∈ l ∨ e ∈ r

theorem staged_build (i : Inventory31) (v : Val) (lab : i.labels.Perm (List.range 31)) :
    ∃ z h, Executes i.make v h z ∧ Prepared z h ∧
      (i.picked v → kind z.held.win = 2 ∧ kind z.held.alt = 2) := by
  obtain ⟨d,l,f,a,p,types⟩ := orientTwo_build i.a i.b v
  obtain ⟨u,r,g,b,q⟩ := i.partner.build v
  let k := fun (m : Duo) (t : Staged → Prog) => i.partner.make (fun y => t ⟨i.x,i.y,m,y⟩)
  have e : Executes (k d) v r ⟨i.x,i.y,d,u⟩ :=
    ⟨fun j => g.out (fun y => j ⟨i.x,i.y,d,y⟩),fun j => g.log (fun y => j ⟨i.x,i.y,d,y⟩)⟩
  refine ⟨⟨i.x,i.y,d,u⟩,l++r,?_,
    ⟨(((p.append q).cons _).cons _).trans lab,⟨l,a,r,b,fun _ => List.mem_append⟩⟩,?_⟩
  · change Executes (fun t => orientTwo i.a i.b (fun m => k m t)) v (l++r) ⟨i.x,i.y,d,u⟩
    exact f.seq (f := k) e
  intro picked
  have one (j : ℕ) (hj : j ∈ [kind d.win,kind d.alt]) : j = 2 := by
    simpa [picked.1,picked.2] using types.mem_iff.mp hj
  exact ⟨one _ List.mem_cons_self,one _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

def tag (l : Word) : Side := fun i => decide (i ∈ l)

theorem tag_on (l : Word) : Shuffle.Pure (tag l) true l :=
  fun _ hi => decide_eq_true hi

theorem tag_off {l r : Word} (dis : List.Disjoint l r) : Shuffle.Pure (tag l) false r :=
  fun _ hi => decide_eq_false (fun e => dis e hi)

namespace Prepared
variable {z : Staged} {h : Log} (u : Prepared z h)
include u

theorem disjoint : List.Disjoint z.held.keys z.ready.keys := by
  have nd := u.labels.symm.nodup List.nodup_range
  intro i hi hj
  exact (List.nodup_append.mp (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2).2.2 i hi i hj rfl

theorem inner : List.Disjoint (below7 z.held.win) z.held.alt.keys := by
  have nd := u.labels.symm.nodup List.nodup_range
  have t : z.held.keys.Nodup :=
    (List.nodup_append.mp (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2).1
  intro i hi hj
  exact (List.nodup_append.mp (List.nodup_cons.mp t).2).2.2 i hi i hj rfl

theorem inside : Inside (z.held.keys ++ z.ready.keys) h := by
  obtain ⟨_,a,_,b,part⟩ := u.held
  intro e he
  rcases (part e).mp he with hl|hr
  · exact ⟨List.mem_append_left _ (a.uses e hl).1,List.mem_append_left _ (a.uses e hl).2⟩
  · exact ⟨List.mem_append_right _ (b.uses e hr).1,List.mem_append_right _ (b.uses e hr).2⟩

theorem separated : Internal (tag z.held.keys) h := by
  obtain ⟨_,a,_,b,part⟩ := u.held
  intro e he
  rcases (part e).mp he with hl|hr
  · exact (tag_on _ _ (a.uses e hl).1).trans (tag_on _ _ (a.uses e hl).2).symm
  · exact (tag_off u.disjoint _ (b.uses e hr).1).trans
      (tag_off u.disjoint _ (b.uses e hr).2).symm

theorem held_part : Oriented z.held (withinSide (tag z.held.keys) h) := by
  obtain ⟨l,a,r,b,part⟩ := u.held
  have eq (e) : e ∈ withinSide (tag z.held.keys) h ↔ e ∈ l := by
    rw [withinSide,List.mem_filter,part]
    constructor
    · rintro ⟨hl|hr,side⟩
      · exact hl
      · rw [tag_off u.disjoint _ (b.uses _ hr).1] at side
        contradiction
    · exact fun hl => ⟨.inl hl,tag_on _ _ (a.uses _ hl).1⟩
  have f : l ⊆ withinSide (tag z.held.keys) h := fun {e} => (eq e).mpr
  exact ⟨fun e he => a.uses _ ((eq e).mp he),a.first.sub f,a.second.sub f,
    weaken a.larger f,fun e he => a.split e ((eq e).mp he)⟩

theorem ready_part : REdges (withinSide (opposite (tag z.held.keys)) h) z.ready := by
  obtain ⟨_,_,_,b,part⟩ := u.held
  apply b.edges.sub
  intro e he
  exact List.mem_filter.mpr ⟨(part e).mpr (.inr he),
    by simp only [opposite,tag_off u.disjoint _ (b.uses _ he).1,Bool.not_false]⟩

theorem below : Internal (tag (below7 z.held.win))
    (withoutKey z.held.win.root (withinSide (tag z.held.keys) h)) := by
  intro e he
  obtain ⟨e',both⟩ := List.mem_filter.mp he
  simp only [Bool.and_eq_true,bne_iff_ne] at both
  rcases u.held_part.split e e' both.1 both.2 with l|r
  · exact (tag_on _ _ l.1).trans (tag_on _ _ l.2).symm
  · exact (tag_off u.inner _ r.1).trans (tag_off u.inner _ r.2).symm

theorem roots :
    Untouched z.x h ∧ Untouched z.y h := by
  have nd := u.labels.symm.nodup List.nodup_range
  have nx := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
  have ny := (List.nodup_cons.mp nd).1
  exact ⟨fun e he => ⟨fun h => nx (h ▸ (u.inside e he).1),fun h => nx (h ▸ (u.inside e he).2)⟩,
    fun e he => ⟨fun h => ny (List.mem_cons_of_mem _ (h ▸ (u.inside e he).1)),
      fun h => ny (List.mem_cons_of_mem _ (h ▸ (u.inside e he).2))⟩⟩

def frame {p : Prog} (seen : Seen 31 p h) : Frame p h where
  x := z.x
  y := z.y
  t := z.held.win.root
  u := z.ready.root
  six := below7 z.held.win
  seven := z.held.alt.keys
  v := z.ready.first.keys ++ z.ready.other.keys
  s := tag z.held.keys
  r := tag (below7 z.held.win)
  seen := seen
  length6 := rfl
  length7 := rfl
  lengthV := rfl
  labels := u.labels
  freeX := u.roots.1
  freeY := u.roots.2
  sideT := tag_on _
  sideU := tag_off u.disjoint
  side6 := tag_on _
  side7 := tag_off u.inner
  separate := u.separated
  belowT := u.below
  maxT := by
    have t := u.held_part
    apply top_of_paths
    intro i hi
    rcases List.mem_append.mp hi with a|b
    · exact t.first.cover.dominates _ (List.mem_cons_of_mem _ a)
    · exact .trans t.larger (t.second.cover.dominates _ b)
  maxU := top_of_paths (fun _ hi => u.ready_part.cover.dominates _ (List.mem_cons_of_mem _ hi))

def groups {p : Prog} (seen : Seen 31 p h) : Groups (u.frame seen) where
  a := z.held.win.first
  b := z.held.win.other
  sibling := z.held.alt.root
  parts := .rfl
  topA := (u.held_part.first.l.sub (fun _ he => (List.mem_filter.mp he).1)).cover
  topB := (u.held_part.first.r.sub (fun _ he => (List.mem_filter.mp he).1)).cover
  topS := (u.held_part.second.sub (fun _ he => (List.mem_filter.mp he).1)).cover

end Prepared

def Staged.insert (z : Staged) (next : Block → Prog) : Prog :=
  greater z.held.win.first.root z.held.win.other.root
    (down7 z.x z.held.win.first z.held.win.other next)
    (down7 z.x z.held.win.other z.held.win.first next)

def Staged.ordinary (z : Staged) (k : Next) :=
  greater z.ready.root z.held.win.root k.partner
    (z.insert (regular z.x z.held.win.root z.held.alt.root k))

def Staged.changed (z : Staged) (k : Next) :=
  greater z.ready.root z.held.win.root k.partner
    (z.insert (early z.x z.held.win.root z.held.alt.root k))

namespace Prepared
variable {z : Staged} {h : Log} (u : Prepared z h) {p : Prog} (seen : Seen 31 p h)
include u seen

theorem output (k : Next) {σ : Ranks 31} (hs : σ ∈ paths 31 p h) :
    (z.ordinary k).run (value σ) = (z.changed k).run (value σ) :=
  (pointwise (u.frame seen) (u.groups seen) k hs).output

theorem saved (k : Next) :
    (∑ σ ∈ paths 31 p h, (((z.ordinary k).cost (value σ) : ℝ) -
      (z.changed k).cost (value σ))) / (paths 31 p h).card = 1/58 :=
  program_gain (u.frame seen) (u.groups seen) k

end Prepared

/-- Supply a reachable prefix from the actual four seven-key builds.
The only label obligation is the permutation of the input sites. -/
theorem reach {i : Inventory31} {z : Staged} {h : Log} {σ : Ranks 31}
    (exec : Executes i.make (value σ) h z) (u : Prepared z h) (k : Staged → Prog) :
    Seen 31 (i.make k) h := by
  refine ⟨σ,by rw [exec.log]; exact List.prefix_append _ _,?_⟩
  intro e he
  have incl (a : ℕ) (ha : a ∈ z.held.keys ++ z.ready.keys) : a < 31 :=
    List.mem_range.mp (u.labels.mem_iff.mp
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)))
  exact ⟨incl _ (u.inside _ he).1,incl _ (u.inside _ he).2⟩

theorem stage_gain (i : Inventory31) (lab : i.labels.Perm (List.range 31))
    (σ : Ranks 31) (k : Staged → Next) :
    ∃ z h, Executes i.make (value σ) h z ∧ Prepared z h ∧
      (i.picked (value σ) → kind z.held.win = 2 ∧ kind z.held.alt = 2) ∧
      let p := i.make (fun t => t.changed (k t))
      Seen 31 p h ∧
      (∀ τ ∈ paths 31 p h, (z.ordinary (k z)).run (value τ) = (z.changed (k z)).run (value τ)) ∧
      (∑ τ ∈ paths 31 p h, (((z.ordinary (k z)).cost (value τ) : ℝ) -
        (z.changed (k z)).cost (value τ))) / (paths 31 p h).card = 1/58 := by
  obtain ⟨z,h,e,u,marks⟩ := staged_build i (value σ) lab
  have s := reach e u (fun t => t.changed (k t))
  exact ⟨z,h,e,u,marks,s,fun _ ht => u.output s _ ht,u.saved s _⟩

end
end HeapBounds.MarkedBuild

#print axioms HeapBounds.MarkedBuild.Prepared.frame
#print axioms HeapBounds.MarkedBuild.stage_gain
