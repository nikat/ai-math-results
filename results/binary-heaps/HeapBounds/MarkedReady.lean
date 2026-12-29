import HeapBounds.MarkedBuild

/-!
# Retaining the children of a ready fifteen

The ordinary fifteen-key procedure already returns its code and its tree.
Here the same comparisons return the two marked subtrees as well. This
allows the second insertion to inspect an exposed direction without
repeating the comparison.
-/
namespace HeapBounds.MarkedBuild
open HeapBounds.Shuffle HeapBounds.Shuffle.Early HeapBounds.Seven
open HeapBounds.OrdinaryFifteen HeapBounds.EarlyProgram HeapBounds.Inventory.Lower
open HeapBounds.Inventory.Lower.Fifteen
noncomputable section

abbrev below7 (a : Block) := a.first.keys ++ a.other.keys

def align7 (x : ℕ) (w : Block) (k : Block → Prog) :=
  let keep := down7 x w.first w.other k
  if w.known then keep else
    greater w.first.root w.other.root keep (down7 x w.other w.first k)

structure Align (x : ℕ) (w : Block) (l : Log) (z : Block) : Prop where
  perm : z.keys.Perm (x :: below7 w)
  uses : Inside (x :: below7 w) l
  high : z.known → z.root = x
  cert : ∀ H, l ⊆ H → BEdges H w → BEdges H z ∧
    (z.known = false → Above H w.root z.root) ∧
    (z.known → BEdges H {z with root := w.root})

theorem align_of_down {x a b l z} (d : Down x a b l z) {w : Block}
    (perm : (a.keys ++ b.keys).Perm (below7 w)) {t : Log} (sub : l ⊆ t)
    (use : Inside (x :: below7 w) t)
    (choose : ∀ H, t ⊆ H → BEdges H w → TEdges H a ∧ TEdges H b ∧
      Above H a.root b.root ∧ Above H w.root a.root ∧ Above H w.root b.root) :
    Align x w t z := by
  refine ⟨d.block_perm.trans (perm.cons _),use,fun ok => (d.high ok).1,?_⟩
  intro H incl valid
  obtain ⟨ta,tb,ab,ra,rb⟩ := choose H incl valid
  have c := d.edges H (sub.trans incl) ta tb ab
  refine ⟨c,fun lo => by rw [d.low lo]; exact ra,?_⟩
  intro ok
  exact ⟨c.l,c.r,by change Above H w.root z.first.root; rw [(d.high ok).2]; exact ra,
    by change Above H w.root z.other.root; rw [d.other]; exact rb,c.dir⟩

theorem align7_edges (v : Val) (x : ℕ) (w : Block) :
    ∃ z l, Executes (align7 x w) v l z ∧ Align x w l z := by
  have inside (ans : Bool) : Inside (x :: below7 w) [⟨w.other.root,w.first.root,ans⟩] := by
    simp [Inside,below7,Triple.keys]
  by_cases known : w.known
  · obtain ⟨z,l,e,d⟩ := down7_edges v x w.first w.other
    refine ⟨z,l,by unfold align7; simpa only [known,ite_true] using e,
      align_of_down d .rfl (List.Subset.refl _) (d.uses.sub ?_) ?_⟩
    · exact List.cons_subset_cons _ (List.subset_append_left _ _)
    · exact fun _ _ t => ⟨t.l,t.r,t.dir known,t.fl,t.fr⟩
  · unfold align7
    simp only [known]
    by_cases win : v w.first.root > v w.other.root
    · obtain ⟨z,l,e,d⟩ := down7_edges v x w.first w.other
      refine ⟨z,_,e.gt win _,align_of_down d .rfl (List.subset_cons_of_subset _
        (List.Subset.refl _)) ((inside false).join (d.uses.sub ?_)) ?_⟩
      · exact List.cons_subset_cons _ (List.subset_append_left _ _)
      · exact fun _ sub t => ⟨t.l,t.r,.no (sub List.mem_cons_self),t.fl,t.fr⟩
    · obtain ⟨z,l,e,d⟩ := down7_edges v x w.other w.first
      refine ⟨z,_,e.le win _,align_of_down d List.perm_append_comm
        (List.subset_cons_of_subset _ (List.Subset.refl _)) ((inside true).join (d.uses.sub ?_)) ?_⟩
      · exact List.cons_subset_cons _ (List.subset_append_right _ _)
      · exact fun _ sub t => ⟨t.r,t.l,.yes (sub List.mem_cons_self),t.fr,t.fl⟩

structure Ready where
  root : ℕ
  first : Block
  other : Block
  known : Bool

def Ready.keys (a : Ready) := a.root :: (a.first.keys ++ a.other.keys)
def Ready.tree (a : Ready) := Tree.node a.root (asTree a.first) (asTree a.other)
def Ready.code (a : Ready) :=
  if a.known then dCode (kind a.first) (kind a.other) else uCode (kind a.first) (kind a.other)

structure REdges (h : Log) (a : Ready) : Prop where
  l : BEdges h a.first
  r : BEdges h a.other
  fl : Above h a.root a.first.root
  fr : Above h a.root a.other.root
  dir : a.known → Above h a.first.root a.other.root

theorem REdges.cover {h : Log} {a : Ready} (t : REdges h a) : Covers h a.root a.keys := by
  refine ⟨List.mem_cons_self,?_⟩
  intro i hi
  rcases List.mem_cons.mp hi with rfl|hi
  · exact .refl _
  rcases List.mem_append.mp hi with hl|hr
  · exact .trans t.fl (t.l.cover.dominates _ hl)
  · exact .trans t.fr (t.r.cover.dominates _ hr)

theorem REdges.sub {h g : Log} {a : Ready} (t : REdges h a) (s : h ⊆ g) : REdges g a :=
  ⟨t.l.sub s,t.r.sub s,weaken t.fl s,weaken t.fr s,fun d => weaken (t.dir d) s⟩

def placeReady (x : ℕ) (w u z : Block) (k : Ready → Prog) :=
  let normal := k ⟨w.root,z,u,false⟩
  if z.known then greater x w.root (k ⟨x,{z with root := w.root},u,true⟩) normal
  else normal

def fillReady (x : ℕ) (w u : Block) (k : Ready → Prog) :=
  greater w.root u.root
    (align7 x w (fun z => placeReady x w u z k))
    (align7 x u (fun z => placeReady x u w z k))

theorem coarsen (x : ℕ) (w u : Block) (k : Sink) :
    fillReady x w u (fun r => k r.code r.tree) = fill15 x w u k := by
  have eq (a b : Block) : (fun z => placeReady x a b z (fun r => k r.code r.tree)) =
      (fun z => place x a b z k) := by
    funext z
    rfl
  unfold fillReady
  rw [eq,eq]
  rfl

abbrev inputs (x : ℕ) (w u : Block) := x :: (w.keys ++ u.keys)

structure Placed (x : ℕ) (w u : Block) (m : Log) (a : Ready) : Prop where
  perm : a.keys.Perm (inputs x w u)
  uses : Inside (inputs x w u) m
  edges : ∀ H, m ⊆ H → BEdges H w → BEdges H u → Above H w.root u.root → REdges H a

theorem placement (v : Val) (x : ℕ) (w u : Block) :
    ∃ a m, Executes (fun k => align7 x w (fun z => placeReady x w u z k)) v m a ∧
      Placed x w u m a := by
  obtain ⟨z,l,pre,info⟩ := align7_edges v x w
  let f := placeReady x w u
  have used : Inside (inputs x w u) l := by
    apply info.uses.sub
    exact List.cons_subset_cons _ (fun _ hi =>
      List.mem_append_left _ (List.mem_cons_of_mem _ hi))
  have step (ans : Bool) : Inside (inputs x w u) [⟨w.root,x,ans⟩] := by
    simp [Inside,inputs,Block.keys]
  have perm : (Ready.mk w.root z u false).keys.Perm (inputs x w u) :=
    ((info.perm.append_right _).cons _).trans (List.Perm.swap _ _ _)
  by_cases known : z.known
  · by_cases win : v x > v w.root
    · have ok : Executes (f z) v [⟨w.root,x,false⟩] ⟨x,{z with root := w.root},u,true⟩ := by
        have a : f z = fun k => greater x w.root (k ⟨x,{z with root := w.root},u,true⟩)
            (k ⟨w.root,z,u,false⟩) := by funext k; simp only [f,placeReady,known,ite_true]
        rw [a]
        exact (Executes.ret _ _).gt win _
      refine ⟨_,_,pre.seq (f := f) ok,?_,used.join (step false),?_⟩
      · have p := info.perm
        rw [Block.keys,info.high known] at p
        exact ((((List.Perm.cons_inv p).cons w.root).append_right u.keys).cons x)
      intro H sub ew eu bigger
      have r := (info.cert H (List.subset_append_left _ _ |>.trans sub) ew).2.2 known
      have high : Above H x w.root := .no (sub (by simp))
      exact ⟨r,eu,high,.trans high bigger,fun _ => bigger⟩
    · have ok : Executes (f z) v [⟨w.root,x,true⟩] ⟨w.root,z,u,false⟩ := by
        have a : f z = fun k => greater x w.root (k ⟨x,{z with root := w.root},u,true⟩)
            (k ⟨w.root,z,u,false⟩) := by funext k; simp only [f,placeReady,known,ite_true]
        rw [a]
        exact (Executes.ret _ _).le win _
      refine ⟨_,_,pre.seq (f := f) ok,perm,used.join (step true),?_⟩
      intro H sub ew eu bigger
      have r := (info.cert H (List.subset_append_left _ _ |>.trans sub) ew).1
      refine ⟨r,eu,?_,bigger,by simp⟩
      change Above H w.root z.root
      rw [info.high known]
      exact .yes (sub (by simp))
  · have ok : Executes (f z) v [] ⟨w.root,z,u,false⟩ := by
      have a : f z = fun k => k ⟨w.root,z,u,false⟩ := by
        funext k; simp [f,placeReady,known]
      rw [a]
      exact Executes.ret _ _
    refine ⟨_,_,pre.seq (f := f) ok,perm,by simpa using used,?_⟩
    intro H sub ew eu bigger
    obtain ⟨r,t,_⟩ := info.cert H (by simpa using sub) ew
    exact ⟨r,eu,t (Bool.eq_false_iff.mpr known),bigger,by simp⟩

structure Filled (x : ℕ) (a b : Block) (m : Log) (u : Ready) : Prop where
  perm : u.keys.Perm (inputs x a b)
  uses : Inside (inputs x a b) m
  edges : ∀ H, m ⊆ H → BEdges H a → BEdges H b → REdges H u

theorem ready_edges (v : Val) (x : ℕ) (a b : Block) :
    ∃ u m, Executes (fillReady x a b) v m u ∧ Filled x a b m u := by
  have step (ans : Bool) : Inside (inputs x a b) [⟨b.root,a.root,ans⟩] := by
    simp [Inside,inputs,Block.keys]
  by_cases win : v a.root > v b.root
  · obtain ⟨u,l,e,d⟩ := placement v x a b
    exact ⟨u,_,e.gt win _,d.perm,(step false).join d.uses,fun H sub p q =>
      d.edges H (fun _ f => sub (List.mem_cons_of_mem _ f)) p q
        (.no (sub List.mem_cons_self))⟩
  · obtain ⟨u,l,e,d⟩ := placement v x b a
    have perm : (inputs x b a).Perm (inputs x a b) := List.perm_append_comm.cons x
    exact ⟨u,_,e.le win _,d.perm.trans perm,(step true).join
      (d.uses.sub (fun _ h => perm.mem_iff.mp h)),fun H sub p q =>
      d.edges H (fun _ f => sub (List.mem_cons_of_mem _ f)) q p
        (.yes (sub List.mem_cons_self))⟩

structure SevenInput where
  x : ℕ
  a : ℕ
  b : ℕ
  i : ℕ
  j : ℕ
  s : ℕ
  t : ℕ

def SevenInput.keys (a : SevenInput) := [a.x,a.a,a.i,a.j,a.b,a.s,a.t]
def SevenInput.make (a : SevenInput) := fill7 a.x a.a a.b a.i a.j a.s a.t

theorem SevenInput.build (a : SevenInput) (v : Val) :
    ∃ z h, Executes a.make v h z ∧ Built h z ∧ z.keys.Perm a.keys :=
  fill7_edges v a.x a.a a.b a.i a.j a.s a.t

structure ReadyInput where
  x : ℕ
  a : SevenInput
  b : SevenInput

def ReadyInput.keys (a : ReadyInput) := a.x :: (a.a.keys ++ a.b.keys)
def ReadyInput.make (a : ReadyInput) : Cmd Ready := fun k =>
  a.a.make fun t => a.b.make fun u => fillReady a.x t u k

structure Finished (u : Ready) (h : Log) : Prop where
  uses : Inside u.keys h
  edges : REdges h u

theorem ReadyInput.build (a : ReadyInput) (v : Val) :
    ∃ z h, Executes a.make v h z ∧ Finished z h ∧ z.keys.Perm a.keys := by
  obtain ⟨i,l,f,bi,pi⟩ := a.a.build v
  obtain ⟨j,r,g,bj,pj⟩ := a.b.build v
  obtain ⟨z,m,e,d⟩ := ready_edges v a.x i j
  refine ⟨z,_,f.seq (f := fun i k => a.b.make fun j => fillReady a.x i j k)
    (g.seq (f := fillReady a.x i) e),⟨?_,?_⟩,d.perm.trans ((pi.append pj).cons _)⟩
  · have inside : Inside (inputs a.x i j) (l ++ (r ++ m)) :=
      (bi.uses.sub (fun _ he => List.mem_cons_of_mem _ (List.mem_append_left _ he))).join
        ((bj.uses.sub (fun _ he => List.mem_cons_of_mem _
          (List.mem_append_right _ he))).join d.uses)
    exact inside.sub (fun _ he => d.perm.mem_iff.mpr he)
  · exact d.edges _ (fun _ he => by simp [he]) (bi.edges.sub (fun _ he => by simp [he]))
      (bj.edges.sub (fun _ he => by simp [he]))

end
end HeapBounds.MarkedBuild

#print axioms HeapBounds.MarkedBuild.ReadyInput.build
#print axioms HeapBounds.MarkedBuild.coarsen
