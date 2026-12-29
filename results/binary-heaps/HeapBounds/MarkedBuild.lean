import HeapBounds.EarlyAmbient

/-!
# From marked comparison programs to observed edges

A command has an arbitrary comparison program as continuation. Its proof
records exactly the part of the transcript produced before that continuation.
The edge certificates describe the output using original labels.
-/
namespace HeapBounds.MarkedBuild
open HeapBounds.Shuffle HeapBounds.Shuffle.Early HeapBounds.Seven
open HeapBounds.OrdinaryFifteen HeapBounds.EarlyProgram
open HeapBounds.Inventory.Lower.Fifteen
noncomputable section

abbrev Log := List Obs
abbrev Cmd (A : Type) := (A → Prog) → Prog
abbrev Pair (A : Type) := (A → A → Prog) → Prog

def Inside (l : Word) (h : Log) : Prop := ∀ e ∈ h, e.left ∈ l ∧ e.right ∈ l

theorem Inside.sub {l u : Word} {h : Log} (s : Inside l h) (incl : l ⊆ u) : Inside u h :=
  fun _ he => ⟨incl (s _ he).1,incl (s _ he).2⟩

theorem Inside.join {l : Word} {h g : Log} (s : Inside l h) (t : Inside l g) :
    Inside l (h ++ g) := by
  intro e he
  exact (List.mem_append.mp he).elim (s e) (t e)

theorem weaken {h g : Log} {i j : ℕ} (a : Above h i j) (s : h ⊆ g) : Above g i j := by
  induction a with
  | refl => exact .refl _
  | yes e => exact .yes (s e)
  | no e => exact .no (s e)
  | trans _ _ f k => exact .trans f k

structure Executes {A : Type} (q : Cmd A) (v : Val) (l : Log) (a : A) : Prop where
  out : ∀ k, (q k).run v = (k a).run v
  log : ∀ k, trace (q k) v = l ++ trace (k a) v

namespace Executes
variable {A B : Type} {q : Cmd A} {v : Val} {l : Log} {a : A}

theorem cost (e : Executes q v l a) (k : A → Prog) :
    (q k).cost v = l.length + (k a).cost v := by
  rw [← trace_length,← trace_length,e.log,List.length_append]

theorem ret (x : A) (v : Val) : Executes (fun k => k x) v [] x := ⟨fun _ => rfl,fun _ => rfl⟩

theorem seq {f : A → Cmd B} {m : Log} {b : B}
    (e : Executes q v l a) (u : Executes (f a) v m b) :
    Executes (fun k => q (fun z => f z k)) v (l++m) b := by
  constructor
  · intro k; rw [e.out,u.out]
  · intro k; rw [e.log,u.log,List.append_assoc]

theorem gt {x y : ℕ} (e : Executes q v l a) (t : v x > v y) (r : Cmd A) :
    Executes (fun k => greater x y (q k) (r k)) v (⟨y,x,false⟩ :: l) a := by
  have n : ¬v y ≥ v x := not_le_of_gt t
  constructor
  · intro k; rw [greater_run,ite_eq_left t,e.out]
  · intro k; simp only [greater,trace,test,n,decide_false,ite_false,e.log,List.cons_append]

theorem le {x y : ℕ} (e : Executes q v l a) (t : ¬v x > v y) (r : Cmd A) :
    Executes (fun k => greater x y (r k) (q k)) v (⟨y,x,true⟩ :: l) a := by
  have n : v y ≥ v x := le_of_not_gt t
  constructor
  · intro k; rw [greater_run,ite_eq_right t,e.out]
  · intro k; simp only [greater,trace,test,n,decide_true,ite_true,e.log,List.cons_append]

end Executes

structure TEdges (h : Log) (a : Triple) : Prop where
  l : Above h a.root a.first
  r : Above h a.root a.other
  dir : a.known → Above h a.first a.other

structure BEdges (h : Log) (a : Block) : Prop where
  l : TEdges h a.first
  r : TEdges h a.other
  fl : Above h a.root a.first.root
  fr : Above h a.root a.other.root
  dir : a.known → Above h a.first.root a.other.root

theorem TEdges.cover {h : Log} {a : Triple} (t : TEdges h a) : Covers h a.root a.keys := by
  refine ⟨List.mem_cons_self,?_⟩
  intro i hi
  simp [Triple.keys] at hi
  rcases hi with rfl|rfl|rfl
  · exact .refl _
  · exact t.l
  · exact t.r

theorem BEdges.cover {h : Log} {a : Block} (t : BEdges h a) : Covers h a.root a.keys := by
  refine ⟨List.mem_cons_self,?_⟩
  intro i hi
  rcases List.mem_cons.mp hi with rfl|hi
  · exact .refl _
  rcases List.mem_append.mp hi with hl|hr
  · exact .trans t.fl (t.l.cover.dominates _ hl)
  · exact .trans t.fr (t.r.cover.dominates _ hr)

theorem TEdges.sub {h g : Log} {a : Triple} (t : TEdges h a) (s : h ⊆ g) : TEdges g a :=
  ⟨weaken t.l s,weaken t.r s,fun d => weaken (t.dir d) s⟩

theorem BEdges.sub {h g : Log} {a : Block} (t : BEdges h a) (s : h ⊆ g) : BEdges g a :=
  ⟨t.l.sub s,t.r.sub s,weaken t.fl s,weaken t.fr s,fun d => weaken (t.dir d) s⟩

theorem make3_edges (v : Val) (x a b : ℕ) :
    ∃ t l, Executes (make3 x a b) v l t ∧ t.keys.Perm [x,a,b] ∧
      Inside t.keys l ∧ TEdges l t := by
  by_cases first : v a > v b
  · by_cases win : v x > v a
    · refine ⟨⟨x,a,b,true⟩,_,((Executes.ret _ v).gt win _).gt first _,.refl _,?_,?_⟩
      · simp [Inside,Triple.keys]
      · have f : Above [⟨b,a,false⟩,⟨a,x,false⟩] a b := .no (by simp)
        exact ⟨.no (by simp),.trans (.no (by simp)) f,fun _ => f⟩
    · refine ⟨⟨a,x,b,false⟩,_,((Executes.ret _ v).le win _).gt first _,.swap _ _ _,?_,?_⟩
      · simp [Inside,Triple.keys]
      · exact ⟨.yes (by simp),.no (by simp),by simp⟩
  · by_cases win : v x > v b
    · refine ⟨⟨x,b,a,true⟩,_,((Executes.ret _ v).gt win _).le first _,
        (List.Perm.swap _ _ _).cons x,?_,?_⟩
      · simp [Inside,Triple.keys]
      · have f : Above [⟨b,a,true⟩,⟨b,x,false⟩] b a := .yes (by simp)
        exact ⟨.no (by simp),.trans (.no (by simp)) f,fun _ => f⟩
    · refine ⟨⟨b,x,a,false⟩,_,((Executes.ret _ v).le win _).le first _,
        (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons x),?_,?_⟩
      · simp [Inside,Triple.keys]
      · exact ⟨.yes (by simp),.yes (by simp),by simp⟩

/-- Summary of a non-delayed descent through one specified triple. -/
structure Down (x : ℕ) (a b : Triple) (h : Log) (z : Block) : Prop where
  perm : (z.root :: z.first.keys).Perm (x :: a.keys)
  other : z.other = b
  uses : Inside (x :: a.keys) h
  low : z.known = false → z.root = a.root
  high : z.known → z.root = x ∧ z.first.root = a.root
  edges : ∀ H, h ⊆ H → TEdges H a → TEdges H b → Above H a.root b.root → BEdges H z

theorem put7_edges (v : Val) (x hi lo : ℕ) (a b : Triple)
    (order : [hi,lo].Perm [a.first,a.other]) :
    ∃ z l, Executes (put7 x hi lo a b) v l z ∧
      (z.root :: z.first.keys).Perm (x :: a.keys) ∧ z.other = b ∧
      Inside (x :: a.keys) l ∧ (z.known = false → z.root = a.root) ∧
      (z.known → z.root = x ∧ z.first.root = a.root) ∧
      ∀ H, l ⊆ H → TEdges H a → TEdges H b → Above H a.root b.root →
        Above H hi lo → BEdges H z := by
  have mem : hi ∈ a.keys := List.mem_cons_of_mem _ (order.mem_iff.mp List.mem_cons_self)
  have le (H : Log) (t : TEdges H a) := t.cover.dominates hi mem
  let c := 6 + (!a.known).toNat
  by_cases hiWin : v x > v hi
  · by_cases win : v x > v a.root
    · refine ⟨⟨x,⟨a.root,hi,lo,true⟩,b,true,c+1⟩,_,
        ((Executes.ret _ v).gt win _).gt hiWin _, (order.cons _).cons _,rfl,?_,
        by simp,fun _ => ⟨rfl,rfl⟩,?_⟩
      · have r : a.root ∈ a.keys := List.mem_cons_self
        simp [Inside,r,mem]
      intro H sub e f g u
      have t : Above H x a.root := .no (sub (by simp))
      exact ⟨⟨le H e,.trans (le H e) u,fun _ => u⟩,f,t,.trans t g,fun _ => g⟩
    · refine ⟨⟨a.root,⟨x,hi,lo,true⟩,b,false,c+1⟩,_,
        ((Executes.ret _ v).le win _).gt hiWin _, (List.Perm.swap _ _ _).trans
          ((order.cons _).cons _),rfl,?_,fun _ => rfl,by simp,?_⟩
      · have r : a.root ∈ a.keys := List.mem_cons_self
        simp [Inside,r,mem]
      intro H sub _ f g u
      have t : Above H x hi := .no (sub (by simp))
      exact ⟨⟨t,.trans t u,fun _ => u⟩,f,.yes (sub (by simp)),g,by simp⟩
  · refine ⟨⟨a.root,⟨hi,x,lo,false⟩,b,false,c⟩,_,
      (Executes.ret _ v).le hiWin _, ?_,rfl,?_,fun _ => rfl,by simp,?_⟩
    · exact ((List.Perm.swap _ _ _).cons _).trans
        ((List.Perm.swap _ _ _).trans ((order.cons _).cons _))
    · simp [Inside,mem]
    intro H sub e f g u
    exact ⟨⟨.yes (sub (by simp)),u,by simp⟩,f,le H e,g,by simp⟩

theorem down7_edges (v : Val) (x : ℕ) (a b : Triple) :
    ∃ z l, Executes (fun k => down7 x a b k) v l z ∧ Down x a b l z := by
  have inside (ans : Bool) : Inside (x :: a.keys) [⟨a.other,a.first,ans⟩] := by
    simp [Inside,Triple.keys]
  by_cases known : a.known
  · obtain ⟨z,l,e,s,r,i,t,u,f⟩ := put7_edges v x a.first a.other a b .rfl
    exact ⟨z,l,by simpa only [down7,known,ite_true] using e,
      s,r,i,t,u,fun H sub p q g => f H sub p q g (p.dir known)⟩
  · simp only [down7,known]
    by_cases win : v a.first > v a.other
    · obtain ⟨z,l,e,s,r,i,t,u,f⟩ := put7_edges v x a.first a.other a b .rfl
      exact ⟨z,_,e.gt win _,s,r,(inside false).join i,t,u,fun H sub p q g =>
        f H (fun _ he => sub (List.mem_cons_of_mem _ he)) p q g
          (.no (sub List.mem_cons_self))⟩
    · obtain ⟨z,l,e,s,r,i,t,u,f⟩ := put7_edges v x a.other a.first a b (.swap _ _ _)
      exact ⟨z,_,e.le win _,s,r,(inside true).join i,t,u,fun H sub p q g =>
        f H (fun _ he => sub (List.mem_cons_of_mem _ he)) p q g
          (.yes (sub List.mem_cons_self))⟩

theorem Down.block_perm {x a b l z} (d : Down x a b l z) :
    z.keys.Perm (x :: (a.keys ++ b.keys)) := by
  rw [Block.keys,d.other]
  exact d.perm.append_right _

/-- All comparisons in a newly built seven are internal to a single
child after removing the top in the undirected case. -/
def Separate (z : Block) (l : Log) : Prop :=
  z.known = false → ∀ e ∈ l, e.left ≠ z.root → e.right ≠ z.root →
    (e.left ∈ z.first.keys ∧ e.right ∈ z.first.keys) ∨
    (e.left ∈ z.other.keys ∧ e.right ∈ z.other.keys)

structure Built (l : Log) (z : Block) : Prop where
  edges : BEdges l z
  uses : Inside z.keys l
  sep : Separate z l

theorem finish7 {x a b l z} (d : Down x a b l z) {H : Log}
    (sub : l ⊆ H) (ta : TEdges H a) (tb : TEdges H b) (win : Above H a.root b.root)
    (parts : ∀ e ∈ H, (e.left ∈ x :: a.keys ∧ e.right ∈ x :: a.keys) ∨
      (e.left ∈ b.keys ∧ e.right ∈ b.keys) ∨
      (e.left = a.root ∧ e.right = b.root) ∨ (e.left = b.root ∧ e.right = a.root)) :
    Built H z := by
  have sm : x :: a.keys ⊆ z.keys := fun _ hi =>
    d.block_perm.mem_iff.mpr (List.mem_append_left b.keys hi)
  have sn : b.keys ⊆ z.keys := fun _ hi =>
    d.block_perm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_append_right _ hi))
  refine ⟨d.edges H sub ta tb win,?_,?_⟩
  · intro e he
    have ha := sm (List.mem_cons_of_mem _ ta.cover.mem)
    have hb := sn tb.cover.mem
    rcases parts e he with t|u|⟨j,k⟩|⟨j,k⟩
    · exact ⟨sm t.1,sm t.2⟩
    · exact ⟨sn u.1,sn u.2⟩
    · exact ⟨j.symm ▸ ha,k.symm ▸ hb⟩
    · exact ⟨j.symm ▸ hb,k.symm ▸ ha⟩
  · intro low e he ne ne'
    rcases parts e he with t|u|⟨j,k⟩|⟨j,k⟩
    · exact .inl ⟨(List.mem_cons.mp (d.perm.mem_iff.mpr t.1)).resolve_left ne,
        (List.mem_cons.mp (d.perm.mem_iff.mpr t.2)).resolve_left ne'⟩
    · exact .inr (by rw [d.other]; exact u)
    · exact False.elim (ne (j.trans (d.low low).symm))
    · exact False.elim (ne' (k.trans (d.low low).symm))

theorem fill7_edges (v : Val) (x a b i j s t : ℕ) :
    ∃ z h, Executes (fill7 x a b i j s t) v h z ∧ Built h z ∧
      z.keys.Perm [x,a,i,j,b,s,t] := by
  obtain ⟨u,L,e,pu,iu,tu⟩ := make3_edges v a i j
  obtain ⟨w,R,f,pw,iw,tw⟩ := make3_edges v b s t
  let g := fun (u w : Triple) (k : Block → Prog) =>
    greater u.root w.root (down7 x u w k) (down7 x w u k)
  by_cases lead : v u.root > v w.root
  · obtain ⟨z,T,a',d⟩ := down7_edges v x u w
    have b' : Executes (g u w) v (⟨w.root,u.root,false⟩ :: T) z := a'.gt lead _
    refine ⟨z,_,e.seq (f := fun m k => make3 b s t (fun n => g m n k))
      (f.seq (f := g u) b'),?_,d.block_perm.trans ((pu.append pw).cons _)⟩
    apply finish7 d
    · intro j hj; simp [hj]
    · exact tu.sub (fun _ he => by simp [he])
    · exact tw.sub (fun _ he => by simp [he])
    · exact .no (by simp)
    intro y hy
    simp only [List.mem_append,List.mem_cons] at hy
    rcases hy with hy|hy|rfl|hy
    · exact .inl ⟨List.mem_cons_of_mem _ (iu _ hy).1,List.mem_cons_of_mem _ (iu _ hy).2⟩
    · exact .inr (.inl (iw _ hy))
    · exact .inr (.inr (.inr ⟨rfl,rfl⟩))
    · exact .inl (d.uses _ hy)
  · obtain ⟨z,T,a',d⟩ := down7_edges v x w u
    have b' : Executes (g u w) v (⟨w.root,u.root,true⟩ :: T) z := a'.le lead _
    refine ⟨z,_,e.seq (f := fun m k => make3 b s t (fun n => g m n k))
      (f.seq (f := g u) b'),?_,d.block_perm.trans
        ((List.perm_append_comm.trans (pu.append pw)).cons _)⟩
    apply finish7 d
    · intro j hj; simp [hj]
    · exact tw.sub (fun _ he => by simp [he])
    · exact tu.sub (fun _ he => by simp [he])
    · exact .yes (by simp)
    intro y hy
    simp only [List.mem_append,List.mem_cons] at hy
    rcases hy with hy|hy|rfl|hy
    · exact .inr (.inl (iu _ hy))
    · exact .inl ⟨List.mem_cons_of_mem _ (iw _ hy).1,List.mem_cons_of_mem _ (iw _ hy).2⟩
    · exact .inr (.inr (.inl ⟨rfl,rfl⟩))
    · exact .inl (d.uses _ hy)

end
end HeapBounds.MarkedBuild

#print axioms HeapBounds.MarkedBuild.fill7_edges
