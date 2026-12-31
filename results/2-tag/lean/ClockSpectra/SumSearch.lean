import ClockSpectra.SumSystem

/-!
# Searching for three simultaneous walks

Search a graph by expanding one new vertex per step. Remove visited
vertices from the front of the work list once. Only a bound on
the number of vertices is needed at runtime. The product graph uses
at most N³ expansions per search and is generated only as needed.
-/
namespace ClockSpectra.SumSystem
variable {α : Type} {D : Nat} {F : SumSystem α D}

private inductive Visit (g : α → List α) (s : α) : α → Prop
  | start : Visit g s s
  | step {i j} : Visit g s i → j ∈ g i → Visit g s j

section Search
variable [DecidableEq α]

private def search (g : α → List α) : Nat → List α → List α → List α
  | 0, _, seen => seen
  | k+1, todo, seen =>
    match todo.dropWhile seen.contains with
    | [] => seen
    | i::tail => search g k (g i ++ tail) (i::seen)

private theorem skip (todo seen : List α) :
    (∀ j, j ∈ todo ++ seen ↔ j ∈ todo.dropWhile seen.contains ++ seen) ∧
    (∀ i tail, todo.dropWhile seen.contains = i::tail → i ∉ seen) := by
  induction todo with
  | nil => simp
  | cons x todo ih =>
    rw [List.dropWhile_cons]
    split
    next h =>
      refine ⟨fun j => Iff.trans ?_ (ih.1 j),ih.2⟩
      simp only [List.mem_append,List.mem_cons]
      exact ⟨by rintro ((rfl|h)|h); exact Or.inr (List.contains_iff_mem.mp h)
                exact Or.inl h
                exact Or.inr h,
        by rintro (h|h); exact Or.inl (Or.inr h); exact Or.inr h⟩
    next h => simp_all

private theorem search_iff (g : α → List α) (s : α) (U : List α) (hu : ∀ i, i ∈ U)
    {k : Nat} (hk : U.length = k) (j) : j ∈ search g k [s] [] ↔ Visit g s j := by
  have aux (n : Nat) (rest todo seen : List α) (len : rest.length = n)
      (cover : ∀ i, i ∉ seen → i ∈ rest) (root : s ∈ todo ++ seen)
      (sound : ∀ i ∈ todo ++ seen, Visit g s i)
      (out : ∀ i ∈ seen, ∀ v ∈ g i, v ∈ todo ++ seen) :
      j ∈ search g n todo seen ↔ Visit g s j := by
    induction n generalizing rest todo seen with
    | zero =>
      rw [search]
      have all (i) : i ∈ seen := by
        apply Classical.byContradiction
        intro h
        have bad := cover i h
        simp [List.length_eq_zero_iff.mp len] at bad
      exact ⟨fun h => sound _ (List.mem_append_right _ h),fun _ => all _⟩
    | succ n ih =>
      obtain ⟨same,fresh⟩ := skip todo seen
      simp only [same] at root sound out
      rw [search]
      split
      next he =>
        simp only [he,List.nil_append] at root sound out
        refine ⟨sound _,fun h => ?_⟩
        clear ih
        induction h with
        | start => exact root
        | step _ e hv => exact out _ hv _ e
      next i tail he =>
        simp only [he,List.cons_append] at root sound out
        have keep : ∀ j, j ∈ i::(tail++seen) ↔ j ∈ tail ++ i::seen := by
          simp only [List.mem_append,List.mem_cons]; intro j
          exact ⟨by rintro (h|h|h); exact .inr (.inl h); exact .inl h; exact .inr (.inr h),
            by rintro (h|h|h); exact .inr (.inl h); exact .inl h; exact .inr (.inr h)⟩
        simp only [keep] at root sound out
        apply ih (rest.erase i)
        · rw [List.length_erase_of_mem (cover i (fresh i tail he)),len]; rfl
        · intro x hx
          rw [List.mem_cons,not_or] at hx
          exact (List.mem_erase_of_ne hx.1).mpr (cover x hx.2)
        · rw [List.append_assoc]; exact List.mem_append_right _ root
        · intro x hx
          rw [List.append_assoc,List.mem_append] at hx
          exact hx.elim (fun e => .step (sound i (by simp)) e) (sound x)
        · intro x hx y hy
          rw [List.append_assoc]
          rcases List.mem_cons.mp hx with rfl|h
          · exact List.mem_append_left _ hy
          · exact List.mem_append_right _ (out _ h _ hy)
  exact aux k U [s] [] hk (fun i _ => hu i) (by simp)
    (by simp; exact .start) (by simp)
end Search

private def children (row : α → Bool → List α) (i : α) := row i false ++ row i true

private theorem one {i j : α} : Visit (children F.row) i j ↔ ∃ u, F.Walk i u j := by
  constructor
  · intro h
    induction h with
    | start => exact ⟨[],.nil _⟩
    | step _ e ih =>
      obtain ⟨u,h⟩ := ih
      rcases List.mem_append.mp e with e|e
      · exact ⟨_,h.join (.cons e (.nil _))⟩
      · exact ⟨_,h.join (.cons e (.nil _))⟩
  · rintro ⟨u,h⟩
    suffices ∀ a b v, F.Walk a v b → Visit (children F.row) i a →
        Visit (children F.row) i b from this i j u h .start
    intro a b v w reach
    induction w with
    | nil => exact reach
    | @cons a b c x v e _ ih =>
      apply ih (.step reach _)
      cases x
      · exact List.mem_append_left _ e
      · exact List.mem_append_right _ e

private def triples (A B C : List α) :=
  A.flatMap fun a => B.flatMap fun b => C.map fun c => (a,b,c)

private theorem mem {a b c : α} {A B C : List α} :
    (a,b,c) ∈ triples A B C ↔ a ∈ A ∧ b ∈ B ∧ c ∈ C := by
  simp [triples,List.mem_flatMap]
  constructor
  · rintro ⟨_,ha,_,hb,_,hc,rfl,rfl,rfl⟩
    exact ⟨ha,hb,hc⟩
  · rintro ⟨ha,hb,hc⟩
    exact ⟨_,ha,_,hb,_,hc,rfl,rfl,rfl⟩

private theorem size (L : List α) : (triples L L L).length = L.length^3 := by
  simp only [triples,List.length_flatMap,List.length_map]
  rw [show (fun _ : α => L.length) = Function.const α L.length from rfl,List.map_const,
    List.sum_replicate_nat,show (fun _ : α => L.length*L.length) =
      Function.const α (L.length*L.length) from rfl,List.map_const,List.sum_replicate_nat]
  simp [Nat.pow_succ,Nat.mul_assoc]

private def next (row : α → Bool → List α) (s : α × α × α) :=
  [false,true].flatMap fun x => triples (row s.1 x) (row s.2.1 x) (row s.2.2 x)

private theorem three {s t : α × α × α} : Visit (next F.row) s t ↔
    ∃ u, F.Walk s.1 u t.1 ∧ F.Walk s.2.1 u t.2.1 ∧ F.Walk s.2.2 u t.2.2 := by
  constructor
  · intro h
    induction h with
    | start => exact ⟨[],.nil _,.nil _,.nil _⟩
    | @step i j _ e ih =>
      obtain ⟨u,a,b,c⟩ := ih
      obtain ⟨x,_,e⟩ := List.mem_flatMap.mp e
      obtain ⟨ha,hb,hc⟩ := mem.mp (show (j.1,j.2.1,j.2.2) ∈ _ from e)
      exact ⟨u++[x],a.join (.cons ha (.nil _)),b.join (.cons hb (.nil _)),
        c.join (.cons hc (.nil _))⟩
  · rintro ⟨u,a,b,c⟩
    suffices ∀ (i : α × α × α) v, F.Walk i.1 v t.1 → F.Walk i.2.1 v t.2.1 →
        F.Walk i.2.2 v t.2.2 → Visit (next F.row) s i → Visit (next F.row) s t from
      this s u a b c .start
    rintro ⟨i,j,k⟩ v
    induction v generalizing i j k with
    | nil =>
      intro h g f path
      cases h; cases g; cases f; exact path
    | cons x v ih =>
      intro f g h path
      cases f with | cons ha fa =>
      cases g with | cons hb fb =>
      cases h with | cons hc fc =>
      exact ih _ _ _ fa fb fc (.step path (List.mem_flatMap.mpr
        ⟨x,by cases x <;> simp,mem.mpr ⟨ha,hb,hc⟩⟩))

variable [DecidableEq α]

private theorem erased (l r : List α) (a b : α) :
    b ∈ (l ++ a :: r).erase a ↔ b ∈ l ++ r := by
  have h : (l ++ a :: r).Perm (a :: (l++r)) := List.perm_middle
  simpa using (h.erase a).mem_iff (a := b)

private def branches (row : α → Bool → List α) (n : Nat) (p q : α) :=
  [false,true].any fun x => (row p x).any fun a => ((row p x).erase a).any fun b =>
    (row q x).any fun c => (search (next row) (n^3) [(a,b,c)] []).contains (p,q,q)

private def simultaneous (U : List α) (row : α → Bool → List α) (terminal : α → Bool) (i : α) :=
  let reach := fun a => search (children row) U.length [a] []
  let accessible := reach i
  !accessible.any fun p => accessible.any fun q =>
    branches row U.length p q && (reach q).any terminal

private theorem simultaneous_iff (F : SumSystem α D) (hd : 0 < D) (i : α) :
    simultaneous F.states F.row (fun j => decide (0 < F.value [] j)) i = true ↔
      ∃ n, ∀ w, F.value w i ≤ n := by
  have cover : ∀ s, s ∈ triples F.states F.states F.states := by
    rintro ⟨_,_,_⟩; exact mem.mpr ⟨F.cover _,F.cover _,F.cover _⟩
  rw [F.pump_iff hd i,simultaneous,Bool.not_eq_true',← Bool.not_eq_true]
  apply not_congr
  simp only [List.any_eq_true,Bool.and_eq_true,branches,List.contains_iff_mem,
    search_iff _ _ _ F.cover rfl,search_iff _ _ _ cover (size _),one,three,decide_eq_true_eq]
  constructor
  · rintro ⟨p,⟨u,entry⟩,q,_,⟨x,_,a,ha,b,hb,c,hc,v,first,second,loop⟩,j,⟨w,path⟩,hw⟩
    obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp ha
    rw [eq,erased] at hb
    exact ⟨u,p,x,l,r,a,b,v,q,w++[],entry,eq,hb,first,second,.cons hc loop,
      Nat.lt_of_lt_of_le hw (path.le [])⟩
  · rintro ⟨u,p,x,l,r,a,b,v,q,w,entry,eq,hb,first,second,loop,hw⟩
    obtain ⟨j,path,hj⟩ := Walk.live (F := F) (u := w) (v := []) (by simpa using hw)
    cases loop with
    | @cons _ c _ _ _ hc h =>
      have jump : b ∈ F.row p x := by
        rw [eq,List.mem_append,List.mem_cons]
        exact (List.mem_append.mp hb).imp_right (fun h => Or.inr h)
      exact ⟨p,⟨u,entry⟩,q,⟨_,entry.join (.cons jump second)⟩,⟨x,by cases x <;> simp,
        a,List.mem_iff_append.mpr ⟨l,r,eq⟩,b,by rw [eq,erased]; exact hb,
        c,hc,v,first,second,h⟩,j,⟨w,path⟩,hj⟩

/-- All states have positive value on every history in this case. -/
private def complete (U : List α) (row : α → Bool → List α) (terminal : α → Bool) :=
  U.all fun i => terminal i && [false,true].all fun x => (row i x).any fun _ => true

private def simple (U : List α) (row : α → Bool → List α) (i : α) :=
  let reach := fun a => search (children row) U.length [a] []
  !(reach i).any fun p => [false,true].any fun x => (row p x).any fun a =>
    ((row p x).erase a).any fun _ => (reach a).contains p

omit [DecidableEq α] in
private theorem everywhere (F : SumSystem α D)
    (h : complete F.states F.row (fun j => decide (0 < F.value [] j)) = true)
    (w : List Bool) (i : α) : 0 < F.value w i := by
  simp only [complete,List.all_eq_true,Bool.and_eq_true,List.any_eq_true,
    decide_eq_true_eq,and_true] at h
  induction w generalizing i with
  | nil => exact (h i (F.cover i)).1
  | cons x w ih =>
    obtain ⟨j,hj⟩ := (h i (F.cover i)).2 x (by cases x <;> simp)
    obtain ⟨l,r,e⟩ := List.mem_iff_append.mp hj
    rw [(F.add _ _).2,e,mass_append,mass_cons]
    have := ih j
    omega

private theorem simple_iff (F : SumSystem α D) (hd : 0 < D)
    (h : complete F.states F.row (fun j => decide (0 < F.value [] j)) = true) (i : α) :
    simple F.states F.row i = true ↔ ∃ n, ∀ w, F.value w i ≤ n := by
  rw [simple,Bool.not_eq_true',← Bool.not_eq_true]
  simp only [List.any_eq_true,List.contains_iff_mem,search_iff _ _ _ F.cover rfl,one]
  constructor
  · intro clean
    apply (F.pump_iff hd i).mpr
    rintro ⟨u,p,x,l,r,a,b,v,q,w,entry,eq,hb,first,_⟩
    exact clean ⟨p,⟨u,entry⟩,x,by cases x <;> simp,a,List.mem_iff_append.mpr ⟨l,r,eq⟩,
      b,by rw [eq,erased]; exact hb,v,first⟩
  · rintro ⟨n,hn⟩ ⟨p,⟨u,entry⟩,x,_,a,ha,b,hb,v,first⟩
    obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp ha
    rw [eq,erased] at hb
    obtain ⟨s,t,he⟩ := List.mem_iff_append.mp hb
    have grow (k : Nat) : ∃ w, k ≤ F.value w p := by
      induction k with
      | zero => exact ⟨[],Nat.zero_le _⟩
      | succ k ih =>
        obtain ⟨w,hw⟩ := ih
        refine ⟨x::(v++w),?_⟩
        have pos : 0 < mass (F.value (v++w)) (l++r) := by
          rw [he,mass_append,mass_cons]
          have := everywhere F h (v++w) b
          omega
        rw [mass_append] at pos
        rw [(F.add _ _).2,eq,mass_append,mass_cons]
        have := first.le w
        omega
    obtain ⟨w,hw⟩ := grow (n+1)
    exact Nat.not_succ_le_self _ (Nat.le_trans hw (Nat.le_trans (entry.le w) (hn _)))

/-- Test boundedness by a single graph when its full support is fixed.
In all other cases search for three walks on the same input block. -/
def test (U : List α) (row : α → Bool → List α) (terminal : α → Bool) (i : α) :=
  if complete U row terminal then simple U row i else simultaneous U row terminal i

theorem test_iff (F : SumSystem α D) (hd : 0 < D) (i : α) :
    test F.states F.row (fun j => decide (0 < F.value [] j)) i = true ↔
      ∃ n, ∀ w, F.value w i ≤ n := by
  rw [test]
  split
  next h => exact simple_iff F hd h i
  next => exact simultaneous_iff F hd i

end ClockSpectra.SumSystem
