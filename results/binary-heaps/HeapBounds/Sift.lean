import HeapBounds.SiftSearch

/-! Compare the two children at each fork before consulting the
key being inserted. Each possible path gives a fixed search tree. -/
namespace HeapBounds.Sift
open Prog Tree

def survey (x : Nat) (l r : Tree) (f : Plan → Prog) : Prog :=
  match l,r with
  | nil,nil => f ⟨0,fun _ => x,fun _ => node x nil nil⟩
  | node a u w,nil =>
    survey x u w fun p => f (p.new a (node x l r) (fun z => node a z nil))
  | nil,node b u w =>
    survey x u w fun p => f (p.new b (node x l r) (fun z => node b nil z))
  | node a u w,node b s t =>
    .cmp a b
      (survey x u w fun p => f (p.new a (node x l r) (fun z => node a z r)))
      (survey x s t fun p => f (p.new b (node x l r) (fun z => node b l z)))
termination_by max l.ht r.ht
decreasing_by all_goals simp [Tree.ht] <;> omega

private theorem survey_spec {l r : Tree} {x : Nat} {v : Nat → Nat} {s : List Nat}
    (hl : l.Heap v) (hr : r.Heap v) (sub : l.keys ++ r.keys ⊆ s) (f : Plan → Prog) :
    ∃ p, p.Valid v x (l.keys ++ r.keys) (max l.ht r.ht) ((merge x l r).run v) ∧
      (survey x l r f).run v = (f p).run v ∧
      (survey x l r f).cost v ≤ max l.ht r.ht + (f p).cost v ∧
      ((f p).Uses v s → (survey x l r f).Uses v s) := by
  induction l, r using merge.induct generalizing f with
  | case1 =>
    rw [survey,merge]
    refine ⟨_,⟨Nat.zero_le _,fun i hi => False.elim (Nat.not_lt_zero i hi),?_⟩,
      rfl,Nat.le_add_left ..,id⟩
    exact ⟨0,Nat.zero_le _,rfl,fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | case2 a u w ih =>
    rw [Heap] at hl
    let stop := node x (node a u w) nil
    let put := fun z => node a z nil
    have inc : u.keys ++ w.keys ⊆ (node a u w).keys ++ nil.keys := by
      intro i h
      simp only [keys,List.append_nil,List.mem_cons]; exact .inr h
    obtain ⟨p,ok,run,cost,use⟩ := ih hl.1 hl.2.1 (inc.trans sub)
      (fun p => f (p.new a stop put))
    rw [survey,merge]
    simp only [Prog.run,Prog.run_bind]
    refine ⟨p.new a stop put,ok.push stop put (by simp only [ht]; omega) inc
      (by simp [keys]) hl.2.2,run,?_,use⟩
    exact Nat.le_trans cost (Nat.add_le_add_right (by simp [ht]) _)
  | case3 b u w ih =>
    rw [Heap] at hr
    let stop := node x nil (node b u w)
    let put := fun z => node b nil z
    have inc : u.keys ++ w.keys ⊆ nil.keys ++ (node b u w).keys := by
      intro i h
      simp only [keys,List.nil_append,List.mem_cons]; exact .inr h
    obtain ⟨p,ok,run,cost,use⟩ := ih hr.1 hr.2.1 (inc.trans sub)
      (fun p => f (p.new b stop put))
    rw [survey,merge]
    simp only [Prog.run,Prog.run_bind]
    refine ⟨p.new b stop put,ok.push stop put (by simp only [ht]; omega) inc
      (by simp [keys]) hr.2.2,run,?_,use⟩
    exact Nat.le_trans cost (Nat.add_le_add_right (by simp [ht]) _)
  | case4 a u w b y z ihl ihr =>
    rw [Heap] at hl hr
    let stop := node x (node a u w) (node b y z)
    have left : a ∈ s := sub (by simp [keys])
    have right : b ∈ s := sub (by simp [keys])
    rw [survey,merge]
    by_cases ab : v a ≥ v b
    · let put := fun t => node a t (node b y z)
      have inc : u.keys ++ w.keys ⊆ (node a u w).keys ++ (node b y z).keys := by
        intro i h
        exact List.mem_append.mpr (.inl (List.mem_cons.mpr (.inr h)))
      obtain ⟨p,ok,run,cost,use⟩ := ihl hl.1 hl.2.1 (inc.trans sub)
        (fun p => f (p.new a stop put))
      simp only [Prog.run,Prog.cost,Prog.Uses,ite_eq_left ab,Prog.run_bind]
      refine ⟨p.new a stop put,ok.push stop put (by simp only [ht]; omega) inc
        (by simp [keys]) hl.2.2,run,?_,fun h => ⟨left,right,use h⟩⟩
      apply Nat.le_trans (Nat.add_le_add_left cost 1)
      rw [← Nat.add_assoc,Nat.add_comm 1]
      exact Nat.add_le_add_right (Nat.le_max_left _ _) _
    · let put := fun t => node b (node a u w) t
      have inc : y.keys ++ z.keys ⊆ (node a u w).keys ++ (node b y z).keys := by
        intro i h
        exact List.mem_append.mpr (.inr (List.mem_cons.mpr (.inr h)))
      obtain ⟨p,ok,run,cost,use⟩ := ihr hr.1 hr.2.1 (inc.trans sub)
        (fun p => f (p.new b stop put))
      simp only [Prog.run,Prog.cost,Prog.Uses,ite_eq_right ab,Prog.run_bind]
      refine ⟨p.new b stop put,ok.push stop put (by simp only [ht]; omega) inc
        (by simp [keys]) hr.2.2,run,?_,fun h => ⟨left,right,use h⟩⟩
      apply Nat.le_trans (Nat.add_le_add_left cost 1)
      rw [← Nat.add_assoc,Nat.add_comm 1]
      exact Nat.add_le_add_right (Nat.le_max_right _ _) _

/-- The number of comparisons spent on the insertion position. -/
def bits (h : Nat) := if h = 0 then 0 else h.log2+1

theorem bits_bound (h : Nat) : h < 2^bits h := by
  by_cases z : h = 0
  · simp [bits,z]
  · simpa [bits,z] using (Nat.lt_log2_self (n:=h))

def insert (x : Nat) (l r : Tree) :=
  survey x l r fun p => search p x 0 p.len (bits (max l.ht r.ht))

/-- Pointwise agreement with the original sift, including ties.
Only keys belonging to this subtree appear in comparisons. -/
theorem insert_spec {l r : Tree} {x : Nat} {v : Nat → Nat} {s : List Nat}
    (hl : l.Heap v) (hr : r.Heap v) (hx : x ∈ s) (sub : l.keys ++ r.keys ⊆ s) :
    (insert x l r).run v = (merge x l r).run v ∧
    (insert x l r).cost v ≤ max l.ht r.ht + bits (max l.ht r.ht) ∧
    (insert x l r).Uses v s := by
  obtain ⟨p,ok,run,cost,use⟩ := survey_spec (x:=x) hl hr sub
    (fun p => search p x 0 p.len (bits (max l.ht r.ht)))
  obtain ⟨j,le,eq,ord⟩ := ok.target
  obtain ⟨out,c,u⟩ := search_spec hx (fun i h => sub (ok.mem i h))
    ord (Nat.zero_le _) le (Nat.le_refl _) (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.sub_le _ _) ok.depth) (bits_bound _))
  exact ⟨run.trans (out.trans eq), Nat.le_trans cost (Nat.add_le_add_left c _), use u⟩

end HeapBounds.Sift
