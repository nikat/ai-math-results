import MSSC.JoinPrepared
import MSSC.EmitJoin

/-! Reuse the report buffer one structural key at a time. Equal labels
or equal projected payloads retain their actual multiplicities. -/
namespace MSSC.Covering.Join
open Mask RAM.Flow.OrderK

section Grouping
variable {U V : Type}

private theorem group_perm (us : List U) (A : U → Nat) (ks : List Nat) (nd : ks.Nodup)
    (cover : ∀ u ∈ us, A u ∈ ks) :
    us.Perm (ks.flatMap (atKey us A)) := by
  induction ks generalizing us with
  | nil =>
    cases us with
    | nil => exact .refl _
    | cons u us => cases cover u List.mem_cons_self
  | cons k ks ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    let rest := us.filter fun u => !decide (A u = k)
    have rem : ∀ u ∈ rest, A u ∈ ks := by
      intro u hu
      obtain ⟨mem,off⟩ := List.mem_filter.mp hu
      exact (List.mem_cons.mp (cover u mem)).resolve_left (by simpa using off)
    have eq : ks.flatMap (atKey rest A) = ks.flatMap (atKey us A) := by
      unfold List.flatMap
      apply congrArg List.flatten
      apply List.map_congr_left
      intro g hg
      have ne : g ≠ k := fun e => absent (e ▸ hg)
      rw [atKey,atKey,List.filter_filter]
      apply List.filter_congr
      intro u _
      by_cases h : A u = g
      · simp [h,ne]
      · simp [h]
    have h := ih rest tail rem
    rw [eq] at h
    rw [List.flatMap_cons]
    exact (List.filter_append_perm (fun u => decide (A u = k)) us).symm.trans
      (h.append_left _)

theorem pairs_atKey (us : List U) (vs : List V) (A : U → Nat) (B : V → Nat)
    (pass : U → V → Bool) (same : ∀ u v, pass u v = true → A u = B v) (g : Nat) :
    atKey (pairs us vs pass) (fun e => A e.1) g =
      pairs (atKey us A g) (atKey vs B g) pass := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    have e : pairs (u::us) vs pass = ((vs.filter (pass u)).map (Prod.mk u)) ++ pairs us vs pass :=
      List.flatMap_cons
    rw [e,atKey,List.filter_append,List.filter_map]
    unfold atKey at ih
    rw [ih]
    by_cases eq : A u = g
    · have keep : (atKey vs B g).filter (pass u) = vs.filter (pass u) := by
        rw [atKey,List.filter_filter]
        apply List.filter_congr
        intro v _
        cases h : pass u v with
        | false => simp
        | true => simp [(same u v h).symm.trans eq]
      have head : atKey (u::us) A g = u :: atKey us A g :=
        List.filter_cons_of_pos (decide_eq_true eq)
      rw [head]
      unfold pairs
      rw [List.flatMap_cons,keep]
      simp [Function.comp_def,eq,atKey]
    · have head : atKey (u::us) A g = atKey us A g :=
        List.filter_cons_of_neg (by simpa using eq)
      rw [head]
      simp [Function.comp_def,eq,atKey]

theorem pairs_grouped (us : List U) (vs : List V) (A : U → Nat) (B : V → Nat)
    (pass : U → V → Bool) (same : ∀ u v, pass u v = true → A u = B v)
    (ks : List Nat) (nd : ks.Nodup)
    (cover : ∀ u ∈ us, ∀ v ∈ vs, A u = B v → A u ∈ ks) :
    (pairs us vs pass).Perm (ks.flatMap fun g => pairs (atKey us A g) (atKey vs B g) pass) := by
  rw [←funext (pairs_atKey us vs A B pass same)]
  apply group_perm _ _ ks nd
  rintro ⟨u,v⟩ h
  obtain ⟨hu,hv,hit⟩ := mem_pairs.mp h
  exact cover u hu v hv (same _ _ hit)

private theorem perm_flat {f g : Nat → List U} (ks : List Nat) (eq : ∀ k, (f k).Perm (g k)) :
    (ks.flatMap f).Perm (ks.flatMap g) := by
  induction ks with
  | nil => exact .refl _
  | cons k ks ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (eq k).append ih

end Grouping

variable {n Q : Nat} (m : MapSpec n) (a : Addr m.bits)
  {ts js : List (Index n)}

def groupReports (pos : 0 < Q) (X Y Z : Table n) (ts js : List (Index n))
    (l r : Label n → Int) (g : Nat) :=
  reports ((taggedRows m a X Y Z (leftGroup m a ts g) (rightGroup m a js g)
    l r).map (convert pos))

theorem reports_grouped (pos : 0 < Q) (X Y Z : Table n) (ts js : List (Index n))
    (l r : Label n → Int)
    (hl : ∀ u ∈ leftList m a ts, 0 < l u) (hr : ∀ v ∈ rightList m a js, r v ≤ 0)
    (ks : List Nat) (nd : ks.Nodup)
    (cover : ∀ u ∈ leftList m a ts, ∀ v ∈ rightList m a js,
      leftKey m a u.1 u.2 = rightKey m a v.1 v.2 → leftKey m a u.1 u.2 ∈ ks) :
    (reports ((taggedRows m a X Y Z (leftList m a ts) (rightList m a js)
      l r).map (convert pos))).Perm (ks.flatMap (groupReports m a pos X Y Z ts js l r)) := by
  let A := fun u : Label n => leftKey m a u.1 u.2
  let B := fun v : Label n => rightKey m a v.1 v.2
  let x := fun u : Label n => X u.1
  let z := fun u : Label n => Z u.2
  let y := fun v : Label n => Y v.1
  have p := pairs_grouped (leftList m a ts) (rightList m a js) A B (taggedPass Q A B x z y)
    (fun _ _ pass => (of_decide_eq_true pass).1) ks nd cover
  have tags := p.map (signedTags l r)
  rw [List.map_flatMap] at tags
  refine (reports_tagged pos _ _ A B x z y l r hl hr).trans (tags.trans ?_)
  apply perm_flat
  intro g
  exact (reports_tagged pos (leftGroup m a ts g) (rightGroup m a js g) A B x z y l r
    (fun u hu => hl u (mem_atKey.mp hu).1) (fun v hv => hr v (mem_atKey.mp hv).1)).symm

def leftBits (g : Index n) := pop fun i => !m.D a i && !bitsOf g i

def rightBits (g : Index n) := pop fun i => m.D a i && !bitsOf g i

/-- Before testing the allowed sizes, these are the counts of free
choices. The remaining bits are exactly the ones fixed by the key. -/
theorem groupDonors_length (g : Index n) :
    (groupDonors m a g).length = 2^leftBits m a g := choices_length _ _

theorem groupSeconds_length (g : Index n) :
    (groupSeconds m a g).length = 2^rightBits m a g := choices_length _ _

private theorem pop_split (D G : Fin n → Bool) :
    pop (fun i => !D i && !G i) + pop (fun i => D i && !G i) + pop G = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have tail := ih (fun i => D i.succ) (fun i => G i.succ)
    unfold pop at tail
    simp only [pop,List.ofFn_succ,List.countP_cons,id]
    cases D 0 <;> cases G 0 <;> simp <;> omega

theorem group_bits (g : Index n) :
    leftBits m a g + rightBits m a g + pop (bitsOf g) = n :=
  pop_split (m.D a) (bitsOf g)

theorem leftGroup_length (ht : ts.Nodup) (g : Index n) :
    (leftGroup m a ts g.val).length ≤ 2^leftBits m a g := by
  let f := fun E => (E,targetOf m a g E)
  have nd : (leftGroup m a ts g.val).Nodup :=
    List.filter_sublist.nodup (labels m a ht List.nodup_nil).ndLeft
  rw [←groupDonors_length,←List.length_map (f:=f)]
  apply nd.length_le_of_subset
  rintro ⟨E,T⟩ h
  obtain ⟨he,rfl,_⟩ := (mem_leftGroup m a ts g E T).mp h
  exact List.mem_map.mpr ⟨E,he,rfl⟩

theorem rightGroup_length (hj : js.Nodup) (g : Index n) :
    (rightGroup m a js g.val).length ≤ 2^rightBits m a g := by
  let f := fun J : Index n => (J,common m a g)
  have nd : (rightGroup m a js g.val).Nodup :=
    List.filter_sublist.nodup (labels m a List.nodup_nil hj).ndRight
  rw [←groupSeconds_length,←List.length_map (f:=f)]
  apply nd.length_le_of_subset
  rintro ⟨J,K⟩ h
  obtain ⟨hj',rfl,_⟩ := (mem_rightGroup m a js g J K).mp h
  exact List.mem_map.mpr ⟨J,hj',rfl⟩

theorem group_capacity (g : Index n) :
    2^leftBits m a g * 2^rightBits m a g = 2^(n-pop (bitsOf g)) := by
  rw [←Nat.pow_add,show leftBits m a g + rightBits m a g = n-pop (bitsOf g)
    by have := group_bits m a g; omega]

theorem group_product (ht : ts.Nodup) (hj : js.Nodup) (g : Index n) :
    (leftGroup m a ts g.val).length * (rightGroup m a js g.val).length ≤
      2^(n-pop (bitsOf g)) := by
  rw [←group_capacity]
  exact Nat.mul_le_mul (leftGroup_length m a ht g) (rightGroup_length m a hj g)

private theorem sum_bound {u v : Nat} (hu : 0 < u) (hv : 0 < v) : u+v ≤ u*v+1 := by
  have le := Nat.le_mul_of_pos_right (u-1) hv
  rw [Nat.sub_mul,Nat.one_mul] at le
  have := Nat.le_mul_of_pos_left v hu
  omega

theorem group_sum (ht : ts.Nodup) (hj : js.Nodup) (g : Index n) :
    (leftGroup m a ts g.val).length + (rightGroup m a js g.val).length ≤
      2^(n-pop (bitsOf g))+1 := by
  rw [←group_capacity]
  exact Nat.le_trans (Nat.add_le_add (leftGroup_length m a ht g) (rightGroup_length m a hj g))
    (sum_bound (Nat.two_pow_pos _) (Nat.two_pow_pos _))

theorem group_bounds (ht : ts.Nodup) (hj : js.Nodup) (g : Index n) :
    (leftGroup m a ts g.val).length * (rightGroup m a js g.val).length ≤ 2^n ∧
    (leftGroup m a ts g.val).length + (rightGroup m a js g.val).length ≤ 2^n+1 := by
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le n (pop (bitsOf g)))
  exact ⟨Nat.le_trans (group_product m a ht hj g) le,
    Nat.le_trans (group_sum m a ht hj g) (Nat.add_le_add_right le _)⟩

private theorem pairs_bound {U V : Type} (us : List U) (vs : List V) (pass : U → V → Bool) :
    (pairs us vs pass).length ≤ us.length * vs.length := by
  rw [pairs_length]
  induction us with
  | nil => simp
  | cons u us ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih List.countP_le_length

theorem groupReports_length (pos : 0 < Q) (X Y Z : Table n)
    (l r : Label n → Int) (g : Nat)
    (hl : ∀ u ∈ leftGroup m a ts g, 0 < l u)
    (hr : ∀ v ∈ rightGroup m a js g, r v ≤ 0) :
    (groupReports m a pos X Y Z ts js l r g).length = groupCount m a Q X Y Z ts js g := by
  rw [groupReports,reports_length]
  exact pairCount_tagged pos _ _ _ _ _ _ _ l r hl hr

theorem groupCount_bound (Q : Nat) (X Y Z : Table n)
    (ht : ts.Nodup) (hj : js.Nodup) (g : Index n) :
    groupCount m a Q X Y Z ts js g.val ≤ 2^(n-pop (bitsOf g)) := by
  have bound := pairs_bound (leftGroup m a ts g.val) (rightGroup m a js g.val)
    (passes m a Q X Y Z)
  rw [pairs_length] at bound
  exact Nat.le_trans bound (group_product m a ht hj g)

theorem grouped_reports (pos : 0 < Q) (X Y Z : Table n)
    (ht : ts.Nodup) (hj : js.Nodup) (l r : Label n → Int)
    (hl : ∀ u ∈ leftList m a ts, 0 < l u) (hr : ∀ v ∈ rightList m a js, r v ≤ 0)
    (ks : List Nat) (nd : ks.Nodup)
    (cover : ∀ u ∈ leftList m a ts, ∀ v ∈ rightList m a js,
      leftKey m a u.1 u.2 = rightKey m a v.1 v.2 → leftKey m a u.1 u.2 ∈ ks) :
    (ks.flatMap (groupReports m a pos X Y Z ts js l r)).Perm
      (((validLabels ts js).filter (retain m a Q X Y Z)).map fun z =>
        signedTags l r (records m a z)) :=
  (reports_grouped m a pos X Y Z ts js l r hl hr ks nd cover).symm.trans
    ((labels m a ht hj).tagged_reports Q X Y Z pos l r hl hr)

end MSSC.Covering.Join
