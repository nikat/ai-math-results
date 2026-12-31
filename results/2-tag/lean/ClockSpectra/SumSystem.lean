import ClockSpectra.Periodicity
import ClockSpectra.Rigidity
import ClockSpectra.PruneEven

/-!
# A support graph for sums of descendants

A state assigns a nonnegative integer to every continuation. Prepending
one letter sums the values of a fixed list of states, with multiplicities.
The values of a state are unbounded exactly when it can reach a cycle
containing a live split. Three walks recognize unboundedness without
enumerating supports. Bounded states have a uniform finite bound.
-/
namespace ClockSpectra
variable {α : Type}

/-- The cap bounds both terminal values and the length of each row. -/
structure SumSystem (α : Type) (D : Nat) where
  states : List α
  cover : ∀ i, i ∈ states
  value : List Bool → α → Nat
  start : ∀ i, value [] i ≤ D
  row : α → Bool → List α
  add : ∀ i x, (row i x).length ≤ D ∧
    ∀ w, value (x::w) i = mass (value w) (row i x)

namespace SumSystem
variable {D : Nat} (F : SumSystem α D)

def supp (w : List Bool) := F.states.filter fun i => 0 < F.value w i
private theorem pos {v w} (h : F.supp v = F.supp w) (l : List α) :
    0 < mass (F.value v) l ↔ 0 < mass (F.value w) l := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have eq : 0 < F.value v i ↔ 0 < F.value w i := by
      simpa [supp,F.cover] using (show i ∈ F.supp v ↔ i ∈ F.supp w from h ▸ Iff.rfl)
    rw [mass_cons,mass_cons]; omega

private theorem push {v w} (h : F.supp v = F.supp w) (x : Bool) :
    F.supp (x::v) = F.supp (x::w) := by
  apply List.filter_congr
  intro i _
  obtain ⟨_,e⟩ := F.add i x
  simp only [e,F.pos h]

private theorem upper {q : α → Nat} {m} (l : List α) (h : ∀ i ∈ l, q i ≤ m) :
    mass q l ≤ m*l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.forall_mem_cons] at h
    rw [mass_cons,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add (ih h.2) h.1

/-- For each live child occurrence, draw an edge to the state and support
of the remaining input. A split has at least one other live occurrence.
The witness history ensures the support is realizable. -/
def Edge (p q : α × List α) (split : Bool) : Prop :=
  ∃ (x : Bool) (w : List Bool) (l r : List α),
    F.supp (x::w) = p.2 ∧ F.supp w = q.2 ∧ F.row p.1 x = l ++ q.1 :: r ∧
    0 < F.value w q.1 ∧ (split = true → 0 < mass (F.value w) (l++r))

inductive Path : α × List α → α × List α → Prop
  | refl (p) : Path p p
  | step {p q r b} : F.Edge p q b → Path q r → Path p r

/-- Forgetting the supports gives the labelled graph of individual occurrences. -/
inductive Walk : α → List Bool → α → Prop
  | nil (i) : Walk i [] i
  | cons {i j k x v} : j ∈ F.row i x → Walk j v k → Walk i (x::v) k

/-- On one common nonempty block there are walks p → p, p → q and q → q.
The first two start at distinct occurrences, even if their destinations agree.
An access path reaches p and some continuation has positive value at q. -/
def Pump (i : α) : Prop :=
  ∃ u p x l r a b v q w,
    F.Walk i u p ∧ F.row p x = l ++ a :: r ∧ b ∈ l ++ r ∧
    F.Walk a v p ∧ F.Walk b v q ∧ F.Walk q (x::v) q ∧ 0 < F.value w q

/-- A directed cycle through a split reachable at one of the root supports. -/
def Splits (i : α) : Prop :=
  ∃ S p q, F.Path (i,S) p ∧ F.Edge p q true ∧ F.Path q p

variable {F} {p q r : α × List α} {i j k : α} {u v : List Bool}

private theorem Path.join (h : F.Path p q) (g : F.Path q r) : F.Path p r := by
  induction h with
  | refl => exact g
  | step e _ ih => exact .step e (ih g)

private theorem Path.label (h : F.Path p q) {w} (hw : F.supp w = q.2) :
    ∃ v, F.Walk p.1 v q.1 ∧ F.supp (v++w) = p.2 := by
  induction h with
  | refl => exact ⟨[],.nil _,hw⟩
  | step e _ ih =>
    obtain ⟨v,path,hv⟩ := ih hw
    obtain ⟨x,z,l,r,hp,hq,eq,_⟩ := e
    exact ⟨x::v,.cons (List.mem_iff_append.mpr ⟨l,r,eq⟩) path,
      (F.push (hv.trans hq.symm) x).trans hp⟩

theorem Walk.join (h : F.Walk i u j) (g : F.Walk j v k) : F.Walk i (u++v) k := by
  induction h with
  | nil => exact g
  | cons e _ ih => exact .cons e (ih g)

private theorem member {l : List α} (h : i ∈ l) (f : α → Nat) : f i ≤ mass f l := by
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp h
  rw [mass_append,mass_cons]; omega

theorem Walk.le (h : F.Walk i u j) (w) : F.value w j ≤ F.value (u++w) i := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons e _ ih =>
    rw [List.cons_append,(F.add _ _).2]
    exact Nat.le_trans ih (member e _)

theorem Walk.live (h : 0 < F.value (u++v) i) :
    ∃ j, F.Walk i u j ∧ 0 < F.value v j := by
  induction u generalizing i with
  | nil => exact ⟨_,.nil _,h⟩
  | cons x u ih =>
    rw [List.cons_append,(F.add _ _).2] at h
    obtain ⟨k,hk,h⟩ := mass_positive h
    obtain ⟨j,path,hj⟩ := ih h
    exact ⟨j,.cons hk path,hj⟩

private theorem no_pump (h : ∃ n, ∀ w, F.value w i ≤ n) : ¬ F.Pump i := by
  rintro ⟨u,p,x,l,r,a,b,v,q,z,entry,eq,hb,left,right,loop,hz⟩
  have high (k : Nat) : ∃ w, k ≤ F.value w p ∧ 0 < F.value w q := by
    induction k with
    | zero => exact ⟨z,Nat.zero_le _,hz⟩
    | succ k ih =>
      obtain ⟨w,hp,hq⟩ := ih
      refine ⟨(x::v)++w,?_,Nat.lt_of_lt_of_le hq (loop.le w)⟩
      have ha := left.le w
      have rest := Nat.le_trans (right.le w) (member hb _)
      rw [mass_append] at rest
      rw [List.cons_append,(F.add _ _).2,eq,mass_append,mass_cons]
      omega
  obtain ⟨n,hn⟩ := h
  obtain ⟨w,hw,_⟩ := high (n+1)
  exact Nat.not_succ_le_self _ (Nat.le_trans hw (Nat.le_trans (entry.le w) (hn _)))

private def blocks (v : List Bool) : Nat → List Bool
  | 0 => []
  | n+1 => v ++ blocks v n

/-- Follow the same block from any live state. Eventually the current state
is on a cycle. Take a multiple of the period beyond the transient. -/
private theorem align {A : List Bool} {R : α → Prop} (hi : R i)
    (step : ∀ j, R j → ∃ k, F.Walk j A k ∧ R k) :
    ∃ n q, R q ∧ F.Walk i (blocks A n) q ∧ F.Walk q (blocks A (n+1)) q := by
  let next (s : Subtype R) : Subtype R :=
    ⟨(step s.1 s.2).choose,(step s.1 s.2).choose_spec.2⟩
  let f : Nat → Subtype R := Nat.rec ⟨i,hi⟩ (fun _ => next)
  have segment (t k : Nat) : F.Walk (f t).1 (blocks A k) (f (t+k)).1 := by
    induction k generalizing t with
    | zero => exact .nil _
    | succ k ih =>
      rw [blocks,show t+(k+1) = t+1+k by omega]
      exact (show F.Walk (f t).1 A (f (t+1)).1 from
        (step _ (f t).2).choose_spec.1).join (ih (t+1))
  obtain ⟨a,b,lt,_,hab⟩ := repeat_state F.states (fun t => (f t).1) fun _ => F.cover _
  let d := b-a
  have advance (k : Nat) : f (a+k) = f (a+k+d) := by
    induction k with
    | zero =>
      rw [Nat.add_zero,show a+d = b by unfold d; omega]
      exact Subtype.ext hab
    | succ k ih =>
      rw [show a+(k+1)+d = a+k+d+1 by omega]
      exact congrArg next ih
  let n := a+(a+1)*(d-1)
  have mult (k : Nat) : f n = f (n+k*d) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact ih.trans (by simpa only [n,Nat.add_assoc] using advance ((a+1)*(d-1)+k*d))
  have eq : f n = f (n+(n+1)) := by
    have t : (a+1)*d = n+1 := by
      conv => lhs; rhs; rw [show d = d-1+1 by unfold d; omega]
      rw [Nat.mul_succ]; unfold n; omega
    exact t ▸ mult (a+1)
  refine ⟨n,_,(f n).2,by have h := segment 0 n; rw [Nat.zero_add] at h; exact h,?_⟩
  simpa only [← eq] using segment n (n+1)

private theorem of_split (h : F.Splits i) : F.Pump i := by
  obtain ⟨S,p,q,entry,⟨x,z,l,r,hp,hq,row,_,split⟩,back⟩ := h
  obtain ⟨u,first,_⟩ := entry.label hp
  obtain ⟨v,left,hs⟩ := back.label hp
  let w := x::z
  let R (s : α) := 0 < F.value w s
  have eq : F.supp ((x::v)++w) = F.supp w := F.push (hs.trans hq.symm) x
  have live {u v} (same : F.supp u = F.supp v) (j) : 0 < F.value u j ↔ 0 < F.value v j := by
    simpa [supp,F.cover] using (show j ∈ F.supp u ↔ j ∈ F.supp v from same ▸ Iff.rfl)
  obtain ⟨b,hb,hb'⟩ := mass_positive (split rfl)
  obtain ⟨t,right,ht⟩ := Walk.live ((live (hs.trans hq.symm) b).mpr hb')
  obtain ⟨n,d,hd,go,loop⟩ := align (F := F) (R := R) (A := x::v) ht
    (fun j hj => Walk.live ((live eq j).mpr hj))
  have cycle : F.Walk p.1 (x::v) p.1 :=
    .cons (List.mem_iff_append.mpr ⟨l,r,row⟩) left
  have stay (k) : F.Walk p.1 (blocks (x::v) k) p.1 := by
    induction k with
    | zero => exact .nil _
    | succ k ih => exact cycle.join ih
  exact ⟨u,p.1,x,l,r,q.1,b,_,d,w,first,row,hb,left.join (stay n),right.join go,loop,hd⟩

variable (F)

/-- Passing a split removes its source from all later paths, so multiplies
the leaf bound by at most D. At an unsplit edge the value is unchanged. -/
private theorem descent (hd : 0 < D) {i : α} (good : ¬ F.Splits i) {S}
    (w : List Bool) (j : α) (L : List (α × List α))
    (path : F.Path (i,S) (j,F.supp w))
    (keep : ∀ k v, F.Path (j,F.supp w) (k,F.supp v) → (k,F.supp v) ∈ L) :
    F.value w j ≤ D ^ (L.length + 1) := by
  classical
  induction w generalizing j L with
  | nil => exact Nat.le_trans (F.start j) (by
      simpa using Nat.pow_le_pow_right hd (show 1 ≤ L.length + 1 by omega))
  | cons x w ih =>
    let p := (j,F.supp (x::w))
    have edge {k} {b : Bool} (e : F.Edge p (k,F.supp w) b) :
        F.Path (i,S) (k,F.supp w) := path.join (.step e (.refl _))
    obtain ⟨len,eq⟩ := F.add j x
    by_cases pos : 0 < F.value (x::w) j
    · by_cases whole : ∃ k ∈ F.row j x, F.value (x::w) j ≤ F.value w k
      · obtain ⟨k,hk,ge⟩ := whole
        obtain ⟨l,r,hr⟩ := List.mem_iff_append.mp hk
        have e : F.Edge p (k,F.supp w) false :=
          ⟨x,w,l,r,rfl,rfl,hr,Nat.lt_of_lt_of_le pos ge,by simp⟩
        exact Nat.le_trans ge (ih k L (edge e) fun _ _ h => keep _ _ (.step e h))
      have cut : (L.erase p).length + 1 = L.length := by
        have here : p ∈ L := keep j _ (.refl _)
        rw [List.length_erase_of_mem here]
        have := List.length_pos_of_mem here
        omega
      rw [eq,Nat.pow_succ]
      apply Nat.le_trans _ (Nat.mul_le_mul_left _ len)
      apply upper
      intro k hk
      by_cases live : 0 < F.value w k
      · have lt := Nat.lt_of_not_ge (fun ge => whole ⟨k,hk,ge⟩)
        obtain ⟨l,r,hr⟩ := List.mem_iff_append.mp hk
        have e : F.Edge p (k,F.supp w) true := by
          refine ⟨x,w,l,r,rfl,rfl,hr,live,fun _ => ?_⟩
          rw [eq,hr,mass_append,mass_cons] at lt
          rw [mass_append]; omega
        rw [← cut]
        refine ih k _ (edge e) fun a v h => (List.mem_erase_of_ne ?_).mpr (keep a v (.step e h))
        intro same
        exact good ⟨S,p,_,path,e,same ▸ h⟩
      · omega
    · omega

open Prune

private theorem cutoff (hd : 0 < D) {i : α} (good : ¬ F.Splits i) (w) :
    F.value w i ≤ D ^ (F.states.length * 2 ^ F.states.length + 1) := by
  let L := F.states.flatMap fun j => (subsets F.states).map (j,·)
  have size (l : List α) : (subsets l).length = 2 ^ l.length := by
    induction l with
    | nil => simp [subsets]
    | cons i l ih => simp [subsets,ih,Nat.pow_succ,Nat.mul_two]
  have eq : L.length = F.states.length * 2 ^ F.states.length := by
    simp only [L,List.length_flatMap,List.length_map,size]
    rw [show (fun _ : α => 2 ^ F.states.length) =
      Function.const α (2 ^ F.states.length : Nat) from rfl,List.map_const,List.sum_replicate_nat]
  rw [← eq]
  exact F.descent hd good w i L (.refl _) fun j v _ =>
    List.mem_flatMap.mpr ⟨j,F.cover j,List.mem_map.mpr ⟨_,filter_mem_subsets _ _,rfl⟩⟩

theorem criterion (hd : 0 < D) (i : α) :
    (∃ n, ∀ w, F.value w i ≤ n) ↔ ¬ F.Splits i :=
  ⟨fun h s => no_pump h (of_split s),fun h => ⟨_,F.cutoff hd h⟩⟩

/-- The test needs only simultaneous walks in a graph of triples. -/
theorem pump_iff (hd : 0 < D) (i : α) :
    (∃ n, ∀ w, F.value w i ≤ n) ↔ ¬ F.Pump i := by
  exact ⟨no_pump,fun h => (F.criterion hd i).mpr (fun s => h (of_split s))⟩

theorem bound (hd : 0 < D) {i : α} (h : ∃ n, ∀ w, F.value w i ≤ n) (w) :
    F.value w i ≤ D ^ (F.states.length * 2 ^ F.states.length + 1) :=
  F.cutoff hd ((F.criterion hd _).mp h) w

end SumSystem
end ClockSpectra
