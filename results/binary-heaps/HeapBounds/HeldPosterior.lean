import HeapBounds.ReadySplit

/-!
# Posterior rank laws at the two insertions

An arbitrary additional observation on the ready partner can be retained.
It changes its internal order family and leaves the interleaving law
unchanged. This permits the exposure decision to depend on the ready code.
-/
namespace HeapBounds.HeldVisit.Posterior
open HeapBounds.Shuffle HeapBounds.Shuffle.Early HeapBounds.Seven
open HeapBounds.EarlyProgram HeapBounds.MarkedBuild Finset
noncomputable section

variable {p : Prog} {h : Log} (D : Frame p h)

def suborders (D : Frame p h) (Q : Word → Prop) [DecidablePred Q] :=
  D.U.filter Q

def witness (Q : Word → Prop) [DecidablePred Q] := (suborders D Q).Nonempty

variable (Q : Word → Prop) [DecidablePred Q] (ok : witness D Q)

def clip (_ok : witness D Q) : Held :=
  { D.held with
    U := suborders D Q
    partner := fun _ hw => D.held.partner _ (mem_filter.mp hw).1
    topU := fun _ hw => D.held.topU _ (mem_filter.mp hw).1
    existsU := _ok
    freshU := fun _ hw => D.held.freshU _ (mem_filter.mp hw).1 }

def old (σ : Ranks 31) := right (key D.x) (projected D σ)
def partnerWord (σ : Ranks 31) := right D.s (old D σ)

/-- The event of observing Q is a restriction on the U component. -/
theorem full_mem {w : Word} :
    w ∈ (clip D Q ok).full ↔
      w ∈ D.held.full ∧ Q (right D.s (right (key D.x) w)) := by
  let c := clip D Q ok
  rw [Held.full,addKey,mem_pool (singleton_family c.x) c.absent,
    Held.old,mem_pool c.held c.partner,Held.full,addKey,
    mem_pool (singleton_family D.held.x) D.held.absent,Held.old,mem_pool D.held.held D.held.partner]
  change (_ ∧ _ ∧ _ ∈ D.U.filter Q) ↔ _
  rw [mem_filter]
  simp only [and_assoc]
  rfl

theorem ratio (n : ℕ) (hn : n * (suborders D Q).card = D.U.card) :
    n * (clip D Q ok).full.card = D.held.full.card := by
  let c := clip D Q ok
  rw [Held.full,addKey_card c.absent,Held.old,card_pool c.held c.partner,
    Held.full,addKey_card D.held.absent,Held.old,card_pool D.held.held D.held.partner]
  change n * ((29+1) * (D.T.card * (suborders D Q).card * _)) =
    (29+1) * (D.T.card * D.U.card * _)
  rw [← hn]
  ring

theorem old_sorted (σ : Ranks 31) : Sorted (value σ) (old D σ) :=
  (projected_sorted D σ).filter (fun i => !key D.x i)

theorem t_iff {σ : Ranks 31} (ht : σ ∈ paths 31 p h) :
    (old D σ).head? = some D.t ↔ value σ D.t ≥ value σ D.u := by
  rw [head_iff_higher (old_sorted D σ) (old_perm D σ),branch_eq D ht]

theorem u_iff {σ : Ranks 31} (ht : σ ∈ paths 31 p h) :
    (old D σ).head? = some D.u ↔ value σ D.u > value σ D.t := by
  have mem : old D σ ∈ pool D.held.T D.held.U :=
    ((mem_pool (singleton_family D.x) D.held.absent _).mp (projected_mem D ht)).2
  have a := (head_iff D.held.held D.held.partner D.maxT D.maxU _ mem).2
  have u : Family (opposite D.s) true 15 D.U := opposite_family D.held.partner
  have t : Family (opposite D.s) false 14 D.T := opposite_family D.held.held
  rw [pool_flip D.held.held D.held.partner] at mem
  have b := (head_iff u t D.maxU D.maxT _ mem).2
  have ne : old D σ ≠ [] := by
    intro w
    have q := old_perm D σ
    change (old D σ).Perm _ at q
    rw [w] at q
    simp at q
  rw [show value σ D.u > value σ D.t ↔ ¬value σ D.t ≥ value σ D.u by omega,
    ← t_iff D ht,← a,← b]
  change takes (opposite D.s) (old D σ) ↔ ¬ takes D.s (old D σ)
  cases w : old D σ with
  | nil => contradiction
  | cons i is => simp [takes,opposite]

theorem u_perm (σ : Ranks 31) :
    (old D σ).Perm (D.u :: (D.TL ++ D.v)) := by
  have eq : (old D σ).Perm (D.TL ++ D.UL) := old_perm D σ
  exact eq.trans (List.perm_middle)

theorem highU_iff {σ : Ranks 31} (ht : σ ∈ paths 31 p h)
    (u : value σ D.u > value σ D.t) :
    (projected D σ).head? = some D.x ↔ value σ D.x > value σ D.u := by
  have larger := (head_iff_higher (old_sorted D σ) (u_perm D σ)).mp ((u_iff D ht).mpr u)
  have perm : (projected D σ).Perm (D.x :: D.u :: (D.TL ++ D.v)) :=
    (projected_perm D σ).trans ((show (D.TL ++ D.UL).Perm (D.u :: (D.TL ++ D.v)) from
      List.perm_middle).cons _)
  rw [head_iff_higher (projected_sorted D σ) perm,higher_cons]
  exact ⟨And.left,fun a => ⟨a,fun i hi => lt_trans (larger i hi) a⟩⟩

theorem winsU_iff {σ : Ranks 31} (ht : σ ∈ paths 31 p h) :
    projected D σ ∈ branch D.x D.u (clip D Q ok).full ↔
      value σ D.u > value σ D.t ∧ Q (partnerWord D σ) := by
  rw [branch,mem_filter,full_mem D Q ok,and_iff_right (projected_mem D ht),← u_iff D ht]
  exact and_comm

def lifted (A : Orders) := (paths 31 p h).filter fun σ => projected D σ ∈ A

def onT := lifted D (branch D.x D.t D.held.full)
def onU := lifted D (branch D.x D.u D.held.full)
def choose := (onU D).filter fun σ => Q (partnerWord D σ)

theorem onT_mem (σ : Ranks 31) :
    σ ∈ onT D ↔ σ ∈ paths 31 p h ∧ ¬value σ D.u > value σ D.t := by
  rw [onT,lifted,mem_filter]
  apply and_congr_right
  intro ht
  rw [branch,mem_filter,and_iff_right (projected_mem D ht),not_lt]
  exact t_iff D ht

theorem onU_mem (σ : Ranks 31) :
    σ ∈ onU D ↔ σ ∈ paths 31 p h ∧ value σ D.u > value σ D.t := by
  rw [onU,lifted,mem_filter]
  apply and_congr_right
  intro ht
  rw [branch,mem_filter,and_iff_right (projected_mem D ht)]
  exact u_iff D ht

theorem choose_eq :
    choose D Q = lifted D (branch D.x D.u (clip D Q ok).full) := by
  ext σ
  rw [choose,mem_filter,onU_mem,lifted,mem_filter,and_assoc]
  exact and_congr_right (fun ht => (winsU_iff D Q ok ht).symm)

theorem lifted_card (A : Orders) (ha : A ⊆ D.held.full) :
    (lifted D A).card = 31 * A.card := D.multiplicity _ ha

theorem paths_card :
    (paths 31 p h).card = 31 * D.held.full.card := by
  rw [← fibre_card,D.full_support]
  exact (D.held.final_key D.fresh.1 D.absentT D.absentU (fun _ => True)).2

theorem first :
    29 * (onT D).card = 14 * (paths 31 p h).card ∧
    29 * (onU D).card = 15 * (paths 31 p h).card := by
  rw [onT,onU,lifted_card D (branch D.x D.t D.held.full) (filter_subset _ _),lifted_card D (branch D.x D.u D.held.full) (filter_subset _ _),
    paths_card D]
  rw [mul_left_comm 29 31,mul_left_comm 14 31,mul_left_comm 29 31,mul_left_comm 15 31]
  exact ⟨congrArg (31 * ·) D.held.first_t,congrArg (31 * ·) D.held.first_u⟩

theorem clipped_card (A : Orders) (ha : A ⊆ (clip D Q ok).full) :
    (lifted D A).card = 31 * A.card :=
  lifted_card D A (fun _ hw => ((full_mem D Q ok).mp (ha hw)).1)

include ok in
theorem projected_count (n : ℕ) (hn : n * (suborders D Q).card = D.U.card) :
    n * (choose D Q).card = (onU D).card := by
  have r := ratio D Q ok n hn
  have l := (clip D Q ok).first_u
  have s := D.held.first_u
  rw [choose_eq D Q ok,clipped_card D Q ok (branch D.x D.u (clip D Q ok).full) (filter_subset _ _),
    onU,lifted_card D (branch D.x D.u D.held.full) (filter_subset _ _)]
  have eq := congrArg (fun m => n*m) l
  rw [mul_left_comm n 29,mul_left_comm n 15,r,← s] at eq
  rw [mul_left_comm n 31]
  exact congrArg (31 * ·) (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 29) eq)

def guardT := (onT D).filter (fun σ => value σ D.x > value σ D.t)
def guardU := (choose D Q).filter (fun σ => value σ D.x > value σ D.u)
def under := (choose D Q).filter (fun σ => ¬value σ D.x > value σ D.u)

/-- The first insertion is a guard on precisely one thirtieth of each branch. -/
theorem guardT_count : 30 * (guardT D).card = (onT D).card := by
  have eq : guardT D = lifted D (above D.x D.t D.held.full) := by
    ext σ
    rw [guardT,mem_filter,onT_mem,lifted,mem_filter,and_assoc]
    exact and_congr_right fun ht => by rw [loss_iff D ht,not_lt]
  rw [eq,onT,lifted_card D (above D.x D.t D.held.full) ((filter_subset _ _).trans (filter_subset _ _)),
    lifted_card D (branch D.x D.t D.held.full) (filter_subset _ _),mul_left_comm]
  exact congrArg (31 * ·) D.held.held_cases.2

theorem guardU_eq : guardU D Q = lifted D (above D.x D.u (clip D Q ok).full) := by
  ext σ
  rw [guardU,mem_filter,choose_eq D Q ok,lifted,lifted,mem_filter,mem_filter,and_assoc]
  apply and_congr_right
  intro ht
  rw [above,below,mem_filter]
  apply and_congr_right
  exact fun hu => (highU_iff D ht ((winsU_iff D Q ok ht).mp hu).1).symm

theorem under_eq : under D Q = lifted D (below D.u (clip D Q ok).full) := by
  ext σ
  rw [under,mem_filter,choose_eq D Q ok,lifted,lifted,mem_filter,mem_filter,and_assoc]
  apply and_congr_right
  intro ht
  rw [below_eq (show D.u ≠ D.x from D.held.ne_u),mem_filter]
  apply and_congr_right
  exact fun hu => not_congr (highU_iff D ht ((winsU_iff D Q ok ht).mp hu).1).symm

include ok in
theorem guardU_count :
    30 * (guardU D Q).card = (choose D Q).card := by
  rw [guardU_eq D Q ok,choose_eq D Q ok,
    clipped_card D Q ok (above D.x D.u (clip D Q ok).full) ((filter_subset _ _).trans (filter_subset _ _)),
    clipped_card D Q ok (branch D.x D.u (clip D Q ok).full) (filter_subset _ _),mul_left_comm]
  let c := clip D Q ok
  apply congrArg (31 * ·)
  change 30 * (above c.x c.u (addKey c.x c.old)).card =
    (branch c.x c.u (addKey c.x c.old)).card
  rw [above_card c.absent,branch_card c.absent]

open scoped Classical
def block (takeT : Bool) := if takeT then D.TL else D.v
def intermediate (takeT : Bool) :=
  (under D Q).filter fun σ => Higher (value σ) D.x (block D takeT)

theorem test_iff {σ : Ranks 31} (ht : (projected D σ).head? = some D.u) (takeT : Bool) :
    passes D.x D.s (fun _ => takeT) (projected D σ).tail ↔
      Higher (value σ) D.x (block D takeT) := by
  have perm : (projected D σ).Perm (D.x :: D.u :: (D.TL ++ D.v)) :=
    (projected_perm D σ).trans ((show (D.TL ++ D.UL).Perm (D.u :: (D.TL ++ D.v)) from
      List.perm_middle).cons _)
  have rem := drop_head (perm.trans (List.Perm.swap _ _ _)) ht
  have sorted := (projected_sorted D σ).tail
  have q : Shuffle.Pure D.s false D.v := fun i hi => D.sideU i (List.mem_cons_of_mem _ hi)
  cases takeT
  · have a : Shuffle.Pure (opposite D.s) true D.v := by
      intro i hi; simp [opposite,q i hi]
    have b : Shuffle.Pure (opposite D.s) false D.TL := by
      intro i hi; simp [opposite,D.sideT i hi]
    have win := select_perm (rem.trans (List.perm_append_comm.cons _)) a b D.fresh.2.2.2.1
    exact head_iff_higher (sorted.filter _) win
  · have win := select_perm rem D.sideT q
      (fun hi => D.fresh.2.2.2.2 (List.mem_cons_of_mem _ hi))
    exact head_iff_higher (sorted.filter _) win

theorem intermediate_eq (takeT : Bool) :
    intermediate D Q takeT = lifted D ((clip D Q ok).middle (fun _ => takeT)) := by
  ext σ
  rw [intermediate,mem_filter,under_eq D Q ok,lifted,lifted,mem_filter,mem_filter,and_assoc]
  apply and_congr_right
  intro _
  rw [Held.middle,mem_filter]
  apply and_congr_right
  exact fun hu => (test_iff D (mem_filter.mp hu).2 takeT).symm

include ok in
theorem intermediate_count (takeT : Bool) :
    15 * (intermediate D Q takeT).card = (under D Q).card := by
  let c := clip D Q ok
  rw [intermediate_eq D Q ok,under_eq D Q ok,
    clipped_card D Q ok (c.middle (fun _ => takeT)) ((filter_subset _ _).trans (filter_subset _ _)),
    clipped_card D Q ok (below D.u c.full) (filter_subset _ _),mul_left_comm]
  exact congrArg (31 * ·) (c.middle_count (fun _ => takeT))

end
end HeapBounds.HeldVisit.Posterior
#print axioms HeapBounds.HeldVisit.Posterior.first
#print axioms HeapBounds.HeldVisit.Posterior.projected_count
#print axioms HeapBounds.HeldVisit.Posterior.guardT_count
#print axioms HeapBounds.HeldVisit.Posterior.guardU_count
#print axioms HeapBounds.HeldVisit.Posterior.intermediate_count
