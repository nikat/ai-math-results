import DualColoring.DirectColors

/-!
# A constructive all-graph trial

The deterministic preprocessing computes the entire tape shape. A
zero-draw branch has one tape. The trial uses a single independent block
per power-sum variable and reuses those samples throughout recovery.
-/

namespace DualColoring.Direct
open Sieve Circuit

structure Experiment (α : Type) where
  width : Nat
  draws : Nat
  run : List Nat → Option α

variable {α β : Type}

def Experiment.space (E : Experiment α) := tapes E.width E.draws

def Experiment.bits (E : Experiment α) := E.draws * E.width

theorem Experiment.length (E : Experiment α) : E.space.length = 2^E.bits :=
  tape_length _ _

def Experiment.misses (E : Experiment α) :=
  E.space.countP fun xs => (E.run xs).isNone

def deterministic (x : Option α) : Experiment α := ⟨0,0,fun _ => x⟩

def transform (E : Experiment α) (f : α → Option β) : Experiment β :=
  ⟨E.width,E.draws,fun xs => (E.run xs).bind f⟩

structure Guarantee (E : Experiment α) (k : Nat) (yes : Prop) (goal : α → Prop) : Prop where
  sound : ∀ xs, ∀ x, E.run xs = some x → goal x
  success : yes → 128 * E.misses < E.space.length
  bound : E.bits ≤ bitLimit k

theorem reject {k : Nat} {yes : Prop} {goal : α → Prop} (h : ¬ yes) :
    Guarantee (deterministic none) k yes goal :=
  ⟨fun _ _ he => by contradiction,fun e => False.elim (h e),Nat.zero_le _⟩

theorem accept {k : Nat} {yes : Prop} {goal : α → Prop} {x : α} (h : goal x) :
    Guarantee (deterministic (some x)) k yes goal := by
  exact ⟨fun _ y e => (Option.some.inj e) ▸ h,fun _ => Nat.lt_succ_self _,Nat.zero_le _⟩

theorem convert {E : Experiment α} {k : Nat} {yes : Prop} {g : α → Prop}
    (h : Guarantee E k yes g) {f : α → Option β} {q : β → Prop}
    (valid : ∀ x, g x → ∃ y, f x = some y ∧ q y) :
    Guarantee (transform E f) k yes q := by
  constructor
  · intro xs y he
    change (E.run xs).bind f = some y at he
    cases e : E.run xs with
    | none => rw [e] at he; contradiction
    | some x =>
      obtain ⟨z,hf,hq⟩ := valid _ (h.sound _ _ e)
      rw [e,Option.bind_some,hf] at he
      exact Option.some.inj he ▸ hq
  · intro pos
    have same : (transform E f).misses = E.misses := by
      unfold Experiment.misses
      apply List.countP_congr
      intro xs _
      change ((E.run xs).bind f).isNone = true ↔ (E.run xs).isNone = true
      cases e : E.run xs with
      | none => rfl
      | some x =>
        obtain ⟨z,hf,hq⟩ := valid _ (h.sound _ _ e)
        rw [Option.bind_some,hf]
        rfl
    rw [same]
    exact h.success pos
  · exact h.bound

def algebra (K : Kernel) : Experiment Blocks :=
  ⟨width (degree K), K.t, sample K⟩

theorem algebra_correct (K : Kernel) {k : Nat} (ht : 0<K.t) (le : K.t≤k)
    (small : K.N ≤ 2*M K) (lo : K.t ≤ M K) (hi : M K ≤ limit K.t) :
    Guarantee (algebra K) k (Feasible K.G K.N K.t) (Goal K.G K.N K.t) := by
  refine ⟨fun _ _ ok => eligible_goal (sample_sound K ht small ok),?_,kernel_bits ht le lo hi⟩
  intro yes
  obtain ⟨p,hp⟩ := feasible_iff.mp yes
  exact sample_bound K ht small hp

variable (X : Input)

abbrev graph := X.reduced
abbrev size := X.N
abbrev rank := X.t

theorem reduction_iff : X.yes ↔ Feasible X.reduced X.N X.t := by
  rw [X.reduction,feasible_iff]
  simp only [mem_eligible]

theorem empty_kernel (hz : X.t = 0) : X.N = 0 := by
  by_cases h : X.N=0
  · exact h
  have := X.degree 0 (by omega)
  omega

def residual : Experiment Blocks :=
  if X.t = 0 then deterministic (some [])
  else if X.r = 0 then deterministic none
  else
    let E := edges X.reduced X.N
    if E.length < X.t then deterministic none
    else if limit X.t < E.length then deterministic (some (complete X.N (greedy X.t E)))
    else if h : X.t ≤ (support X.reduced X.N).length then
      let K := compress X.reduced X.N X.t X.degree h
      transform (algebra K)
        (fun p => some (complete X.N (relist (support X.reduced X.N) p)))
    else deterministic none

theorem residual_correct :
    Guarantee (residual X) X.k X.yes (Goal X.reduced X.N X.t) := by
  unfold residual
  split
  next h =>
    apply accept
    rw [empty_kernel X h,h]
    exact ⟨⟨List.Perm.refl _,by simp⟩,rfl⟩
  next ht =>
    split
    next hz =>
      apply reject
      rintro ⟨c,h,_⟩
      have hn : 0 < X.vertices.length :=
        Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero ht) (Nat.le_trans X.rank X.order)
      have := h X.vertices[0] (List.getElem_mem hn)
      omega
    dsimp only
    split
    next lo =>
      exact reject (fun yes => (Nat.not_le_of_gt lo) (edge_lower ((reduction_iff X).mp yes)))
    next lo =>
      split
      next many => exact accept (greedy_goal X.degree many)
      next few =>
        split
        next enough =>
          let K := compress X.reduced X.N X.t X.degree enough
          have e : M K = (edges X.reduced X.N).length := compress_size _ _ _ _ _
          have small : K.N ≤ 2*M K := by rw [e]; exact support_bound _ _
          have h : Guarantee (algebra K) X.k X.yes (Goal K.G K.N K.t) := by
            have ok := algebra_correct K (Nat.pos_of_ne_zero ht) X.parameter small
              (by rw [e]; exact Nat.le_of_not_gt lo) (by rw [e]; exact Nat.le_of_not_gt few)
            exact ⟨ok.sound,fun yes => ok.success
              (support_feasible ((reduction_iff X).mp yes)).2,ok.bound⟩
          exact convert h (fun _ g => ⟨_,rfl,expand_goal g⟩)
        next notEnough =>
          exact reject (fun yes => notEnough (support_feasible ((reduction_iff X).mp yes)).1)

def algorithm : Experiment Colors := transform (residual X) (checked X)

theorem algorithm_correct :
    Guarantee (algorithm X) X.k X.yes (Proper X.graph X.vertices X.r) :=
  convert (residual_correct X) (fun p h => ⟨color X p,checked_eq X h,color_proper X h⟩)

theorem no_false_positive (h : ¬X.yes) (xs : List Nat) : (algorithm X).run xs = none := by
  cases e : (algorithm X).run xs with
  | none => rfl
  | some c => exact False.elim (h ⟨c,(algorithm_correct X).sound xs c e⟩)

end DualColoring.Direct
