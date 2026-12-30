module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Exact value queries and the minimizer family of a supplied chain

Labels are numbered by their positions in the supplied permutation.
The strategy may query an arbitrary subset and branch on its exact real value.
-/

@[expose] public section
noncomputable section

open Finset

namespace ChainRecovery

abbrev Row (n : ℕ) := Finset (Fin n)
abbrev Matrix (n : ℕ) := Fin n → Row n
abbrev Table (n : ℕ) := Row n → ℝ

variable {n : ℕ} {α β : Type}

inductive Tree (n : ℕ) (α : Type)
  | done (ans : α)
  | ask (S : Row n) (next : ℝ → Tree n α)

namespace Tree

def output : Tree n α → Table n → α
  | .done x, _ => x
  | .ask S k, f => (k (f S)).output f

def cost : Tree n α → Table n → ℕ
  | .done _, _ => 0
  | .ask S k, f => (k (f S)).cost f + 1

def bind : Tree n α → (α → Tree n β) → Tree n β
  | .done x, h => h x
  | .ask S k, h => .ask S (fun a => (k a).bind h)

@[simp] theorem output_bind (t : Tree n α) (h : α → Tree n β) (f : Table n) :
    (t.bind h).output f = (h (t.output f)).output f := by
  induction t with
  | done => rfl
  | ask S k ih => exact ih _

@[simp] theorem cost_bind (t : Tree n α) (h : α → Tree n β) (f : Table n) :
    (t.bind h).cost f = t.cost f + (h (t.output f)).cost f := by
  induction t with
  | done => simp [bind, cost, output]
  | ask S k ih => simp [bind, cost, output, ih, Nat.add_right_comm]

end Tree

def Submodular (f : Table n) : Prop :=
  ∀ A B, f (A ∩ B) + f (A ∪ B) ≤ f A + f B

def IsMin (f : Table n) (A : Row n) : Prop := ∀ B, f A ≤ f B

/-- All prefixes in the specified order, including both endpoints, attain the minimum. -/
structure Legal (f : Table n) : Prop where
  submod : Submodular f
  empty : IsMin f ∅
  atPrefix : ∀ i : Fin n, IsMin f (Iic i)

def Requires (f : Table n) (i j : Fin n) : Prop :=
  ∀ A, IsMin f A → i ∈ A → j ∈ A

open scoped Classical in
def truth (f : Table n) (i : Fin n) : Row n := (Iio i).filter (Requires f i)

/-- A row lists the strict consequences of including its index. -/
def Closed (G : Matrix n) (A : Row n) : Prop := ∀ i ∈ A, G i ⊆ A

def Correct (t : Tree n (Matrix n)) (f : Table n) : Prop :=
  ∀ A, IsMin f A ↔ Closed (t.output f) A

theorem mem_truth {f : Table n} {i j : Fin n} :
    j ∈ truth f i ↔ j < i ∧ Requires f i j := by
  classical
  simp [truth]

theorem truth_lt {f : Table n} {i j : Fin n} (h : j ∈ truth f i) : j < i :=
  (mem_truth.mp h).1

theorem truth_trans {f : Table n} {i j k : Fin n} (h : j ∈ truth f i)
    (g : k ∈ truth f j) : k ∈ truth f i :=
  mem_truth.mpr ⟨(truth_lt g).trans (truth_lt h), fun S hs hi =>
    (mem_truth.mp g).2 S hs ((mem_truth.mp h).2 S hs hi)⟩

theorem IsMin.inter_union {f : Table n} {A B : Row n} (hf : Submodular f)
    (ha : IsMin f A) (hb : IsMin f B) : IsMin f (A ∩ B) ∧ IsMin f (A ∪ B) := by
  have h := hf A B
  exact ⟨fun C => by linarith [ha C, hb (A ∪ B)], fun C => by linarith [ha (A ∩ B), hb C]⟩

theorem Legal.least {f : Table n} (hf : Legal f) (i : Fin n) :
    IsMin f (insert i (truth f i)) := by
  classical
  let A := insert i (truth f i)
  have aux (T : Row n) (hT : Disjoint T A) :
      ∃ B, IsMin f B ∧ i ∈ B ∧ Disjoint T B := by
    induction T using Finset.induction_on with
    | empty => exact ⟨Iic i, hf.atPrefix i, by simp, by simp⟩
    | @insert j T _ ih =>
      rw [disjoint_insert_left] at hT
      obtain ⟨B, hb, hi, hd⟩ := ih hT.2
      have hn : ¬ Requires f i j := by
        intro h
        apply hT.1
        obtain hle := mem_Iic.mp (h _ (hf.atPrefix i) (by simp))
        rcases hle.eq_or_lt with rfl | hlt
        · simp [A]
        · exact mem_insert_of_mem (mem_truth.mpr ⟨hlt,h⟩)
      unfold Requires at hn
      push Not at hn
      obtain ⟨C,hc,hi',hj⟩ := hn
      refine ⟨B ∩ C, (IsMin.inter_union hf.submod hb hc).1, mem_inter.mpr ⟨hi,hi'⟩, ?_⟩
      rw [disjoint_insert_left]
      exact ⟨fun h => hj (mem_inter.mp h).2, hd.mono_right inter_subset_left⟩
  obtain ⟨B,hb,hi,hd⟩ := aux (univ \ A) (disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2)
  have he : B = A := by
    apply Subset.antisymm
    · intro j hj
      by_contra hn
      exact disjoint_left.mp hd (mem_sdiff.mpr ⟨mem_univ j,hn⟩) hj
    · intro j hj
      rcases mem_insert.mp hj with rfl|hm
      · exact hi
      exact (mem_truth.mp hm).2 B hb hi
  rw [he] at hb
  exact hb

theorem Legal.min_iff {f : Table n} (hf : Legal f) (S : Row n) :
    IsMin f S ↔ Closed (truth f) S := by
  classical
  refine ⟨fun h i hi j hj => (mem_truth.mp hj).2 S h hi, fun h => ?_⟩
  have aux (T : Row n) : IsMin f (T.biUnion fun i => insert i (truth f i)) := by
    induction T using Finset.induction_on with
    | empty => simpa using hf.empty
    | @insert i T _ ih =>
      rw [biUnion_insert]
      exact (IsMin.inter_union hf.submod (hf.least i) ih).2
  have he : (S.biUnion fun i => insert i (truth f i)) = S := by
    ext j
    rw [mem_biUnion]
    constructor
    · rintro ⟨i,hi,hj⟩
      rcases mem_insert.mp hj with rfl | hm
      · exact hi
      · exact h i hi hm
    · exact fun hj => ⟨j,hj,mem_insert_self _ _⟩
  exact he ▸ aux S

/-- The label i is present, and each earlier label that would force a
member of S is absent. Only rows before i are consulted. -/
def groupSet (i : Fin n) (G : Matrix n) (S : Row n) : Row n :=
  insert i ((Iio i).filter fun x => x ∉ S ∧ Disjoint (G x) S)

theorem Legal.group_iff {f : Table n} (hf : Legal f)
    (i : Fin n) (G : Matrix n) (hG : ∀ x < i, G x = truth f x) (S : Row n) :
    f (groupSet i G S) = f ∅ ↔ Disjoint (truth f i) S := by
  have hm (A : Row n) : f A = f ∅ ↔ Closed (truth f) A := by
    rw [← hf.min_iff]
    exact ⟨fun h B => h.le.trans (hf.empty B), fun h => le_antisymm (h _) (hf.empty _)⟩
  rw [hm]
  constructor
  · intro hc
    apply disjoint_left.mpr
    intro j hj hs
    have h := hc i (mem_insert_self _ _) hj
    rcases mem_insert.mp h with he | he
    · exact (truth_lt hj).ne he
    exact (mem_filter.mp he).2.1 hs
  · intro hd x hx j hj
    have h : x ≤ i ∧ Disjoint (truth f x) S := by
      rcases mem_insert.mp hx with rfl | hx
      · exact ⟨le_rfl,hd⟩
      obtain ⟨hxi,_,hdx⟩ := mem_filter.mp hx
      have hlt := mem_Iio.mp hxi
      rw [hG x hlt] at hdx
      exact ⟨hlt.le,hdx⟩
    have hji := (truth_lt hj).trans_le h.1
    refine mem_insert_of_mem (mem_filter.mpr ⟨mem_Iio.mpr hji, disjoint_left.mp h.2 hj, ?_⟩)
    rw [hG j hji]
    exact h.2.mono_left (fun _ hk => truth_trans hj hk)

end ChainRecovery
