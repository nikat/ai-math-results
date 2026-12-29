import HeapBounds.HeldOrder
import HeapBounds.Passage

/-!
# Compiling a terminating adaptive computation

An instruction can inspect its state, which may include sorted pools,
flags, a stack or previous comparison results. It cannot read any rank.
Only an actual comparison can branch on a key. A single operation can
represent arbitrary bookkeeping between consecutive comparisons.

Compilation needs no uniform running time estimate. Completed executions
on the finite rank space give a sufficient fuel bound. Execution logs
are preserved, including when the first phase returns a state from which
the second phase resumes.
-/
namespace HeapBounds.Adaptive
open HeapBounds.Shuffle HeapBounds.Shuffle.Early HeapBounds.Regroup Finset
open scoped Classical
noncomputable section

inductive Action (S A : Type) where
  | done (a : A)
  | ask (i j : ℕ) (yes no : S)

variable {S A : Type}

/-- A terminating execution with the indicated log and return value. -/
inductive Exec (step : S → Action S A) (v : ℕ → ℕ) : S → List Obs → A → Prop
  | done {s a} : step s = .done a → Exec step v s [] a
  | yes {s i j y n h a} : step s = .ask i j y n → v i ≥ v j →
      Exec step v y h a → Exec step v s (test v i j :: h) a
  | no {s i j y n h a} : step s = .ask i j y n → ¬v i ≥ v j →
      Exec step v n h a → Exec step v s (test v i j :: h) a

/-- The fallback is unreachable on the certified inputs. At fuel zero
the program may still finish with an arbitrary continuation. -/
def compile (step : S → Action S A) (finish : A → Prog) : ℕ → S → Prog
  | 0, s => match step s with
    | .done a => finish a
    | .ask _ _ _ _ => .pure .nil
  | f+1, s => match step s with
    | .done a => finish a
    | .ask i j y n => .cmp i j (compile step finish f y) (compile step finish f n)

variable {step : S → Action S A} {v : ℕ → ℕ} {s : S} {h : List Obs} {a : A}

theorem Exec.compile_eq (p : Exec step v s h a) (finish : A → Prog)
    {fuel : ℕ} (hf : h.length ≤ fuel) :
    trace (compile step finish fuel s) v = h ++ trace (finish a) v ∧
    (compile step finish fuel s).run v = (finish a).run v := by
  induction p generalizing fuel with
  | done e => cases fuel <;> simp [compile,e]
  | yes e t _ ih =>
    cases fuel with
    | zero => simp at hf
    | succ f =>
      obtain ⟨th,rh⟩ := ih (Nat.le_of_succ_le_succ hf)
      simp [compile,e,trace,Prog.run,t,th,rh]
  | no e t _ ih =>
    cases fuel with
    | zero => simp at hf
    | succ f =>
      obtain ⟨th,rh⟩ := ih (Nat.le_of_succ_le_succ hf)
      simp [compile,e,trace,Prog.run,t,th,rh]

theorem Exec.cost (p : Exec step v s h a) (finish : A → Prog)
    {fuel : ℕ} (hf : h.length ≤ fuel) :
    (compile step finish fuel s).cost v = h.length + (finish a).cost v := by
  rw [← trace_length,(p.compile_eq finish hf).1,List.length_append,trace_length]

theorem Exec.answers (p : Exec step v s h a) : ∀ e ∈ h, Answers v e := by
  induction p with
  | done => simp
  | yes _ _ _ ih | no _ _ _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl|he
    · rfl
    · exact ih e he

theorem Exec.deterministic {w : ℕ → ℕ} {k : List Obs} {b : A}
    (p : Exec step v s h a) (q : Exec step w s k b) (head : h <+: k) :
    h = k ∧ a = b := by
  induction p generalizing k b with
  | done e =>
    cases q with
    | done f => rw [e] at f; exact ⟨rfl,Action.done.inj f⟩
    | yes f _ _ | no f _ _ => rw [e] at f; contradiction
  | yes e t _ ih =>
    cases q with
    | done f => rw [e] at f; contradiction
    | yes f u q =>
      rw [e] at f
      cases f
      obtain ⟨fst,snd⟩ := List.cons_prefix_cons.mp head
      obtain ⟨rfl,rfl⟩ := ih q snd
      exact ⟨congrArg (· :: _) fst,rfl⟩
    | no f u q =>
      rw [e] at f
      cases f
      simp [test,t,u] at head
  | no e t _ ih =>
    cases q with
    | done f => rw [e] at f; contradiction
    | yes f u q =>
      rw [e] at f
      cases f
      simp [test,t,u] at head
    | no f u q =>
      rw [e] at f
      cases f
      obtain ⟨fst,snd⟩ := List.cons_prefix_cons.mp head
      obtain ⟨rfl,rfl⟩ := ih q snd
      exact ⟨congrArg (· :: _) fst,rfl⟩

/-- A comparison mentioned in a reached branch is exactly a label used
on that execution. Unreached branches need no checks. -/
theorem uses_of_trace {p : Prog} {keys : List ℕ}
    (ok : ∀ e ∈ trace p v, e.left ∈ keys ∧ e.right ∈ keys) : p.Uses v keys := by
  induction p with
  | pure => trivial
  | cmp i j y n hy hn =>
    rw [trace] at ok
    obtain ⟨l,r⟩ := ok _ List.mem_cons_self
    refine ⟨l,r,?_⟩
    split
    · rename_i t
      rw [ite_eq_left t] at ok
      exact hy (fun e he => ok e (List.mem_cons_of_mem _ he))
    · rename_i t
      rw [ite_eq_right t] at ok
      exact hn (fun e he => ok e (List.mem_cons_of_mem _ he))

/-- At return it suffices to certify the edges, including edges whose
comparisons follow by transitivity through keys moved to other blocks. -/
def Below (h : List Obs) (x : ℕ) : Tree → Prop
  | .nil => True
  | .node y _ _ => Above h x y

def Certified (h : List Obs) : Tree → Prop
  | .nil => True
  | .node x l r =>
    Certified h l ∧ Certified h r ∧ Below h x l ∧ Below h x r

theorem Above.le {i j : ℕ} (a : Above h i j) (ok : ∀ e ∈ h, Answers v e) :
    v j ≤ v i := by
  induction a with
  | refl => exact le_rfl
  | yes e => simpa [Answers,eq_comm] using ok _ e
  | no e =>
    have u := ok _ e
    simp [Answers] at u
    omega
  | trans _ _ x y => exact y.trans x

theorem Below.bound {x : ℕ} {t : Tree} (b : Below h x t) (hp : t.Heap v)
    (ok : ∀ e ∈ h, Answers v e) : ∀ y ∈ t.keys, v y ≤ v x := by
  cases t with
  | nil => simp [Tree.keys]
  | node z l r =>
    have hz := Above.le (show Above h x z from b) ok
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact hz
    · exact (hp.2.2 y hy).trans hz

theorem Certified.heap {t : Tree} (ht : Certified h t)
    (ok : ∀ e ∈ h, Answers v e) : t.Heap v := by
  induction t with
  | nil => trivial
  | node x l r hl hr =>
    obtain ⟨a,b,c,d⟩ := ht
    refine ⟨hl a,hr b,?_⟩
    intro y hy
    rcases List.mem_append.mp hy with hy|hy
    · exact c.bound (hl a) ok y hy
    · exact d.bound (hr b) ok y hy

/-- A two-phase implementation. The interface value is an ordinary return
value of the first machine, never an extra read of the input. -/
structure Phases (n : ℕ) where
  First : Type
  Frontier : Type
  Last : Type
  lower : First → Action First Frontier
  upper : Last → Action Last Tree
  start : First
  resume : Frontier → Last
  firstLog : Ranks n → List Obs
  lastLog : Ranks n → List Obs
  state : Ranks n → Frontier
  out : Ranks n → Tree
  first : ∀ σ, Exec lower (value σ) start (firstLog σ) (state σ)
  last : ∀ σ, Exec upper (value σ) (resume (state σ)) (lastLog σ) (out σ)

namespace Phases

variable {n : ℕ} (d : Phases n)

def history (σ : Ranks n) := d.firstLog σ ++ d.lastLog σ

def fuel (f : Ranks n → List Obs) := univ.sup (fun σ => (f σ).length)

theorem fuel_ge (f : Ranks n → List Obs) (σ : Ranks n) : (f σ).length ≤ fuel f :=
  Finset.le_sup (f := fun τ => (f τ).length) (mem_univ σ)

def resumeProg (z : d.Frontier) :=
  compile d.upper Prog.pure (fuel d.lastLog) (d.resume z)

def program := compile d.lower d.resumeProg (fuel d.firstLog) d.start

theorem simulation (σ : Ranks n) :
    trace d.program (value σ) = d.history σ ∧ d.program.run (value σ) = d.out σ := by
  have p := (d.first σ).compile_eq d.resumeProg (fuel_ge _ σ)
  have q := (d.last σ).compile_eq Prog.pure (fuel_ge _ σ)
  unfold program
  rw [p.1,p.2,resumeProg,q.1,q.2]
  simp [trace,history,Prog.run]

theorem cost (σ : Ranks n) :
    d.program.cost (value σ) = (d.firstLog σ).length + (d.lastLog σ).length := by
  rw [← trace_length,(d.simulation σ).1,history,List.length_append]

theorem mean_logs :
    mean n d.program = ((∑ σ, ((d.firstLog σ).length : ℝ)) +
      ∑ σ, ((d.lastLog σ).length : ℝ)) / Fintype.card (Ranks n) := by
  simp only [mean,d.cost,Nat.cast_add,sum_add_distrib]

/-- One structural condition per output, with checks restricted to
labels on the actual path. -/
structure Valid (t : Tree) : Prop where
  shape : ∀ σ, (d.out σ).shape = t.shape
  keys : ∀ σ, (d.out σ).keys.Perm t.keys
  edges : ∀ σ, Certified (d.history σ) (d.out σ)
  tested : ∀ σ, ∀ e ∈ d.history σ, e.left ∈ t.keys ∧ e.right ∈ t.keys

theorem good {t : Tree} (ok : d.Valid t) : Good n t d.program := by
  intro σ
  change (d.program.run (value σ)).shape = t.shape ∧ _
  have heap := (ok.edges σ).heap (v := value σ) (by
    intro e he
    rcases List.mem_append.mp he with he|he
    · exact (d.first σ).answers _ he
    · exact (d.last σ).answers _ he)
  simp only [(d.simulation σ).2]
  refine ⟨ok.shape σ,ok.keys σ,heap,uses_of_trace ?_⟩
  rw [(d.simulation σ).1]
  exact ok.tested σ

/-- A complete phase transcript cannot be a proper prefix of another
one. Even a phase of zero comparisons obeys this stopping rule. -/
theorem stopped (σ τ : Ranks n) (head : d.firstLog σ <+: d.firstLog τ) :
    d.firstLog σ = d.firstLog τ ∧ d.state σ = d.state τ :=
  (d.first σ).deterministic (d.first τ) head

theorem reached (σ : Ranks n) : d.firstLog σ <+: trace d.program (value σ) := by
  rw [(d.simulation σ).1]
  exact ⟨_,rfl⟩

theorem seen {t : Tree} (fits : Fits n t) (ok : d.Valid t) (σ : Ranks n) :
    Seen n d.program (d.firstLog σ) := seen_of_good fits (d.good ok) (d.reached σ)

/-- The event of reaching a phase boundary is exactly a prefix event
of the compiled two-phase program. -/
theorem at_cut (σ τ : Ranks n) :
    d.firstLog τ = d.firstLog σ ↔ d.firstLog σ <+: trace d.program (value τ) := by
  constructor
  · intro e
    rw [← e]
    exact d.reached τ
  · intro p
    have q := d.reached τ
    rcases List.prefix_or_prefix_of_prefix p q with h|h
    · exact (d.stopped σ τ h).1.symm
    · exact (d.stopped τ σ h).1

theorem cut_compatible {t : Tree} (fits : Fits n t) (ok : d.Valid t) (σ τ : Ranks n) :
    d.firstLog τ = d.firstLog σ ↔ Compatible (word τ) (d.firstLog σ) :=
  (d.at_cut σ τ).trans ((d.seen fits ok σ).compatible τ)

/-- Histories alone recover the whole saved state, including adaptive
pairings, even on runs that differ after the cut. -/
theorem state_same {t : Tree} (fits : Fits n t) (ok : d.Valid t) (σ τ : Ranks n)
    (h : Compatible (word τ) (d.firstLog σ)) : d.state τ = d.state σ :=
  (d.stopped τ σ ((d.cut_compatible fits ok σ τ).mpr h ▸ List.prefix_refl _)).2

/-- Re-express any rank statistic on descending orders. The value
chosen off the set of permutations is irrelevant to every sum below. -/
def onOrder (f : Ranks n → ℝ) (w : Word) : ℝ :=
  if z : w.Perm (List.range n) then f (word_surjective z).choose else 0

theorem read_order (f : Ranks n → ℝ) (σ : Ranks n) : onOrder f (word σ) = f σ := by
  rw [onOrder,dite_eq_left (word_perm σ)]
  exact congrArg f (word_injective n (word_surjective (word_perm σ)).choose_spec)

theorem cut_sum {t : Tree} (fits : Fits n t) (ok : d.Valid t)
    (σ : Ranks n) (f : Ranks n → ℝ) :
    (∑ τ with d.firstLog τ = d.firstLog σ, f τ) =
      ∑ w ∈ orders (List.range n) (d.firstLog σ), onOrder f w := by
  have pref : (univ.filter fun τ => d.firstLog τ = d.firstLog σ) =
      paths n d.program (d.firstLog σ) := by
    ext τ
    simp only [mem_paths,mem_filter,mem_univ,true_and,d.at_cut]
  have fe : orders (List.range n) (d.firstLog σ) = fibre n d.program (d.firstLog σ) := by
    ext w
    rw [mem_orders,(d.seen fits ok σ).mem_fibre]
  rw [pref,fe,fibre,sum_image (word_injective n).injOn]
  simp only [read_order]

/-- A local identity on compatible orders suffices for the conditional
price identity used by the ledger, including empty histories. -/
theorem cond {t : Tree} (fits : Fits n t) (ok : d.Valid t)
    {X Y : Ranks n → ℝ}
    (h : ∀ σ, (∑ w ∈ orders (List.range n) (d.firstLog σ), onOrder X w) =
      ∑ w ∈ orders (List.range n) (d.firstLog σ), onOrder Y w) (k : ℕ) :
    Cond (rankWeight n k) d.firstLog X Y := by
  intro l
  have split (f : Ranks n → ℝ) :
      Regroup.expect (onHistory (rankWeight n k) d.firstLog l) f =
      ((1 / (Fintype.card (Ranks n) : ℝ)) / (2:ℝ)^k) * ∑ τ with d.firstLog τ = l, f τ := by
    simp [Regroup.expect,onHistory,rankWeight,ite_mul,← sum_filter,← mul_sum]
  rw [split,split]
  by_cases ex : ∃ σ, d.firstLog σ = l
  · obtain ⟨σ,rfl⟩ := ex
    rw [d.cut_sum fits ok σ X,d.cut_sum fits ok σ Y,h]
  · have ne : ∀ σ, d.firstLog σ ≠ l := by simpa using ex
    simp [ne]

def remaining (σ : Ranks n) : ℝ := (d.lastLog σ).length

/-- A comparison in the first phase is assigned to exactly one pair
or to the lower part of the computation. This also allows interleaving
individual fills. -/
abbrev Site (r : ℕ) := Unit ⊕ Fin (r*4) ⊕ Fin (r*2) ⊕ Fin r

def charge (c : Chain (Ranks n)) (σ : Ranks n) : Site c.roots → ℝ
  | .inl _ => c.lower σ
  | .inr (.inl i) => c.six.fill i σ
  | .inr (.inr (.inl i)) => c.seven.fill i σ
  | .inr (.inr (.inr i)) => c.eight.fill i σ

structure Assignment (c : Chain (Ranks n)) where
  tag : ∀ σ, Fin (d.firstLog σ).length → Site c.roots
  bySite : ∀ σ j, charge c σ j = ((univ.filter fun i => tag σ i = j).card : ℝ)

theorem charge_sum (c : Chain (Ranks n)) (σ : Ranks n) :
    (∑ j, charge c σ j) = c.paid σ := by
  simp [Fintype.sum_sum_type,charge,Chain.paid,total,add_assoc]

theorem paid {c : Chain (Ranks n)} (u : d.Assignment c) (σ : Ranks n) :
    c.paid σ = ((d.firstLog σ).length : ℝ) := by
  have e := sum_card_fiberwise_eq_card_filter univ univ (u.tag σ)
  simp only [mem_univ,filter_true,card_univ,Fintype.card_fin] at e
  rw [← charge_sum]
  simp only [u.bySite]
  exact_mod_cast e

theorem counted {c : Chain (Ranks n)} (u : d.Assignment c) (σ : Ranks n) :
    rankCost n d.program σ = c.paid σ + d.remaining σ := by
  rw [rankCost,d.cost,d.paid u,remaining,Nat.cast_add]

end Phases

open Phases

/-- Construction of a concrete finite-height comparison run from labels,
comparison traces, assignments and identities on the compatible orders. -/
structure Implementation (k : ℕ) where
  t : Tree
  perfect : Perfect k t
  fits : Fits t.keys.length t
  machine : Phases t.keys.length
  valid : machine.Valid t
  c : Chain (Ranks t.keys.length)
  assign : machine.Assignment c
  checks : c.Checks (rankWeight t.keys.length k)
  continuation : ∀ σ,
    (∑ w ∈ orders (List.range t.keys.length) (machine.firstLog σ), onOrder machine.remaining w) =
      ∑ w ∈ orders (List.range t.keys.length) (machine.firstLog σ),
        onOrder (c.upper + total c.p8) w

namespace Implementation
variable {k : ℕ} (r : Implementation k)

def run : Run k where
  tree := r.t
  prog := r.machine.program
  perfect := r.perfect
  fits := r.fits
  output := r.machine.good r.valid
  chain := r.c
  layers := r.checks
  FinalHistory := List Obs
  observed := r.machine.firstLog
  tail := r.machine.remaining
  counted := r.machine.counted r.assign
  ordinary := r.machine.cond r.fits r.valid r.continuation k

def ledger := r.c.ledger (rankWeight r.t.keys.length k)

theorem valid_ledger : r.ledger.valid k := r.run.valid

theorem runs {L : ℕ → Ledger}
    (build : ∀ j ≥ 9, ∃ p : Implementation j, p.ledger = L j) :
    ∀ j ≥ 9, ∃ z : Run j, z.ledger = L j := by
  intro j hj
  obtain ⟨p,hp⟩ := build j hj
  exact ⟨p.run,hp⟩

end Implementation
end
end HeapBounds.Adaptive

#print axioms HeapBounds.Adaptive.Exec.compile_eq
#print axioms HeapBounds.Adaptive.Phases.simulation
#print axioms HeapBounds.Adaptive.Phases.good
#print axioms HeapBounds.Adaptive.Phases.cond
#print axioms HeapBounds.Adaptive.Phases.counted
#print axioms HeapBounds.Adaptive.Implementation.runs
