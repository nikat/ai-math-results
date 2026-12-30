module

public import OnlineTRP.Competitive
public import OnlineTRP.Online
public import OnlineTRP.Prefix

/-!
# Deterministic online weighted traveling repairpersons

The algorithm is the same function on every input. Its decisions are
determined by the observations at the two decision times of each phase.
The existence of a final phase is a conclusion, never an input.
-/
@[expose] public section
noncomputable section
namespace OnlineTRP
variable {J : Type*} [DecidableEq J] {k : ℕ}

namespace Instance

/-- Only phases triggered by a positive activation are observable. On a
dormant input the recursion's dummy clock does not trigger any movement. -/
structure Causal (I : Instance J k) : Prop where
  zero : ∀ I', I.Agrees I' 0 → I.start.done = I'.start.done
  dormant : ¬ I.activations.Nonempty ↔ I.start.done = I.jobs
  plan : I.activations.Nonempty → ∀ (n : ℕ) (I' : Instance J k),
    I.Agrees I' (I.run n).H →
      I.run n = I'.run n ∧ I.U (I.run n) = I'.U (I'.run n) ∧
      I.plan (I.run n) = I'.plan (I'.run n)
  decision : I.activations.Nonempty → ∀ (n : ℕ) (I' : Instance J k),
    I.Agrees I' ((I.run n).H + (I.run n).H/2) →
      I.M (I.run n) = I'.M (I'.run n) ∧ I.R (I.run n) = I'.R (I'.run n) ∧
      I.run (n+1) = I'.run (n+1) ∧
      I.stop (I.run n) = I'.stop (I'.run n) ∧ I.visits (I.run n) = I'.visits (I'.run n)

theorem causal (I : Instance J k) : I.Causal := by
  refine ⟨fun _ h => h.initial_marks, no_phase, fun hp n _ h => h.at_start hp n, ?_⟩
  intro hp n I' h
  obtain ⟨_,_,hm,hr,hs⟩ := h.at_checkpoint hp n
  exact ⟨hm,hr,hs,h.execution hp n⟩

/-- In each phase all marks occur along the executed prefixes.
Every prefix starts with the fixed half-phase and can return in time. -/
def Executable (I : Instance J k) : Prop :=
  ∀ n : ℕ, let S := I.run n
    I.Feasible S ∧ I.M S ⊆ I.visits S ∧
    (I.plan S).Returns (I.visits S) I.d I.δ (I.R S - S.H) ∧
    (∀ i ∈ I.U S, (I.plan S).time i ≤ S.H/2 → i ∈ I.M S) ∧
    ∀ b, (I.stop S b = S.H/2 ∧ I.stop S b + I.stop S b ≤ I.R S - S.H) ∨
    (S.H/2 < I.stop S b ∧ ∃ j ∈ I.M S, (I.plan S).srv j = b ∧
      (I.plan S).time j = I.stop S b ∧ I.stop S b + I.d j ≤ I.R S - S.H)

theorem executable (I : Instance J k) : I.Executable := by
  intro n
  have h := I.run_feasible n
  exact ⟨h,I.marks_visited _,I.prefix_returns _ h.1.le,
    fun _ => I.early_mark _ h.1.le, I.stop_spec _ h.1.le⟩

/-- A visit log can include incidental stops. We only need it to contain
the executed appointments for each request. -/
def Covers (I : Instance J k) (n : ℕ) (V : J → Set ℝ) : Prop :=
  ∀ i ∈ I.jobs, ∀ b t, I.Witnessed n i b t → t ∈ V i

def firstService (I : Instance J k) (V : J → Set ℝ) (i : J) : ℝ :=
  sInf {t | t ∈ V i ∧ I.a i ≤ t}

theorem first_le_mark (I : Instance J k) {V : J → Set ℝ} {n : ℕ}
    (hd : (I.run n).done = I.jobs) (hv : I.Covers n V) (i : J) (hi : i ∈ I.jobs) :
    I.firstService V i ≤ (I.run n).P.time i := by
  have hm : i ∈ (I.run n).done := hd.symm ▸ hi
  apply csInf_le
  · exact ⟨I.a i,fun _ ht => ht.2⟩
  · exact ⟨hv i hi _ _ (I.witnessed n hm),
      (I.known i).trans ((I.run_feasible n).2.2.2 i hm)⟩

end Instance

/-- A causal, executable run finishes after finitely many phases. All marks
are actual visits. For every offline schedule the guarantee holds even for
the marks, hence for the first visits on or after release as well. -/
theorem online_competitive {X : Type*} [PseudoMetricSpace X]
    (o : X) (pos : J → X) (jobs : Finset J) (w a : J → ℝ)
    (hk : 0 < k) (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 ≤ a i) :
    let I := Instance.ofMetric o pos jobs w a hk hw ha
    I.Causal ∧ I.Executable ∧
    ∃ n : ℕ, (I.run n).done = jobs ∧ (I.run n).P.Valid jobs I.τ I.δ ∧
      (∀ i ∈ jobs, I.Witnessed n i ((I.run n).P.srv i) ((I.run n).P.time i)) ∧
      ∀ Q : Route J k, Q.Valid jobs I.τ I.δ →
        (∑ i ∈ jobs, w i * (I.run n).P.time i) ≤
          (33768656 / 10000000 : ℝ) * (∑ i ∈ jobs, w i * Q.time i) ∧
        ∀ V : J → Set ℝ, I.Covers n V →
          (∑ i ∈ jobs, w i * I.firstService V i) ≤
            (33768656 / 10000000 : ℝ) * (∑ i ∈ jobs, w i * Q.time i) := by
  let I := Instance.ofMetric o pos jobs w a hk hw ha
  obtain ⟨n,hd,hv,hc⟩ := metric_competitive o pos jobs w a hk hw ha
  refine ⟨I.causal,I.executable,n,hd,hv,?_,?_⟩
  · intro i hi
    exact I.witnessed n (show i ∈ (I.run n).done from hd.symm ▸ hi)
  · intro Q hQ
    refine ⟨hc Q hQ,fun V hV => ?_⟩
    exact (I.cost_bound (P := (I.run n).P) (I.first_le_mark hd hV)).trans (hc Q hQ)

end OnlineTRP

#print axioms OnlineTRP.online_competitive
#print axioms OnlineTRP.Certificate.hasCutLaws

