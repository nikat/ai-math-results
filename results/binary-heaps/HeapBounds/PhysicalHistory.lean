import HeapBounds.PhysicalAudit

/-! The support of a history is preserved through any recorded comparison batch. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation Truncation.Concrete Forest
open scoped Classical
noncomputable section
set_option maxHeartbeats 320000
set_option maxRecDepth 12000
set_option Elab.async false

variable {α β ι : Type} {n : ℕ}

open Inventory
variable {A : Type} {k : ℕ}

def History (x : Sample k → A) (f : A → Forest) : Prop :=
  ∀ s, (f (x s)).keys.Perm (List.range (2^k-1)) ∧
    univ.filter (fun t => x t = x s) = ranks (2^k-1) (f (x s))

namespace History
variable {x : Sample k → A} {f : A → Forest} (h : History x f)
include h

theorem mem {s t : Sample k} : t ∈ ranks (2^k-1) (f (x s)) ↔ x t = x s := by
  simp only [← (h s).2,mem_filter,mem_univ,true_and]

theorem localize (U V : Sample k → ℝ)
    (q : ∀ s : Sample k, (∑ t ∈ ranks (2^k-1) (f (x s)), U t) =
      ∑ t ∈ ranks (2^k-1) (f (x s)), V t) :
    (∑ t, U t) = ∑ t, V t := by
  let d := (univ : Finset (Sample k)).image x
  have decompose (W : Sample k → ℝ) :
      (∑ z ∈ d, ∑ σ ∈ univ.filter (fun t : Sample k => x t = z), W σ) = ∑ σ, W σ := by
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    have hi : x i ∈ d := mem_image_of_mem x (mem_univ i)
    simp [hi]
  rw [← decompose U,← decompose V]
  apply sum_congr rfl
  intro z hz
  obtain ⟨s,_,rfl⟩ := mem_image.mp hz
  rw [(h s).2]
  exact q s

theorem extend (b : Sample k → Flow α β) (g : β → Forest)
    (hn : 0 < 2^k-1) (same : ∀ s t, x s = x t → b s = b t)
    (ok : ∀ s, Same (b s).before (f (x s))) (endF : ∀ s, (b s).after = g) :
    History (fun s => (x s,(b s).get (value s))) (fun y => g y.2) := by
  intro s
  have lab := (ok s).perm.trans (h s).1
  have eq : ranks (2^k-1) (b s).before = ranks (2^k-1) (f (x s)) := by
    ext t; rw [Forest.mem,Forest.mem,(ok s).iff]
  have m : s ∈ ranks (2^k-1) (b s).before := by rw [eq,h.mem]
  obtain ⟨p,r⟩ := (b s).fibre hn lab m rfl
  rw [endF s] at p r
  refine ⟨p,Eq.trans ?_ r⟩
  rw [eq,← (h s).2]
  ext t
  simp only [mem_filter,mem_univ,true_and,Prod.mk.injEq]
  apply and_congr_right
  intro e
  rw [same t s e]

variable (a : Task ι α β) (c : Ctx)

theorem advance_on (jobs : Sample k → List ι) (hn : 0 < 2^k-1)
    (same : ∀ s t, x s = x t → jobs s = jobs t)
    (ok : ∀ s, Same (c.plug (a.prior (jobs s))) (f (x s))) :
    History (fun s => (x s,(a.batch c (jobs s)).get (value s)))
      (fun z => c.plug (a.posterior z.2)) :=
  h.extend _ _ hn (fun s t e => congrArg (a.batch c) (same s t e)) ok (fun _ => rfl)

theorem advance (jobs : A → List ι) (hn : 0 < 2^k-1)
    (ok : ∀ s, Same (c.plug (a.prior (jobs (x s)))) (f (x s))) :
    History (fun s => (x s,(a.batch c (jobs (x s))).get (value s)))
      (fun z => c.plug (a.posterior z.2)) :=
  h.advance_on a c (fun s => jobs (x s)) hn (fun _ _ e => congrArg jobs e) ok

theorem projected_on [Fintype α] (jobs : Sample k → List ι) (hn : 0 < 2^k-1)
    (same : ∀ s t, x s = x t → jobs s = jobs t)
    (ok : ∀ s, Same (c.plug (a.prior (jobs s))) (f (x s))) (g : List ι → List α → ℝ) :
    avg (fun s => g (jobs s) (a.marks (jobs s) (value s))) =
      avg (fun s => (a.product (jobs s)).eval (g (jobs s))) := by
  unfold Inventory.avg
  apply congrArg (· / (Fintype.card (Sample k) : ℝ))
  apply h.localize
  intro s
  have lab := (ok s).perm.trans (h s).1
  have eq : ranks (2^k-1) (c.plug (a.prior (jobs s))) = ranks (2^k-1) (f (x s)) := by
    ext t; rw [Forest.mem,Forest.mem,(ok s).iff]
  have d := a.price_law c (jobs s) hn lab (g (jobs s))
  rw [eq] at d
  refine (sum_congr rfl ?_).trans (d.trans ?_)
  · intro t ht; rw [same t s (h.mem.mp ht)]
  · rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl (fun t ht => by rw [same t s (h.mem.mp ht)])

theorem projected [Fintype α] (jobs : A → List ι) (hn : 0 < 2^k-1)
    (ok : ∀ s, Same (c.plug (a.prior (jobs (x s)))) (f (x s))) (g : List ι → List α → ℝ) :
    avg (fun s => g (jobs (x s)) (a.marks (jobs (x s)) (value s))) =
      avg (fun s => (a.product (jobs (x s))).eval (g (jobs (x s)))) :=
  h.projected_on a c (fun s => jobs (x s)) hn (fun _ _ e => congrArg jobs e) ok g
end History

end
end HeapBounds.Upper

#print axioms HeapBounds.Upper.History.projected
