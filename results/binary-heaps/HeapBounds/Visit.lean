import HeapBounds.Evaluation

/-! A ledger of the visit costs and deferred completion of a block.
s = 0 includes the formation visit. s = 1 starts after formation. -/
namespace HeapBounds.Truncation
open Routing
noncomputable section

structure Visits (k s : ℕ) (F : ℝ) where
  charged : Pay
  finish : Pay
  start : charged [] ∈ Set.Icc 0 ((1-(s:ℝ)) * visitBound k)
  more : ∀ w a, charged (w ++ [a]) - charged w ∈ Set.Icc 0 (visitBound k : ℝ)
  closure : ∀ w, finish w ∈ Set.Icc 0 F

namespace Visits
variable {k s : ℕ} {F : ℝ} (p : Visits k s F)

def total (w : Word) : ℝ := p.charged w + p.finish w

theorem range (w : Word) : p.total w ∈
    Set.Icc 0 ((((w.length:ℝ)+1-s) * visitBound k) + F) := by
  have hh : p.charged w ∈ Set.Icc 0 (((w.length:ℝ)+1-s) * visitBound k) := by
    induction w using List.reverseRecOn with
    | nil => simpa using p.start
    | append_singleton w a ih =>
      obtain ⟨h,j⟩ := p.more w a
      constructor
      · linarith [ih.1]
      · simp only [List.length_append,List.length_cons,List.length_nil]
        push_cast
        linarith [ih.2]
  exact ⟨add_nonneg hh.1 (p.closure w).1,add_le_add hh.2 (p.closure w).2⟩

theorem per_visit : Lipschitz p.total ((visitBound k:ℝ) + F) := by
  intro w a
  obtain ⟨c,d⟩ := p.more w a
  obtain ⟨b,e⟩ := p.closure w
  obtain ⟨f,g⟩ := p.closure (w++[a])
  unfold total
  rw [abs_le]
  constructor <;> linarith [show (0:ℝ) ≤ visitBound k by positivity]

end Visits

structure Switch (k s : ℕ) where
  before : Visits k s (finishBound k)
  after : Visits k s (finishBound k)
  kind : s ≤ 1

namespace Switch
variable {k s : ℕ} (p : Switch k s)

def test (s : ℕ) (w : Word) : ℝ := if w = [] then 1-(s:ℝ) else 1

def diff (w : Word) : ℝ := test s w + p.after.total w - p.before.total w

theorem per_visit : Lipschitz p.diff (2*((visitBound k:ℝ)+finishBound k+s)) := by
  intro w a
  have ht : |test s (w ++ [a]) - test s w| ≤ (s:ℝ) := by
    cases w <;> simp [test, abs_of_nonneg]
  have h₁ := abs_le.mp ht
  have h₂ := abs_le.mp (p.after.per_visit w a)
  have h₃ := abs_le.mp (p.before.per_visit w a)
  unfold diff
  rw [abs_le]
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,Nat.cast_nonneg (α := ℝ) s]

theorem bounded (hk : k ≤ 50) {w : Word} (h : w.length ≤ 50-k) :
    |p.diff w| ≤ wordBound k s := by
  have hm : w.length + 1 ≤ 51-k-s+s := by have := p.kind; omega
  have ht : |test s w| ≤ 1 := by
    have hs : (s:ℝ) ≤ 1 := by exact_mod_cast p.kind
    unfold test
    split
    · rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) s]
    · simp
  have hl : (w.length:ℝ) + 1 - s ≤ ((51-k-s:ℕ) : ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast hm
  have hx := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) (visitBound k))
  obtain ⟨u,v⟩ := p.after.range w
  obtain ⟨a,b⟩ := p.before.range w
  unfold diff wordBound
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp ht).1,(abs_le.mp ht).2]

end Switch
end
end HeapBounds.Truncation
