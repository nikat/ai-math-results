import HeapBounds.HistKey

namespace HeapBounds.Truncation.Concrete.Count.Serial.Hist
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

/-! A small sparse vector with exact aggregation at equal addresses. -/

abbrev Rows := List (S31 × ℕ)
def eval (f : S31 → ℝ) : Rows → ℝ
  | [] => 0
  | (x,n)::t => n*f x + eval f t

def insert (a : S31 × ℕ) (s : Rows) (merge : Rows → Rows) : Rows → Rows
  | [] => a::s
  | b::t =>
    if Nat.beq (key a.1) (key b.1) then (a.1,a.2+b.2)::merge t
    else if key a.1 < key b.1 then a::merge (b::t)
    else b::insert a s merge t

def add : Rows → Rows → Rows
  | [],t => t
  | a::s,t => insert a s (add s) t

theorem insert_ok (f : S31 → ℝ) (a : S31 × ℕ) (s : Rows) (merge : Rows → Rows)
    (h : ∀ t, eval f (merge t) = eval f s + eval f t) (t : Rows) :
    eval f (insert a s merge t) = eval f (a::s) + eval f t := by
  rcases a with ⟨x,n⟩
  induction t with
  | nil => simp [insert,eval]
  | cons b t ih =>
    rcases b with ⟨y,m⟩
    rw [insert]
    split
    · rename_i e
      have ex : x = y := key_inj (Nat.beq_eq.mp e)
      subst y
      simp only [eval,h,Nat.cast_add]
      ring
    · split
      · simp only [eval,h]
        ring
      · rw [eval,ih]
        simp only [eval]
        ring

theorem add_ok (f : S31 → ℝ) (s t : Rows) : eval f (add s t) = eval f s + eval f t := by
  induction s generalizing t with
  | nil => simp [add,eval]
  | cons a s ih => exact insert_ok f a s _ ih t

def same : Rows → Rows → Bool
  | [],[] => true
  | a::s,b::t => Nat.beq (key a.1) (key b.1) && Nat.beq a.2 b.2 && same s t
  | _,_ => false

theorem eq_of_same {s t : Rows} (h : same s t = true) : s = t := by
  induction s generalizing t with
  | nil => cases t <;> first | contradiction | rfl
  | cons a s ih =>
    cases t with
    | nil => contradiction
    | cons b t =>
      simp only [same,Bool.and_eq_true,Nat.beq_eq] at h
      rw [Prod.ext (key_inj h.1.1) h.1.2,ih h.2]

end
end HeapBounds.Truncation.Concrete.Count.Serial.Hist
