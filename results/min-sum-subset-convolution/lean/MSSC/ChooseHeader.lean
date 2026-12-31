import MSSC.ChooseInput

/-! The caller supplies lengths, quotas and coordinate weights.
The third header cell is scratch and need not be initialized. -/
namespace MSSC.RAM.Flow.QuotaK
open Covering.Quota

variable {H W n a b r h q C v w N A B : Nat} {m t : Mem}
  {ps : List Piece} {p : Piece}

def Spec (m : Mem) (a : Nat) : List Piece → Prop
  | [] => True
  | p::ps => m a = p.weights.length ∧ m (a+1) = p.need ∧
      Tape m (a+3) p.weights ∧ Spec m (a+3+p.weights.length) ps

theorem Spec.change (src : Spec m a ps)
    (same : ∀ i, a ≤ i → i < a+cells ps → t i = m i) : Spec t a ps := by
  induction ps generalizing a with
  | nil => trivial
  | cons p ps ih =>
    obtain ⟨r,h,ws,tail⟩ := src
    unfold cells at same
    rw [List.length_cons,width_cons] at same
    exact ⟨(same _ (by omega) (by omega)).trans r,(same _ (by omega) (by omega)).trans h,
      tape_congr ws (fun i l u => same i (by omega) (by omega)),
      ih tail (fun i l u => same i (by omega) (by unfold cells at u; omega))⟩

def header : Cmd :=
  .seq (.op (.load 11 19))
  (.seq (.op (.add 19 19 3))
  (.seq (.op (.load 12 19))
        (.op (.add 19 19 3))))

theorem header_eval (ptr : m 19 = a) (one : m 3 = 1)
    (width : m a = r) (need : m (a+1) = h)
    (lo : 80 ≤ a) (last : Addr H W (a+2))
    (dr : Data W (r : Int)) (dh : Data W (h : Int)) :
    ∃ t, Eval H W header m t 4 ∧ t 11 = r ∧ t 12 = h ∧ t 19 = ↑(a+2 : Nat) ∧
      (∀ j, j ≠ 11 → j ≠ 12 → j ≠ 19 → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 19) : Addr H W j := last.down (by omega)
  have r₁₉ := reg 19 (by decide)
  have r₃ := reg 3 (by decide)
  have ah := last.down (j:=a+1) (by omega)
  have ac := last.down (j:=a+2) (by omega)
  let s₁ := write m 11 r
  let s₂ := write s₁ 19 (a+1 : Nat)
  let s₃ := write s₂ 12 h
  have e₁ := Eval.load (reg 11 (by decide)) r₁₉ (last.down (by omega)) dr ptr width
  have e₂ := Eval.binary .add (m:=s₁) r₁₉ r₁₉ r₃ ah.data
    (by simp [Bin.apply,s₁,write,ptr,one])
  have e₃ := Eval.load (m:=s₂) (reg 12 (by decide)) r₁₉ ah dh (write_same ..)
    (by simp [s₂,s₁,write,show a+1 ≠ 19 by omega,show a+1 ≠ 11 by omega,need])
  have e₄ := Eval.binary .add (m:=s₃) r₁₉ r₁₉ r₃ ac.data
    (by simp [Bin.apply,s₃,s₂,s₁,write,one] <;> omega)
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq e₄)),?_,?_,write_same ..,?_⟩
  · simp [s₃,s₂,s₁,write]
  · simp [s₃,write]
  · intro j h₁ h₂ h₃
    simp [s₃,s₂,s₁,write,h₁,h₂,h₃]

end MSSC.RAM.Flow.QuotaK
