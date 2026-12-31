import MSSC.FlowStep

/-! Load the four map parameters for stage j. Headers are stored
in decreasing address order, below the shared working area. -/
namespace MSSC.RAM.Flow.ScoreK

variable {H W d j a T b C : Nat} {m : Mem}

def offset (j : Nat) := 7+4*j

def params (m : Mem) (d j a T b C : Nat) : Prop :=
  m (d-offset j) = a ∧ m (d-offset j-1) = T ∧
  m (d-offset j-2) = b ∧ m (d-offset j-3) = C

def readMap (j : Nat) : Cmd :=
  .seq (.op (.literal 11 (offset j)))
  (.seq (.op (.sub 11 49 11))
  (.seq (.op (.load 24 11))
  (.seq (.op (.sub 11 11 3))
  (.seq (.op (.load 25 11))
  (.seq (.op (.sub 11 11 3))
  (.seq (.op (.load 28 11))
  (.seq (.op (.sub 11 11 3))
        (.op (.load 55 11)))))))))

theorem readMap_eval (base : m 49 = d) (one : m 3 = 1) (src : params m d j a T b C)
    (lo : 80+offset j+3 ≤ d) (last : Addr H W d)
    (ha : Data W (a : Int)) (ht : Data W (T : Int))
    (hb : Data W (b : Int)) (hc : Data W (C : Int)) :
    ∃ t, Eval H W (readMap j) m t 9 ∧ t 24 = a ∧ t 25 = T ∧ t 28 = b ∧ t 55 = C ∧
      (∀ i, i ≠ 11 → i ≠ 24 → i ≠ 25 → i ≠ 28 → i ≠ 55 → t i = m i) := by
  let p := d-offset j
  obtain ⟨x,y,z,c⟩ := src
  have reg (i : Nat) (hi : i ≤ 55) : Addr H W i := last.down (by omega)
  have r₃ := reg 3 (by decide)
  have r₁₁ := reg 11 (by decide)
  have d₀ := last.down (j:=p) (by omega)
  have d₁ := last.down (j:=p-1) (by omega)
  have d₂ := last.down (j:=p-2) (by omega)
  have d₃ := last.down (j:=p-3) (by omega)
  let t₁ := write m 11 (offset j)
  let t₂ := write t₁ 11 p
  let t₃ := write t₂ 24 a
  let t₄ := write t₃ 11 (p-1 : Nat)
  let t₅ := write t₄ 25 T
  let t₆ := write t₅ 11 (p-2 : Nat)
  let t₇ := write t₆ 28 b
  let t₈ := write t₇ 11 (p-3 : Nat)
  have e₁ : Eval H W (.op (.literal 11 (offset j))) m t₁ 1 :=
    .op (.literal r₁₁ (last.down (j:=offset j) (by omega)).data)
  have e₂ := Eval.binary .sub (m:=t₁) r₁₁ (reg 49 (by decide)) r₁₁ d₀.data
    (by simp [Bin.apply,t₁,write,base]; omega)
  have e₃ := Eval.load (m:=t₂) (reg 24 (by decide)) r₁₁ d₀ ha (write_same ..)
    (by simp [t₂,t₁,write,show p ≠ 11 by omega]; exact x)
  have e₄ := Eval.binary .sub (m:=t₃) r₁₁ r₁₁ r₃ d₁.data
    (by simp [Bin.apply,t₃,t₂,t₁,write,one]; omega)
  have e₅ := Eval.load (m:=t₄) (reg 25 (by decide)) r₁₁ d₁ ht (write_same ..)
    (by simp [t₄,t₃,t₂,t₁,write,show p-1 ≠ 11 by omega,show p-1 ≠ 24 by omega]; exact y)
  have e₆ := Eval.binary .sub (m:=t₅) r₁₁ r₁₁ r₃ d₂.data
    (by simp [Bin.apply,t₅,t₄,t₃,t₂,t₁,write,one]; omega)
  have e₇ := Eval.load (m:=t₆) (reg 28 (by decide)) r₁₁ d₂ hb (write_same ..)
    (by simp [t₆,t₅,t₄,t₃,t₂,t₁,write,show p-2 ≠ 11 by omega,show p-2 ≠ 24 by omega,
        show p-2 ≠ 25 by omega]; exact z)
  have e₈ := Eval.binary .sub (m:=t₇) r₁₁ r₁₁ r₃ d₃.data
    (by simp [Bin.apply,t₇,t₆,t₅,t₄,t₃,t₂,t₁,write,one]; omega)
  have e₉ := Eval.load (m:=t₈) (reg 55 (by decide)) r₁₁ d₃ hc (write_same ..)
    (by simp [t₈,t₇,t₆,t₅,t₄,t₃,t₂,t₁,write,show p-3 ≠ 11 by omega,show p-3 ≠ 24 by omega,
        show p-3 ≠ 25 by omega,show p-3 ≠ 28 by omega]; exact c)
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (e₇.seq (e₈.seq e₉))))))),
    ?_,?_,?_,write_same ..,?_⟩
  · simp [t₈,t₇,t₆,t₅,t₄,t₃,write]
  · simp [t₈,t₇,t₆,t₅,write]
  · simp [t₈,t₇,write]
  · intro i a₁ a₂ a₃ a₄ a₅
    simp [t₈,t₇,t₆,t₅,t₄,t₃,t₂,t₁,write,a₁,a₂,a₃,a₄,a₅]

end MSSC.RAM.Flow.ScoreK
