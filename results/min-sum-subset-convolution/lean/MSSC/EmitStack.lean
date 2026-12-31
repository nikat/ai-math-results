import MSSC.OrderFetch
import MSSC.EmitMath

/-! Positive payloads occupy a consecutive interval. The top is
last in memory, so a second cursor can read the entire run backwards
while keeping the stack available for the next matching record. -/
namespace MSSC.RAM.Flow.OrderK

variable {m t : Mem} {b H W : Nat} {xs : List Int} {x val : Int}

def Stack (m : Mem) (b : Nat) : List Int → Prop
  | [] => True
  | x::xs => m (b+xs.length) = x ∧ Stack m b xs

theorem stack_congr (src : Stack m b xs)
    (same : ∀ j, b ≤ j → j < b+xs.length → t j = m j) : Stack t b xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨top,rest⟩ := src
    rw [List.length_cons] at same
    exact ⟨(same _ (by omega) (by omega)).trans top,
      ih rest (fun j lo hi => same j lo (by omega))⟩

def push : Cmd :=
  .seq (.op (.store 25 14))
  (.seq (.op (.add 25 25 3)) (.op (.add 26 26 3)))

theorem push_eval (one : m 3 = 1) (payload : m 14 = val)
    (ptr : m 25 = ↑(b+xs.length : Nat)) (len : m 26 = xs.length)
    (src : Stack m b xs) (lo : 80 ≤ b) (last : Addr H W (b+xs.length+1)) (fit : Data W val) :
    ∃ t, Eval H W push m t 3 ∧ Stack t b (val::xs) ∧
      t 25 = ↑(b+xs.length+1 : Nat) ∧ t 26 = ↑(xs.length+1 : Nat) ∧
      (∀ j, j ≠ 25 → j ≠ 26 → j ≠ b+xs.length → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 26) : Addr H W j := last.down (by omega)
  have r₃ := reg 3 (by decide)
  have r₂₅ := reg 25 (by decide)
  have r₂₆ := reg 26 (by decide)
  let u := write m (b+xs.length) val
  let v := write u 25 (b+xs.length+1 : Nat)
  let w := write v 26 (xs.length+1 : Nat)
  have e₁ := Eval.store r₂₅ (reg 14 (by decide)) (last.down (by omega)) fit ptr payload
  have e₂ := Eval.binary .add (m:=u) r₂₅ r₂₅ r₃ last.data
    (by simp [Bin.apply,u,write,show 25 ≠ b+xs.length by omega,
      show 3 ≠ b+xs.length by omega,ptr,one])
  have e₃ := Eval.binary .add (m:=v) r₂₆ r₂₆ r₃ (last.down (j:=xs.length+1) (by omega)).data
    (by simp [Bin.apply,v,u,write,show 26 ≠ b+xs.length by omega,
      show 3 ≠ b+xs.length by omega,len,one])
  have same (j : Nat) (h₁ : j ≠ 25) (h₂ : j ≠ 26) (h₃ : j ≠ b+xs.length) : w j = m j := by
    simp [w,v,u,write,h₁,h₂,h₃]
  refine ⟨w,e₁.seq (e₂.seq e₃),⟨?_,?_⟩,?_,write_same ..,same⟩
  · simp [w,v,u,write,show b+xs.length ≠ 26 by omega,show b+xs.length ≠ 25 by omega]
  · exact stack_congr src (fun j hj hj' => same j (by omega) (by omega) (by omega))
  · simp [w,v,write]

def pop : Cmd :=
  .seq (.op (.sub 16 16 3))
  (.seq (.op (.sub 17 17 3)) (.op (.load 15 16)))

theorem pop_eval (ptr : m 16 = ↑(b+(xs.length+1) : Nat)) (len : m 17 = ↑(xs.length+1 : Nat))
    (src : Stack m b (x::xs)) (one : m 3 = 1) (lo : 80 ≤ b)
    (last : Addr H W (b+xs.length+1)) (fit : Data W x) :
    ∃ t, Eval H W pop m t 3 ∧ t 16 = ↑(b+xs.length : Nat) ∧ t 17 = xs.length ∧
      t 15 = x ∧ (∀ j, j ≠ 15 → j ≠ 16 → j ≠ 17 → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 17) : Addr H W j := last.down (by omega)
  have r₃ := reg 3 (by decide)
  have r₁₆ := reg 16 (by decide)
  have r₁₇ := reg 17 (by decide)
  have dst := last.down (j:=b+xs.length) (by omega)
  let u := write m 16 (b+xs.length : Nat)
  let v := write u 17 xs.length
  obtain ⟨top,_⟩ := src
  have e₁ := Eval.binary .sub (m:=m) r₁₆ r₁₆ r₃ dst.data
    (by simp [Bin.apply,ptr,one] <;> omega)
  have e₂ := Eval.binary .sub (m:=u) r₁₇ r₁₇ r₃ (last.down (j:=xs.length) (by omega)).data
    (by simp [Bin.apply,u,write,len,one])
  have e₃ := Eval.load (m:=v) (reg 15 (by decide)) r₁₆ dst fit
    (by simp [v,u,write]) (by simp [v,u,write,show b+xs.length ≠ 17 by omega,
      show b+xs.length ≠ 16 by omega,top])
  refine ⟨_,e₁.seq (e₂.seq e₃),?_,?_,write_same ..,?_⟩
  · simp [v,u,write]
  · simp [v,write]
  · intro j h₁ h₂ h₃
    simp [v,u,write,h₁,h₂,h₃]

end MSSC.RAM.Flow.OrderK
