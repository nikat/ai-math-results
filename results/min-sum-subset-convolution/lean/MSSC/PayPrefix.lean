import MSSC.PayPrefixStep

/-! Form the payment prefix of the join input by scanning the open
labels once. Both input tapes are read-only. -/
namespace MSSC.RAM.Flow.CellSumK
open Covering Covering.Join

variable {n H W a b p : Nat} {m : Mem} (pay : Index n → Nat) (ls : List (Label n))

private def payLoop := Cmd.loop 25 2 (.seq readPayment writePayment)

private theorem payLoop_eval (zero : m 2 = 0) (one : m 3 = 1) (src : m 21 = a)
    (rem : m 25 = ls.length) (base : m 27 = p) (radix : m 28 = ↑(2^n : Nat)) (dst : m 29 = b)
    (input : OrderK.PairsTape m a (ls.map (fun l => ((l.1.val : Int),(l.2.val : Int)))))
    (table : ∀ J : Index n, m (p+J.val) = pay J) (fit : ∀ J, Data W (pay J : Int))
    (lo : 80 ≤ b) (sep : b+3*ls.length ≤ a) (disj : b+3*ls.length ≤ p)
    (far : Addr H W (a+2*ls.length)) (last : Addr H W (p+2^n)) (bits : 2*n+2 ≤ W) :
    ∃ t, Eval H W payLoop m t (17*ls.length+1) ∧ t 29 = ↑(b+3*ls.length : Nat) ∧
      OrderK.Raw t b (ls.map fun l => (cellIndex l,0,(pay l.2 : Int))) ∧
      (∀ j, j ≠ 11 → j ≠ 12 → j ≠ 21 → j ≠ 25 → j ≠ 29 →
        j < b ∨ b+3*ls.length ≤ j → t j = m j) := by
  have reg := far.down (j:=25) (by omega)
  induction ls generalizing m a b with
  | nil => exact ⟨m,.done reg (by simp [rem]),dst,trivial,fun _ _ _ _ _ _ _ => rfl⟩
  | cons l ls ih =>
    rw [List.length_cons] at rem sep disj far ⊢
    rw [List.map_cons] at input
    obtain ⟨fst,snd,rest⟩ := input
    obtain ⟨u,read,next,key,val,keep⟩ := readPayment_eval l one src base radix fst snd
      (table l.2) (by omega) (far.down (by omega)) (by omega) last bits (fit l.2)
    have safe (j : Nat) (hj : j = 2 ∨ j = 3 ∨ j = 25 ∨ j = 29) :=
      keep j (by omega) (by omega) (by omega)
    obtain ⟨v,emit,lower,advance,out₁,out₂,out₃,save⟩ := writePayment_eval
      ((safe _ (by decide)).trans zero) ((safe _ (by decide)).trans one)
      ((safe _ (by decide)).trans rem) key val ((safe _ (by decide)).trans dst)
      lo (far.down (by omega)) (far.down (by omega))
      (ShiftK.fit bits (Nat.le_of_lt (cellIndex_lt l))) (fit l.2)
    have pass (j : Nat) (x : j ≠ 11) (y : j ≠ 12) (z : j ≠ 21) (r : j ≠ 25)
        (s : j ≠ 29) (away : j < b ∨ b+3 ≤ j) :=
      (save j r s away).trans (keep j x y z)
    have low (j : Nat) (hj : j = 2 ∨ j = 3 ∨ j = 27 ∨ j = 28) :=
      pass j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have flag := (low _ (by decide)).trans zero
    have high (j : Nat) (hj : b+3 ≤ j) :=
      pass j (by omega) (by omega) (by omega) (by omega) (by omega) (.inr hj)
    have tape := rest.congr (t:=v) (fun j hj _ => high j (by omega))
    obtain ⟨t,run,stop,out,fr⟩ := ih flag ((low _ (by decide)).trans one)
      ((save _ (by decide) (by decide) (by omega)).trans next) lower
      ((low _ (by decide)).trans base) ((low _ (by decide)).trans radix) advance tape
      (fun J => (high _ (by omega)).trans (table J)) (by omega) (by omega) (by omega)
      (far.down (by omega))
    have head (j : Nat) (hj : b ≤ j) (top : j < b+3) :=
      fr j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show 17*(ls.length+1)+1 = 1+(8+7)+1+(17*ls.length+1) by omega]
    refine ⟨_,.again reg (by rw [rem]; omega) (read.seq emit) (reg.down (by decide))
      (Int.le_of_eq flag) run,?_,?_,?_⟩
    · rw [stop,show b+3+3*ls.length = b+3*(ls.length+1) by omega]
    · rw [List.map_cons]
      exact ⟨(head _ (by omega) (by omega)).trans out₁,(head _ (by omega) (by omega)).trans out₂,
        (head _ (by omega) (by omega)).trans out₃,out⟩
    · intro j x y z r s away
      exact (fr _ x y z r s (by omega)).trans (pass _ x y z r s (by omega))

def payPrefix := Cmd.seq (.op (.add 25 30 2)) payLoop

theorem payPrefix_eval (_dim : m 0 = n) (zero : m 2 = 0) (one : m 3 = 1) (src : m 21 = a)
    (base : m 27 = p) (radix : m 28 = ↑(2^n : Nat)) (dst : m 29 = b) (len : m 30 = ls.length)
    (input : OrderK.PairsTape m a (ls.map (fun l => ((l.1.val : Int),(l.2.val : Int)))))
    (table : ∀ J : Index n, m (p+J.val) = pay J) (fit : ∀ J, Data W (pay J : Int))
    (lo : 80 ≤ b) (sep : b+3*ls.length ≤ a) (disj : b+3*ls.length ≤ p)
    (far : Addr H W (a+2*ls.length)) (last : Addr H W (p+2^n)) (bits : 2*n+2 ≤ W) :
    ∃ t, Eval H W payPrefix m t (17*ls.length+2) ∧ t 29 = ↑(b+3*ls.length : Nat) ∧
      OrderK.Raw t b (ls.map fun l => (cellIndex l,0,(pay l.2 : Int))) ∧
      (∀ j, j ≠ 11 → j ≠ 12 → j ≠ 21 → j ≠ 25 → j ≠ 29 →
        j < b ∨ b+3*ls.length ≤ j → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 30) : Addr H W j := far.down (by omega)
  let u := write m 25 ls.length
  have init := Eval.binary .add (m:=m) (reg 25 (by decide)) (reg 30 (by decide))
    (reg 2 (by decide)) (far.down (j:=ls.length) (by omega)).data
    (by simp [Bin.apply,len,zero])
  have save (j : Nat) (hj : j ≠ 25) : u j = m j := write_other hj _ _
  have tape := input.congr (t:=u) (fun j hj _ => save j (by omega))
  obtain ⟨t,run,stop,out,fr⟩ := payLoop_eval pay ls ((save _ (by decide)).trans zero)
    ((save _ (by decide)).trans one) ((save _ (by decide)).trans src) (write_same ..)
    ((save _ (by decide)).trans base) ((save _ (by decide)).trans radix)
    ((save _ (by decide)).trans dst) tape (fun J => (save _ (by omega)).trans (table J))
    fit lo sep disj far last bits
  rw [show 17*ls.length+2 = 1+(17*ls.length+1) by omega]
  exact ⟨_,init.seq run,stop,out,fun j x y z r s h => (fr j x y z r s h).trans (save j r)⟩

end MSSC.RAM.Flow.CellSumK
