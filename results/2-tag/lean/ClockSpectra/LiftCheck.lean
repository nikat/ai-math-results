import ClockSpectra.Lift
import ClockSpectra.PumpList

namespace ClockSpectra.Lift
open Pump Profile

def packed (n : Nat) (b : Bool) : A :=
  ⟨fun i => ⟨(n >>> (5*i.val)) % 32,Nat.mod_lt _ (by decide)⟩,b⟩

def bits (i : Pt) := (List.range 5).map fun j => i.val.testBit j

theorem bits_inj : ∀ x y : Pt, bits x = bits y → x = y := by decide +kernel

def matchesWord (P : Rules) (w : W) (a : A) :=
  a.sign && (List.finRange 32).all fun i => feed P w (bits i) == bits (a.f i)

structure Cert where
  rules : Triple
  chain : List Row
  a : List Nat
  b : List Nat
  c : List Nat

def Cert.check (e : Cert) :=
  let P := table e.rules
  let s := e.chain.map Row.p
  valid e.chain && matchesWord P (P 0) (eval s e.a) &&
    matchesWord P (P 1) (eval s e.b) && matchesWord P (P 2) (eval s e.c)

theorem feed_zero {P : Rules} {w : W} (h : Realizes P w zero) (xs : List Bool) :
    feed P w xs = xs := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih =>
    rw [feed, show parity w = false from h.2 [], Bool.xor_false]
    exact congrArg (List.cons x) (ih (realizes_step h x))

theorem Cert.sound {e : Cert} (h : e.check = true) : HasClass (table e.rules) .I := by
  let s := e.chain.map Row.p
  let P := table e.rules
  simp only [Cert.check,Bool.and_eq_true] at h
  have each (i : Fin 3) : ∃ g, Gen s g ∧ g.sign = true ∧
      ∀ x, feed P (P i) (bits x) = bits (g.f x) := by
    have he : ∃ w, matchesWord P (P i) (eval s w) = true := by
      match i with
      | 0 => exact ⟨e.a,h.1.1.2⟩
      | 1 => exact ⟨e.b,h.1.2⟩
      | 2 => exact ⟨e.c,h.2⟩
    obtain ⟨w,hw⟩ := he
    rw [matchesWord,Bool.and_eq_true] at hw
    exact ⟨_,eval_mem s w,hw.1,fun x => beq_iff_eq.mp
      (List.all_eq_true.mp hw.2 x (List.mem_finRange x))⟩
  have all (w : W) : ∃ g, Gen s g ∧ g.sign = parity w ∧
      ∀ x, feed P (w.flatMap P) (bits x) = bits (g.f x) := by
    induction w with
    | nil => exact ⟨unit,.empty,rfl,fun _ => feed_zero (realizes_nil P) _⟩
    | cons i w ih =>
      obtain ⟨g,hg,hs,hf⟩ := ih
      obtain ⟨u,hu,ht,hj⟩ := each i
      refine ⟨_,hg.join hu,?_,?_⟩
      · simp [mul,hs,ht]
      · intro x
        rw [List.flatMap_cons,feed_join,hj,hf]; rfl
  have even (n) (hw : TokenLength P zero n) : n%2 ≠ 1 := by
    obtain ⟨w,rfl,hr⟩ := hw
    obtain ⟨g,hg,hs,hf⟩ := all w
    have he := clean h.1.1.1 hg (fun x => bits_inj _ _ ((hf x).symm.trans (feed_zero hr _)))
    rw [hs] at he
    simpa [parity] using he
  apply Binary.classI
  intro hp
  obtain ⟨n,hn,hm⟩ := (pulse_iff_consecutive P).mp hp
  have := even _ hn
  have := even _ hm
  omega

end ClockSpectra.Lift
