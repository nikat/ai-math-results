import SerialTag32.Test

/-! End-to-end example. Two arbitrary binary payloads and two flag bits.
The cyclic program tests their conjunction. A false test repeats forever.
There is no upper bound on either payload. -/
namespace SerialTag32
namespace Example
open Control Test Loop

def payload (u v : Bits) : Banks := [(32768,u),(2048,v)]

def init (u v : Bits) (a b : Bool) := pack (payload u v) [b] (registers a)
def p := routine (keep 8).masks

theorem enough : p.body.length + 2 ≤ 2^3 := by decide

theorem valid (u v : Bits) (a b : Bool) : Packet.Valid (init u v a b) := by
  constructor
  · simp [init,pack,payload,registers,Fits]
  · intro d w h
    simp [init,pack,payload,registers] at h
    simp [Packet.addresses]
    omega

theorem high_payload (u v : Bits) : high (payload u v) := by
  intro i w h; simp [payload] at h; omega

theorem compute (u v : Bits) (a b : Bool) :
    play p.body (init u v a b) =
      pack (Control.flip true (payload u v)) [b] (registers (a && b)) := by
  have h := run_gate true a b 8 (by decide) (high_payload u v) [] ⟨0,rfl⟩
  rw [Bool.true_and, Bool.xor_self, show evalBit 8 a b = (a && b) by
    cases a <;> cases b <;> rfl] at h
  exact h

theorem flag (u v : Bits) (a b : Bool) : check p (init u v a b) = (a && b) := by
  rw [check,compute]
  exact read_acc (high_flip (high_payload u v) true) [b] _

theorem failed_test (u v : Bits) (a b : Bool) (e : (a && b) = false) :
    next p (init u v a b) = init (toggled true u) (toggled true v) false b := by
  rw [next,output,compute,e]
  exact reset_zero (high_flip (high_payload u v) true) [b]

theorem repeats (u v : Bits) (a b : Bool) (e : (a && b) = false) (n : Nat) :
    ∃ l r x, seeds p (init u v a b) n = init l r x b ∧ (x && b) = false := by
  induction n with
  | zero => exact ⟨u,v,a,rfl,e⟩
  | succ n ih =>
    obtain ⟨l,r,x,h,hx⟩ := ih
    rw [seeds,h,failed_test _ _ _ _ hx]
    exact ⟨_,_,_,rfl,rfl⟩

def encode (u v : Bits) (a b : Bool) := initial p 3 (init u v a b)
def decode (w : Word) : Option (Bits × Bits) :=
  (observe w).map fun data => (unpack 32768 data, unpack 2048 data)

theorem and_false (u v : Bits) (a b : Bool) (e : (a && b) = false) :
    Diverges (encode u v a b) := by
  apply forever p 3 enough (valid u v a b)
  intro i
  obtain ⟨l,r,x,h,hx⟩ := repeats u v a b e i
  rw [h,flag,hx]

theorem and_true (u v : Bits) (a b : Bool) (e : (a && b) = true) :
    let start := encode u v a b
    ∃ t stopAt, t < stopAt ∧
      (∀ i, decode (run i start) = if i = t then some (u,v) else none) ∧
      (∀ i < stopAt, step (run i start) ≠ none) ∧ run stopAt start = [Letter.E] := by
  have he : check p (init u v a b) = true := (flag _ _ _ _).trans e
  obtain ⟨data,t,last,finish,out⟩ :=
    halt p 3 enough (valid u v a b) 0 (by intro i hi; omega) he
  have hz : ∃ tail, output p (init u v a b) = payload u v ++ tail := by
    rw [output,compute,e]
    exact high_report (high_payload u v) _ _ rfl
  obtain ⟨tail,eq⟩ := hz
  rw [seeds,eq] at out
  have l := out 32768 u (by simp [payload])
  have r := out 2048 v (by simp [payload])
  refine ⟨t,last,finish.later,?_,finish.live,finish.stop⟩
  intro i
  change decode (run i (initial p 3 (init u v a b))) = _
  by_cases ht : i = t
  · subst i
    simp [decode,finish.answer,l,r]
  · have h : marker (run i (initial p 3 (init u v a b))) = false := by
      have h1 := (finish.unique i).mp
      cases z : marker (run i (initial p 3 (init u v a b))) with
      | false => rfl
      | true => exact False.elim (ht (h1 z))
    simp [decode,no_marker h, ht]

end Example
end SerialTag32
