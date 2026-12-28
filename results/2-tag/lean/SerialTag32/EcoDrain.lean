import SerialTag32.EcoGrow

/-! Between filters the banks have unequal lengths. Ordinary equal-bank
FIFO rotation is inapplicable. Track the front bits at each byte, including
the all-one input bytes that set k. -/
namespace SerialTag32.Eco
open Shrink Ring Source ByteMachine
variable {m : Nat}

def between (i : Fin (m+1)) (ph : Phase) (t k : Bool) (u v : Bits) : Config :=
  ⟨reg i ph,t ^^ k,k,u,v⟩

def after (d : Bits) : Phase := if unpack d = some (sep,false) then .last else .drain

inductive Sweep : Bits → Bits → Phase → Prop where
  | single {a b : Bits} (la : a.length = 8) (hb : Wide.Byte b) :
      Sweep a b (after (xorBits a b))
  | more {a b u v : Bits} {s} (la : a.length = 8) (hb : Wide.Byte b)
      (e : after (xorBits a b) = .drain) (tail : Sweep u v s) :
      Sweep (a ++ u) (b ++ v) s

theorem drainStep (p : Program (m+1)) (i : Fin (m+1)) (t k : Bool)
    {a b : Bits} (la : a.length = 8) (hb : Wide.Byte b) (l r : Bits)
    (hu : Size (a ++ l)) (hv : Size (b ++ r)) :
    ∃ q, Edge (machine p) (between i .drain t k (a ++ l) (b ++ r)) false
      (between i (after (xorBits a b)) t q (l ++ b) (r ++ blank 8)) := by
  have calls := traversal a b (blank 8) l r (la.trans hb.1.symm) la hu hv
  rw [(xor_zero _ _ hb.1).1] at calls
  let q := sync k (blank 8) (xorBits a b)
  have mode : (machine p).react (reg i .drain) (xorBits a b) =
      ⟨.idle,false,reg i (after (xorBits a b))⟩ := by
    rw [reacts];simp only [tick,after];split <;> rfl
  have send0 : (machine p).send (reg i .drain) = blank 8 := by rw [sends];rfl
  unfold between
  unfold Edge
  dsimp only
  rw [send0]
  refine ⟨q,rfl,len _ _,_,_,_,calls,?_⟩
  simp only [mode]
  have u : ∃ v, l ++ b = v ++ [false] := by
    apply List.getLast?_eq_some_iff.mp
    rw [List.getLast?_eq_getElem?,List.length_append,hb.1,List.getElem?_append_right (by omega),
      show l.length+8-1-l.length=7 by omega];exact hb.2
  have e : (t ^^ k ^^ (k ^^ q)) = (t ^^ q) := by cases t <;> cases k <;> cases q <;> rfl
  refine ⟨?_,trivial,trivial,by rw [e];cases (t ^^ q) <;> rfl,by change nextK _ q = q;cases q <;> rfl⟩
  rw [u.choose_spec]
  exact ByteMachine.idle _ _ _ _

theorem Sweep.run (p : Program (m+1)) (i : Fin (m+1)) (t k : Bool)
    {u v : Bits} {s} (h : Sweep u v s) (l r : Bits)
    (hu : Size (u ++ l)) (hv : Size (v ++ r)) :
    ∃ q, Path p (between i .drain t k (u ++ l) (v ++ r))
      (between i s t q (l ++ v) (r ++ blank v.length)) := by
  induction h generalizing l r k with
  | single la hb =>
    rw [hb.1];obtain ⟨q,s⟩ := drainStep p i t k la hb l r hu hv
    exact ⟨q,.one s⟩
  | @more a b u v s la hb e _ ih =>
    simp only [List.append_assoc] at hu hv ⊢
    obtain ⟨q,step⟩ := drainStep p i t k la hb _ _ hu hv
    rw [e,List.append_assoc,List.append_assoc] at step
    have hx : Size (u ++ (l ++ b)) := by
      unfold Size at hu ⊢;simp only [List.length_append] at hu ⊢
      rwa [show u.length+(l.length+b.length) = a.length+(u.length+l.length) by have := hb.1;omega]
    have hy : Size (v ++ (r ++ blank 8)) := by
      unfold Size at hv ⊢;simp only [List.length_append,blank_length] at hv ⊢
      rwa [show v.length+(r.length+8) = b.length+(v.length+r.length) by have := hb.1;omega]
    obtain ⟨z,f⟩ := ih q _ _ hx hy
    rw [List.append_assoc l,List.append_assoc r (blank 8),blank_add] at f
    rw [List.length_append,hb.1]
    exact ⟨z,(Path.one step).trans f⟩

theorem firstHalf (n : Nat) :
    Sweep (full (8*n) ++ (full 7 ++ [false])) (blank (8*n) ++ stop) .drain := by
  induction n with
  | zero => exact Sweep.single (a:=full 7 ++ [false]) rfl stop_ok
  | succ n ih =>
    rw [show 8*(n+1)=8+8*n by omega,← blank_add,List.append_assoc (blank 8),
        show full (8+8*n) = full 8 ++ full (8*n) by exact List.replicate_append_replicate.symm,List.append_assoc]
    exact Sweep.more (a:=full 8) (b:=blank 8) rfl ⟨rfl,rfl⟩ rfl ih

end SerialTag32.Eco
