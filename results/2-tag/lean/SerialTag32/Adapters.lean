import SerialTag32.Wiring

/-! Whole segments of arbitrary width. A pair of adapters makes any
fixed-width bit-vector map usable at an unpaired control interface. -/
namespace SerialTag32
namespace Raw
open Control Ring
open Paired (blanks blank_length blank_next Codeword)

def wire (xs z e : Bits) := xs ++ duplicate z ++ blanks (2*xs.length) ++ e
def paired (xs z e : Bits) := duplicate xs ++ z ++ blanks (xs.length+1) ++ e

def liftBits : Nat → Nat → Nat → Codeword
  | 0, _, _ => []
  | n+1, i, j => toPair (n+2*i) (2*n+j) ++ liftBits n (i+1) (j+1)

def lowerBits : Nat → Nat → Nat → Codeword
  | 0, _, _ => []
  | n+1, i, j => toSingle (2*n+i) (n+j) ++ lowerBits n (i+1) (j+2)

theorem zeros_add (i j : Nat) : blanks (i+j) = blanks i ++ blanks j := by
  induction i with
  | zero => simp [blanks]
  | succ i ih => rw [Nat.succ_add,blank_next,ih,blank_next,List.cons_append]

theorem zeros_tail (n : Nat) : blanks (n+1) = blanks n ++ [false] :=
  List.replicate_succ'

theorem parity {xs : Bits} (h : Size xs) (lo : 1 < xs.length) : sign xs.length = false := by
  obtain ⟨k,e⟩ := h
  cases k with
  | zero => simp [e] at lo
  | succ k => rw [e,Nat.pow_succ,Nat.mul_comm,sign_even]

theorem up (xs z e : Bits) {fr : Banks} (hf : high fr) (h : Size (wire xs z e)) :
    play (liftBits xs.length z.length e.length) (put fr (wire xs z e) false) =
      put (Control.flip (foldX false (xs.map (!·))) fr)
        (duplicate (z ++ xs) ++ e ++ blanks xs.length) false := by
  induction xs generalizing z e fr with
  | nil => simp [liftBits,wire,blanks,play,foldX]
  | cons x xs ih =>
    let u := xs ++ duplicate z
    let v := blanks (2*xs.length) ++ e
    have a : wire (x::xs) z e = x :: (u ++ false::false::v) := by
      simp only [wire,u,v,List.length_cons,Nat.mul_succ,blank_next,List.append_assoc,
        List.cons_append]
    have l : (wire (x::xs) z e).length = u.length+v.length+3 := by rw [a];simp;omega
    have ev := parity h (by rw [l];omega)
    rw [l] at ev
    have go := toPair_spec x u v hf (a ▸ h) ev
    have b : u ++ x :: x :: (v ++ [false]) =
        wire xs (z ++ [x]) (e ++ [false]) := by
      simp only [wire,u,v,Paired.dupApp,List.append_assoc]
      rfl
    rw [b,show u.length = xs.length+2*z.length by simp [u],
      show v.length = 2*xs.length+e.length by simp [v]] at go
    have sz : Size (wire xs (z ++ [x]) (e ++ [false])) := by
      apply size_of h
      simp [wire];omega
    have tailStep := ih (z ++ [x]) (e ++ [false]) (high_flip hf (!x)) sz
    rw [List.length_append,List.length_append,List.length_cons,List.length_cons,
      List.length_nil] at tailStep
    rw [List.length_cons,liftBits,play_append,a,go,tailStep,flip_twice,List.map_cons,foldX,
      Bool.false_xor,fold_in (xs.map (!·)) (!x),blank_next]
    simp only [List.append_assoc,List.singleton_append]

theorem down (xs z e : Bits) {fr : Banks} (hf : high fr) (h : Size (paired xs z e)) :
    play (lowerBits xs.length z.length e.length) (put fr (paired xs z e) false) =
      put (Control.flip (foldX false xs) fr)
        ((z ++ xs) ++ [false] ++ e ++ blanks (2*xs.length)) false := by
  induction xs generalizing z e fr with
  | nil => simp [lowerBits,paired,blanks,play,foldX,duplicate]
  | cons x xs ih =>
    let u := duplicate xs ++ z
    let v := blanks xs.length ++ e
    have a : paired (x::xs) z e = x :: x :: (u ++ false::false::v) := by
      simp only [paired,u,v,List.length_cons,blank_next,List.append_assoc,List.cons_append,
        show duplicate (x::xs) = x::x::duplicate xs by rfl]
    have l : (paired (x::xs) z e).length = u.length+v.length+4 := by rw [a];simp;omega
    have ev := parity h (by rw [l];omega)
    rw [l] at ev
    have go := toSingle_spec x u v hf (a ▸ h) ev
    have b : u ++ x :: false :: (v ++ [false,false]) =
        paired xs (z ++ [x]) (e ++ [false,false]) := by
      simp only [paired,u,v,blank_next,List.append_assoc,List.cons_append,List.nil_append]
    rw [b,show u.length = 2*xs.length+z.length by simp [u],
      show v.length = xs.length+e.length by simp [v]] at go
    have sz : Size (paired xs (z ++ [x]) (e ++ [false,false])) := by
      apply size_of h
      simp [paired];omega
    have tailStep := ih (z ++ [x]) (e ++ [false,false]) (high_flip hf x) sz
    rw [List.length_append,List.length_append,List.length_cons,List.length_cons,
      List.length_cons,List.length_nil] at tailStep
    rw [List.length_cons,lowerBits,play_append,a,go,tailStep,flip_twice,foldX,
      Bool.false_xor,fold_in xs x,Nat.mul_succ,blank_next,blank_next]
    simp only [List.append_assoc,List.cons_append,List.nil_append]

end Raw
end SerialTag32
