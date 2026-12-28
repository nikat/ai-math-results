import SerialTag32.Test

/-! Addressing paired logical bits by real selections, with exact
cancellation of all front-bank flips. The programs are data independent. -/
namespace SerialTag32
namespace Paired
open Control

abbrev Codeword := List Mask
def put (fr : Banks) (xs : Bits) (a : Bool) := pack fr (duplicate xs) (registers a)

@[simp] theorem dupLen (xs : Bits) : (duplicate xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (x::x::duplicate xs).length = _
    rw [List.length_cons,List.length_cons,ih,List.length_cons]; omega

@[simp] theorem dupApp (xs ys : Bits) :
    duplicate (xs ++ ys) = duplicate xs ++ duplicate ys := by simp [duplicate]

def Ready (xs : Bits) := Ring.Size (duplicate xs)

theorem same {xs ys : Bits} (h : Ready xs) (e : xs.length = ys.length) : Ready ys := by
  simpa only [Ready,Ring.Size,dupLen,e] using h

def op (keepBit : Bool) (j : Nat) := (gate keepBit j).masks ++ (gate keepBit 12).masks

theorem pair (keepBit x a : Bool) (j : Nat) (hj : j < 16) {fr : Banks} (hf : high fr)
    (xs : Bits) (h : Ready (x::xs)) :
    play (op keepBit j) (put fr (x::xs) a) =
    put fr (xs ++ [keepBit && x]) (evalBit j a x) := by
  have size : Ring.Size (x::x::duplicate xs) := h
  have size' : Ring.Size (x::(duplicate xs ++ [keepBit && x])) := by
    simpa [Ring.Size] using size
  unfold op put
  rw [play_append,show duplicate (x::xs) = x::x::duplicate xs by rfl,
    run_gate keepBit a x j hj hf _ size, List.cons_append,
    run_gate keepBit _ _ _ (by decide) (high_flip hf _) _ size',
    preserve,flip_twice,Bool.xor_self,flip_zero,dupApp,List.append_assoc]
  rfl

def write := wr.masks ++ finish.masks

theorem write_pair (a : Bool) {fr : Banks} (hf : high fr)
    (xs : Bits) (h : Ready (false::xs)) :
    play write (put fr (false::xs) a) = put fr (xs ++ [a]) false := by
  unfold put
  rw [dupApp]
  exact double_write a false hf (duplicate xs) h

def walk : Nat → Codeword
  | 0 => []
  | n+1 => op true 12 ++ walk n

theorem walk_spec (xs ys : Bits) (a : Bool) {fr : Banks} (hf : high fr)
    (h : Ready (xs ++ ys)) :
    play (walk xs.length) (put fr (xs ++ ys) a) = put fr (ys ++ xs) a := by
  induction xs generalizing ys with
  | nil => simp [walk,play]
  | cons x xs ih =>
    rw [List.length_cons,walk,play_append,List.cons_append,pair true x a 12 (by decide) hf (xs ++ ys) h,
      Bool.true_and,preserve,List.append_assoc]
    have hz : Ready (xs ++ (ys ++ [x])) := same h (by simp; omega)
    rw [ih _ hz,List.append_assoc,List.singleton_append]

def clear : Nat → Codeword
  | 0 => []
  | n+1 => op false 12 ++ clear n

theorem clear_spec (xs ys : Bits) (a : Bool) {fr : Banks} (hf : high fr)
    (h : Ready (xs ++ ys)) :
    play (clear xs.length) (put fr (xs ++ ys) a) =
      put fr (ys ++ List.replicate xs.length false) a := by
  induction xs generalizing ys with
  | nil => simp [clear,play]
  | cons x xs ih =>
    rw [List.length_cons,clear,play_append,List.cons_append,pair false x a 12 (by decide) hf (xs ++ ys) h,
      Bool.false_and,preserve,List.append_assoc]
    have hz : Ready (xs ++ (ys ++ [false])) := same h (by simp;omega)
    rw [ih _ hz,List.append_assoc,List.singleton_append,List.replicate_succ]

end Paired
end SerialTag32
