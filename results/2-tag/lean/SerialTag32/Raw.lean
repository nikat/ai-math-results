import SerialTag32.VectorMap

/-! Unpaired control positions. A complete single write uses two blanks
at the head and returns the second one to zero on a subsequent lap. -/
namespace SerialTag32
namespace Raw
open Control Ring Paired

def sign : Nat → Bool
  | 0 => false
  | n+1 => !(sign n)

theorem sign_add (m n : Nat) : sign (m+n) = (sign m ^^ sign n) := by
  induction n with
  | zero => simp [sign]
  | succ n ih => rw [Nat.add_succ,sign,ih,sign,Bool.xor_not]

theorem sign_even (n : Nat) : sign (2*n) = false := by
  rw [Nat.two_mul,sign_add,Bool.xor_self]

def put (fr : Banks) (xs : Bits) (a : Bool) := pack fr xs (registers a)
def skip : Nat → Codeword
  | 0 => []
  | n+1 => (keep 12).masks ++ skip n

theorem size_of {xs ys : Bits} (h : Size xs) (l : ys.length = xs.length) : Size ys := by
  simpa only [Size,l] using h

theorem one (x a : Bool) (xs : Bits) {fr : Banks} (hf : high fr) (h : Size (x::xs)) :
    play (keep 12).masks (put fr (x::xs) a) =
      put (Control.flip true fr) (xs ++ [x]) a := by
  have g := run_gate true a x 12 (by decide) hf xs h
  rw [Bool.true_and,Bool.xor_self,Bool.not_false,preserve] at g
  exact g

theorem skip_spec (xs ys : Bits) (a : Bool) {fr : Banks} (hf : high fr)
    (h : Size (xs ++ ys)) :
    play (skip xs.length) (put fr (xs ++ ys) a) =
      put (Control.flip (sign xs.length) fr) (ys ++ xs) a := by
  induction xs generalizing ys fr with
  | nil => simp [sign,skip,play]
  | cons x xs ih =>
    have sz : Size (xs ++ (ys ++ [x])) := size_of h (by simp;omega)
    rw [List.length_cons,skip,play_append,List.cons_append,one x a (xs ++ ys) hf h,
      List.append_assoc,ih _ (high_flip hf _) sz,List.append_assoc,List.singleton_append,
      flip_twice,Bool.true_xor,sign]

theorem clear_one (x a : Bool) (xs : Bits) {fr : Banks} (hf : high fr)
    (h : Size (x::xs)) :
    play (Control.drop 12).masks (put fr (x::xs) a) =
      put (Control.flip (!x) fr) (xs ++ [false]) a := by
  have g := run_gate false a x 12 (by decide) hf xs h
  rw [Bool.false_and,Bool.xor_false,preserve] at g
  exact g

theorem take_one (x a : Bool) (xs : Bits) {fr : Banks} (hf : high fr)
    (h : Size (x::xs)) :
    play (Control.drop 10).masks (put fr (x::xs) a) =
      put (Control.flip (!x) fr) (xs ++ [false]) x := by
  have g := run_gate false a x 10 (by decide) hf xs h
  rw [Bool.false_and,Bool.xor_false,Control.load] at g
  exact g

def single (n : Nat) :=
  write ++ (skip (n+1) ++ ((Control.drop 12).masks ++ skip (n+1)))

theorem single_spec (a : Bool) (xs : Bits) {fr : Banks} (hf : high fr)
    (h : Size (false :: false :: xs)) :
    play (single xs.length) (put fr (false :: false :: xs) a) =
      put (Control.flip (!a) fr) (false :: (xs ++ [a])) false := by
  have w : play write (put fr (false::false::xs) a) =
      put fr (xs ++ [a,a]) false := double_write a false hf xs h
  have first := skip_spec (xs ++ [a]) [a] false hf (size_of h (by simp))
  rw [List.length_append,List.length_cons,List.length_nil,List.append_assoc,
    List.singleton_append,List.singleton_append] at first
  have second := clear_one a false (xs ++ [a]) (high_flip hf (sign (xs.length+1)))
    (size_of h (by simp))
  have final := skip_spec (xs ++ [a]) [false] false
    (high_flip (high_flip hf (sign (xs.length+1))) (!a)) (size_of h (by simp))
  rw [List.length_append,List.length_cons,List.length_nil,List.singleton_append] at final
  rw [single,play_append,w,play_append,first,play_append,second,final,flip_twice,
    flip_twice]
  have e (q : Bool) : (q ^^ ((!a) ^^ q)) = !a := by cases q <;> cases a <;> rfl
  rw [show 0+1 = 1 by rfl,e]

end Raw
end SerialTag32
