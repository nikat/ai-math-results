import SerialTag32.Raw

/-! Transfer a bit between a single raw position and an adjacent pair
elsewhere on the control ring. Travel is specified only by distances. -/
namespace SerialTag32
namespace Raw
open Control Ring

def toPair (i j : Nat) :=
  (Control.drop 10).masks ++ (skip i ++ (Paired.write ++ skip (j+1)))

def toSingle (i j : Nat) :=
  Paired.op false 10 ++ (skip i ++ (single (j+2+i) ++ skip (j+3)))

theorem toPair_spec (x : Bool) (xs ys : Bits) {fr : Banks} (hf : high fr)
    (h : Size (x :: (xs ++ false::false::ys)))
    (even : sign (xs.length + ys.length + 3) = false) :
    play (toPair xs.length ys.length)
      (put fr (x :: (xs ++ false::false::ys)) false) =
    put (Control.flip (!x) fr) (xs ++ x :: x :: (ys ++ [false])) false := by
  have a := take_one x false _ hf h
  rw [List.append_assoc,List.cons_append,List.cons_append] at a
  have b := skip_spec xs (false::false::(ys ++ [false])) x (high_flip hf (!x))
    (size_of h (by simp;omega))
  rw [List.cons_append,List.cons_append] at b
  let f := Control.flip (sign xs.length) (Control.flip (!x) fr)
  have fh : high f := high_flip (high_flip hf _) _
  have c : play Paired.write (put f (false::false::((ys ++ [false]) ++ xs)) x) =
      put f ((ys ++ [false]) ++ xs ++ [x,x]) false :=
    double_write x false fh _ (size_of h (by simp;omega))
  rw [List.append_assoc (ys ++ [false])] at c
  have d := skip_spec (ys ++ [false]) (xs ++ [x,x]) false fh (size_of h (by simp;omega))
  rw [List.length_append,List.length_cons,List.length_nil,List.append_assoc xs,
    List.cons_append,List.cons_append,List.nil_append] at d
  rw [toPair,play_append,a,play_append,b,play_append,c,d]
  have s : (sign xs.length ^^ sign (ys.length+1)) = false := by
    rw [← sign_add,←Nat.add_assoc]
    rw [show xs.length+ys.length+3 = xs.length+ys.length+1+1+1 by omega,sign,sign,
      Bool.not_not] at even
    exact even
  unfold f
  rw [flip_twice,show 0+1 = 1 by rfl,s,flip_zero]

theorem toSingle_spec (x : Bool) (xs ys : Bits) {fr : Banks} (hf : high fr)
    (h : Size (x :: x :: (xs ++ false::false::ys)))
    (even : sign (xs.length + ys.length + 4) = false) :
    play (toSingle xs.length ys.length)
      (put fr (x :: x :: (xs ++ false::false::ys)) false) =
    put (Control.flip x fr) (xs ++ x :: false :: (ys ++ [false,false])) false := by
  have a : play (Paired.op false 10) (put fr (x::x::(xs ++ false::false::ys)) false) =
      put fr ((xs ++ false::false::ys) ++ [false,false]) x := by
    have z := take_one x false _ hf h
    rw [List.cons_append] at z
    rw [Paired.op,play_append]
    change play (Control.drop 12).masks (play (Control.drop 10).masks _) = _
    rw [z,clear_one _ _ _ (high_flip hf _) (size_of h (by simp;omega)),flip_twice,
      Bool.xor_self,flip_zero,List.append_assoc]
    rfl
  rw [List.append_assoc,List.cons_append,List.cons_append] at a
  have b := skip_spec xs (false::false::(ys ++ [false,false])) x hf (size_of h (by simp;omega))
  rw [List.cons_append,List.cons_append] at b
  have c := single_spec x ((ys ++ [false,false]) ++ xs) (high_flip hf (sign xs.length))
    (size_of h (by simp;omega))
  rw [List.append_assoc (ys ++ [false,false])] at c
  have d := skip_spec (false :: (ys ++ [false,false])) (xs ++ [x]) false
    (high_flip (high_flip hf (sign xs.length)) (!x)) (size_of h (by simp;omega))
  rw [List.cons_append,List.append_assoc xs,List.singleton_append] at d
  have eq : (false :: (ys ++ [false,false])).length = ys.length+3 := by simp
  rw [eq] at d
  rw [show (ys ++ [false,false] ++ xs).length = ys.length+2+xs.length by simp;omega] at c
  rw [toSingle,play_append,a,play_append,b,play_append,c,d,flip_twice,flip_twice]
  have s : (sign xs.length ^^ sign (ys.length+3)) = true := by
    rw [← sign_add,←Nat.add_assoc]
    rw [show xs.length+ys.length+4 = xs.length+ys.length+3+1 by omega,sign] at even
    simpa using even
  rw [Bool.xor_left_comm, s, Bool.xor_true,Bool.not_not]

end Raw
end SerialTag32
