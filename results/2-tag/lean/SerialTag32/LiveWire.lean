import SerialTag32.LiveMap

/-! Bound each long traversal between individual control gates.
The number of traversals does not multiply the space requirement. -/
namespace SerialTag32.Live
open Space Control Raw Ring
open Paired (write blanks blank_next)
variable {B : Nat}

theorem single_peak (a : Bool) (xs : Bits) {fr : Banks} (hf : high fr)
    (h : Size (false :: false :: xs)) (cap : dataSize fr+xs.length+2+5 ≤ B) :
    Peak (2^128*B) (single xs.length) (put fr (false::false::xs) a) := by
  have w : play write (put fr (false::false::xs) a) =
      put fr (xs ++ [a,a]) false := double_write a false hf xs h
  have first := skip_spec (xs ++ [a]) [a] false hf (size_of h (by simp))
  rw [List.length_append,List.length_cons,List.length_nil,List.append_assoc,
    List.singleton_append,List.singleton_append] at first
  have second := clear_one a false (xs ++ [a]) (high_flip hf (sign (xs.length+1)))
    (size_of h (by simp))
  rw [single]
  apply Peak.append (unit (by decide) (by simp;omega));rw [w]
  have p := Live.skip (B:=B) (xs ++ [a]) [a] false hf (size_of h (by simp)) (by simp;omega)
  rw [List.length_append,List.length_cons,List.length_nil,List.append_assoc,
    List.singleton_append] at p
  apply Peak.append p;rw [first]
  apply Peak.append (unit (by decide) (by simp;omega));rw [second]
  have q := Live.skip (B:=B) (xs ++ [a]) [false] false
    (high_flip (high_flip hf (sign (xs.length+1))) (!a)) (size_of h (by simp)) (by simp;omega)
  rw [List.length_append,List.length_cons,List.length_nil] at q
  exact q

theorem up_atom (x : Bool) (xs ys : Bits) {fr : Banks} (hf : high fr)
    (h : Size (x :: (xs ++ false::false::ys)))
    (cap : dataSize fr+xs.length+ys.length+3+5 ≤ B) :
    Peak (2^128*B) (toPair xs.length ys.length) (put fr (x::(xs ++ false::false::ys)) false) := by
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
  rw [toPair]
  apply Peak.append (unit (by decide) (by simp;omega));rw [a]
  apply Peak.append (Live.skip xs _ _ (high_flip hf _) (size_of h (by simp;omega)) (by simp;omega))
  rw [b]
  apply Peak.append (unit (by decide) (by simp;omega));rw [c]
  have d := Live.skip (B:=B) (ys ++ [false]) (xs ++ [x,x]) false fh
    (size_of h (by simp;omega)) (by simp [f];omega)
  rw [List.length_append,List.length_cons,List.length_nil] at d
  exact d

theorem down_atom (x : Bool) (xs ys : Bits) {fr : Banks} (hf : high fr)
    (h : Size (x :: x :: (xs ++ false::false::ys)))
    (cap : dataSize fr+xs.length+ys.length+4+5 ≤ B) :
    Peak (2^128*B) (toSingle xs.length ys.length) (put fr (x::x::(xs ++ false::false::ys)) false) := by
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
  rw [toSingle]
  apply Peak.append (unit (by decide) (by simp;omega));rw [a]
  apply Peak.append (Live.skip xs _ _ hf (size_of h (by simp;omega)) (by simp;omega))
  rw [b]
  have u := single_peak (B:=B) x ((ys ++ [false,false]) ++ xs) (high_flip hf (sign xs.length))
    (size_of h (by simp;omega)) (by simp;omega)
  have eq : (ys ++ [false,false] ++ xs).length = ys.length+2+xs.length := by simp;omega
  rw [eq] at c u
  apply Peak.append u;rw [c]
  have d := Live.skip (B:=B) (false :: (ys ++ [false,false])) (xs ++ [x]) false
    (high_flip (high_flip hf (sign xs.length)) (!x)) (size_of h (by simp;omega)) (by simp;omega)
  rw [show (false :: (ys ++ [false,false])).length = ys.length+3 by simp,List.cons_append] at d
  exact d

theorem up (xs z e : Bits) {fr : Banks} (hf : high fr) (h : Size (wire xs z e))
    (cap : dataSize fr+(wire xs z e).length+5 ≤ B) :
    Peak (2^128*B) (liftBits xs.length z.length e.length) (put fr (wire xs z e) false) := by
  induction xs generalizing z e fr with
  | nil => exact unit (by change 0 ≤ 128;decide) cap
  | cons x xs ih =>
    let u := xs ++ duplicate z
    let v := blanks (2*xs.length) ++ e
    have a : wire (x::xs) z e = x :: (u ++ false::false::v) := by
      simp only [wire,u,v,List.length_cons,Nat.mul_succ,blank_next,List.append_assoc,
        List.cons_append]
    have l : (wire (x::xs) z e).length = u.length+v.length+3 := by rw [a];simp;omega
    have ev := Raw.parity h (by rw [l];omega)
    rw [l] at ev
    have go := toPair_spec x u v hf (a ▸ h) ev
    have bound := up_atom (B:=B) x u v hf (a ▸ h) (by omega)
    have b : u ++ x :: x :: (v ++ [false]) =
        wire xs (z ++ [x]) (e ++ [false]) := by
      simp only [wire,u,v,Paired.dupApp,List.append_assoc]
      rfl
    rw [b] at go
    rw [show u.length = xs.length+2*z.length by simp [u],
      show v.length = 2*xs.length+e.length by simp [v]] at go bound
    have sz : Size (wire xs (z ++ [x]) (e ++ [false])) := by
      apply size_of h
      simp [wire];omega
    rw [List.length_cons,liftBits,a]
    apply Peak.append bound
    rw [go]
    have tailStep := ih (z ++ [x]) (e ++ [false]) (high_flip hf (!x)) sz
      (by simp [wire] at cap ⊢;omega)
    simp only [List.length_append,List.length_cons,List.length_nil] at tailStep
    exact tailStep

theorem down (xs z e : Bits) {fr : Banks} (hf : high fr) (h : Size (paired xs z e))
    (cap : dataSize fr+(paired xs z e).length+5 ≤ B) :
    Peak (2^128*B) (lowerBits xs.length z.length e.length) (put fr (paired xs z e) false) := by
  induction xs generalizing z e fr with
  | nil => exact unit (by change 0 ≤ 128;decide) cap
  | cons x xs ih =>
    let u := duplicate xs ++ z
    let v := blanks xs.length ++ e
    have a : paired (x::xs) z e = x :: x :: (u ++ false::false::v) := by
      simp only [paired,u,v,List.length_cons,blank_next,List.append_assoc,List.cons_append,
        show duplicate (x::xs) = x::x::duplicate xs by rfl]
    have l : (paired (x::xs) z e).length = u.length+v.length+4 := by rw [a];simp;omega
    have ev := Raw.parity h (by rw [l];omega)
    rw [l] at ev
    have go := toSingle_spec x u v hf (a ▸ h) ev
    have bound := down_atom (B:=B) x u v hf (a ▸ h) (by omega)
    have b : u ++ x :: false :: (v ++ [false,false]) =
        paired xs (z ++ [x]) (e ++ [false,false]) := by
      simp only [paired,u,v,blank_next,List.append_assoc,List.cons_append,List.nil_append]
    rw [b] at go
    rw [show u.length = 2*xs.length+z.length by simp [u],
      show v.length = xs.length+e.length by simp [v]] at go bound
    have sz : Size (paired xs (z ++ [x]) (e ++ [false,false])) := by
      apply size_of h
      simp [paired];omega
    rw [List.length_cons,lowerBits,a]
    apply Peak.append bound
    rw [go]
    have tailStep := ih (z ++ [x]) (e ++ [false,false]) (high_flip hf x) sz
      (by simp [paired] at cap ⊢;omega)
    simp only [List.length_append,List.length_cons,List.length_nil] at tailStep
    exact tailStep

end SerialTag32.Live
