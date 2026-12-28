import SerialTag32.EcoUniversal

/-! A shorter paired broadcast. The exceptional case a = x = true
is excluded by uniqueness of the matching table row. In particular this
is *not* an unrestricted XOR gate. -/
namespace SerialTag32.Burst
open Control Paired

def first : Code := ⟨0,[4,7]⟩
def second : Code := ⟨6,[7,0]⟩
def mid (a : Bool) : Banks :=
  [(128,[!a]),(32,if a then [true,false] else [false]),(8,[false]),(2,[true])]

theorem beginBit (a x : Bool) (e : a = true → x = false) :
    implements first (registers a) x (mid a) (a || x) := by
  cases a <;> cases x <;> first | rfl | exact False.elim (by have := e rfl;contradiction)

theorem endBit (a x : Bool) (e : a = true → x = false) :
    implements second (mid a) x (registers a) (a || x) := by
  cases a <;> cases x <;> first | rfl | exact False.elim (by have := e rfl;contradiction)

def gate := first.masks ++ second.masks

theorem emit (a x : Bool) (e : a = true → x = false) {fr : Banks} (hf : high fr)
    (xs : Bits) (h : Ready (x::xs)) :
    play gate (put fr (x::xs) a) = put fr (xs ++ [a || x]) a := by
  have z : Ring.Size (x::(duplicate xs ++ [a || x])) := by
    change Ring.Size (x::x::duplicate xs) at h
    simpa [Ring.Size] using h
  unfold put
  rw [gate,play_append,show duplicate (x::xs) = x::x::duplicate xs by rfl,
    transfer (beginBit a x e) hf (x::duplicate xs) h,List.cons_append,
    transfer (endBit a x e) (high_flip hf _) _ z,flip_twice,Bool.xor_self,flip_zero,
    dupApp,List.append_assoc]
  rfl

def line : Bits → Codeword
  | [] => []
  | b::bs => (if b then gate else op true 12) ++ line bs

theorem line_hit (bs rest : Bits) {fr : Banks} (hf : high fr) (h : Ready (blanks bs.length ++ rest)) :
    play (line bs) (put fr (blanks bs.length ++ rest) true) =
      put fr (rest ++ bs) true := by
  induction bs generalizing rest with
  | nil => simp [line,blanks,play]
  | cons b bs ih =>
    rw [List.length_cons,blank_next,List.cons_append] at h ⊢
    have z := same (ys:=blanks bs.length ++ (rest ++ [b])) h (by simp;omega)
    have a : play (if b then gate else op true 12)
        (put fr (false :: (blanks bs.length ++ rest)) true) =
        put fr ((blanks bs.length ++ rest) ++ [b]) true := by
      cases b
      · exact pair true false true 12 (by decide) hf _ h
      · exact emit true false (by simp) hf _ h
    rw [line,play_append,a,List.append_assoc,ih _ z,List.append_assoc,List.singleton_append]

theorem line_miss (bs xs rest : Bits) (l : bs.length = xs.length)
    {fr : Banks} (hf : high fr) (h : Ready (xs ++ rest)) :
    play (line bs) (put fr (xs ++ rest) false) = put fr (rest ++ xs) false := by
  induction bs generalizing xs rest with
  | nil => cases xs <;> simp_all [line,play]
  | cons b bs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [List.cons_append] at h ⊢
      have z := same (ys:=xs ++ (rest ++ [x])) h (by simp;omega)
      have a : play (if b then gate else op true 12) (put fr (x :: (xs ++ rest)) false) =
          put fr ((xs ++ rest) ++ [x]) false := by
        cases b
        · simp only [Bool.false_eq_true,ite_false];rw [pair true x false 12 (by decide) hf _ h,preserve,Bool.true_and]
        · exact emit false x (by simp) hf _ h
      rw [line,play_append,a,List.append_assoc,ih _ _ (Nat.succ.inj l) z,
        List.append_assoc,List.singleton_append]

end SerialTag32.Burst
