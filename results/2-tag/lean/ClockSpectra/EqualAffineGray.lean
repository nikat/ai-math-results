import ClockSpectra.EqualAffineRestriction

/-! Discrete form of the alternating Gray-code identity. The signed
sum on a token word is the residual for the entire future digit
series. Its step is an integer identity, with the two boundary bits
cancelling on an identity word with an even number of sources. -/
namespace ClockSpectra.EqualAffine

def sec (P : Rules) (w : W) (x : Bool) := child P w (!x)
def out (P : Rules) (w : W) (x : Bool) := x ^^ parity (w.flatMap P)
def pick (P : Rules) (r x : Bool) := x ^^ bit P r false

def alt (f : L → Int) : W → Int
  | [] => 0
  | i::w => f i + (if i = 0 then 1 else -1)*alt f w

def weight (P : Rules) (i : L) : Int :=
  let a := offset P false - 2*pos P false false
  let b := 2*(pos P true false-pos P false false)+delta P+err P
  if i = 0 then 1 else if i = 1 then a else a+b

def signB (w : W) := alt (fun i => if i = 2 then 1 else 0) w

def gray (P : Rules) : W → Bool → Int
  | [],_ => 0
  | i::w,x =>
    let r := decide (i = 2)
    let y := x ^^ parity (P i)
    if i = 0 then gray P w y else ((r ^^ pick P r x).toNat : Int) - gray P w y

variable {P : Rules} {w : W} {n : Nat}

theorem Layout.active (h : Layout P) (r x : Bool) : bit P r (pick P r x) = x := by
  unfold pick
  cases e : bit P r false <;> cases x <;> simp [h.flip,e]

theorem sec_cons (P : Rules) (i : L) (w : W) (x : Bool) :
    sec P (i::w) x = stripe (!x) (P i) ++ sec P w (x ^^ parity (P i)) := by
  unfold sec child
  rw [List.flatMap_cons,Trace.stripe_append]
  cases x <;> cases h : parity (P i) <;> rfl

theorem Layout.sec_copy (h : Layout P) (w : W) (x : Bool) :
    sec P (0::w) x = List.replicate x.toNat 0 ++ sec P w (!x) := by
  rw [sec_cons,h.copy]
  cases x <;> rfl

theorem Layout.sec_source (h : Layout P) (r : Bool) (w : W) (x : Bool) :
    sec P (letter r :: w) x =
      pieces (letter (pick P r x)) (left P r (pick P r x)) (right P r (pick P r x)) ++
        sec P w (x ^^ parity (row P r)) := by
  have hs := h.shape r (pick P r x)
  unfold part row at hs
  rw [h.active] at hs
  rw [sec_cons,hs];rfl

theorem out_cons (P : Rules) (i : L) (w : W) (x : Bool) :
    out P (i::w) x = out P w (x ^^ parity (P i)) := by
  rw [out,out,List.flatMap_cons,parity_append,Bool.xor_assoc]

theorem alt_copy (f : L → Int) (u : W) (l : Nat) :
    alt f (List.replicate l 0 ++ u) = l*f 0 + alt f u := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [List.replicate_succ,List.cons_append,alt,ih]
    simp;grind

theorem alt_source (f : L → Int) (u : W) (r : Bool) (l v : Nat) :
    alt f (pieces (letter r) l v ++ u) =
      ((l:Int)-v)*f 0 + f (letter r) - alt f u := by
  simp only [pieces,List.append_assoc,List.cons_append,List.nil_append,alt_copy,alt]
  cases r <;> simp [letter] <;> grind

theorem gray_source (P : Rules) (r : Bool) (w : W) (x : Bool) :
    gray P (letter r :: w) x =
      ((r ^^ pick P r x).toNat : Int) - gray P w (x ^^ parity (row P r)) := by
  cases r <;> simp [gray,letter,row]

theorem signB_parity (w : W) : signB w % 2 = (w.count 2 : Int) % 2 := by
  unfold signB
  induction w with
  | nil => rfl
  | cons i w ih =>
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
      simp [alt] <;> omega

theorem Layout.local (h : Layout P) (r x : Bool) :
    let c := pick P r x
    2*(((left P r c : Int)-right P r c)+weight P (letter c)) =
      weight P (letter r) + K P * c.toNat - err P * (r ^^ c).toNat +
        x.toNat + (x ^^ parity (row P r)).toNat := by
  have e := h.len r (pick P r x)
  unfold pos at e
  rw [h.active] at e
  have ep : pos P r (pick P r x) = 2*(left P r (pick P r x):Int)-x.toNat := by
    rw [pos,h.active]
  dsimp only
  unfold weight K D err gap delta
  cases ec : pick P r x <;> cases r <;> simp [ec,letter] at e ep ⊢ <;> omega

theorem Layout.alternating (h : Layout P) (w : W) (x : Bool) :
    2 * alt (weight P) (sec P w x) =
      alt (weight P) w + K P * signB (sec P w x) - err P * gray P w x +
        x.toNat - (-1:Int)^arity w * (out P w x).toNat := by
  unfold signB
  induction w generalizing x with
  | nil =>
    have e : out P [] x = x := by simp [out]
    rw [e,show arity [] = 0 from rfl,show sec P [] x = [] from rfl]
    simp [alt,gray]
    <;> omega
  | cons i w ih =>
    have ha : arity (i::w) = arity [i] + arity w := arity_cat [i] w
    rcases (by decide : ∀ i : L, i = 0 ∨ ∃ r, i = letter r) i with rfl|⟨r,rfl⟩
    · rw [h.sec_copy,alt_copy,alt_copy,alt,gray,out_cons,h.copy,ha,show arity [0] = 0 from rfl]
      have e : weight P 0 = 1 := by simp [weight]
      have hy := ih (!x)
      cases x <;> simp [e] at hy ⊢ <;> grind
    · rw [h.sec_source,alt_source,alt_source,alt,gray_source,out_cons,ha,
        show arity [letter r] = 1 from by cases r <;> rfl,Nat.add_comm,Int.pow_succ]
      have e : weight P 0 = 1 := by simp [weight]
      have ef (c : Bool) : (if letter c = 2 then (1:Int) else 0) = c.toNat := by
        cases c <;> rfl
      have en : letter r ≠ 0 := by cases r <;> decide
      have hy := ih (x ^^ parity (row P r))
      have he := h.local r x
      dsimp only at he
      rw [ef,e]
      change _ = _ - _ * ((out P w (x ^^ parity (row P r))).toNat:Int)
      simp [en];grind

theorem Layout.sec_arity (h : Layout P) (w : W) (x : Bool) :
    arity (sec P w x) = arity w := h.arity_child _ _

theorem sec_id (hw : IdWord P w) (x : Bool) : IdWord P (sec P w x) := section_id hw _

theorem Layout.pair (h : Layout P) (w : W) :
    2*(signB (sec P w false) + signB (sec P w true)) = 1-(-1:Int)^arity w ∧
    2*(gray P w false + gray P w true) = 1-(-1:Int)^arity w := by
  unfold signB
  induction w with
  | nil => simp [sec,child,stripe,alt,gray,arity]
  | cons i w ih =>
    rw [show arity (i::w) = arity [i] + arity w from arity_cat [i] w]
    rcases (by decide : ∀ i : L, i = 0 ∨ ∃ r, i = letter r) i with rfl|⟨r,rfl⟩
    · rw [h.sec_copy,h.sec_copy,alt_copy,alt_copy,gray,gray,h.copy,show arity [0] = 0 from rfl]
      simp at ih ⊢; omega
    · rw [h.sec_source,h.sec_source,alt_source,alt_source,gray_source,gray_source,
        show arity [letter r] = 1 from by cases r <;> rfl,Nat.add_comm,Int.pow_succ]
      have ef (c : Bool) : (if letter c = 2 then (1:Int) else 0) = c.toNat := by
        cases c <;> rfl
      rw [ef,ef]
      cases x : parity (row P r) <;> cases y : bit P r false <;> cases r <;>
        simp [pick,y] <;> omega

end ClockSpectra.EqualAffine
