import SerialTag32.LiveLoop

/-! All short control words have a fixed bound. At the end of each
logical gate the short registers return to four or five bits. -/
namespace SerialTag32.Live
open Control Space Paired Ring
variable {fr : Banks} {B : Nat}

theorem plus (u v : Banks) : dataSize (u ++ v) = dataSize u + dataSize v := by
  induction u with
  | nil => simp [dataSize]
  | cons a u ih => cases a;simp [dataSize,ih,Nat.add_assoc]

@[simp] theorem flip_len (fr : Banks) (q : Bool) : dataSize (Control.flip q fr) = dataSize fr := by
  induction fr with
  | nil => rfl
  | cons a fr ih =>
    cases a;simp [Control.flip,dataSize,toggled] at ih ⊢;exact ih

theorem raw_len (fr : Banks) (xs : Bits) (a : Bool) :
    dataSize (Raw.put fr xs a) ≤ dataSize fr + xs.length+5 := by
  rw [Raw.put,pack,plus,dataSize,encode_length]
  cases a <;> simp [registers,dataSize] <;> omega

theorem unit {s : List Mask} {x : Bits} {a : Bool}
    (h : s.length ≤ 128) (l : dataSize fr+x.length+5 ≤ B) :
    Peak (2^128*B) s (Raw.put fr x a) := block h (Nat.le_trans (raw_len _ _ _) l)

theorem pairUnit {s : List Mask} {x : Bits} {a : Bool}
    (h : s.length ≤ 128) (l : dataSize fr+2*x.length+5 ≤ B) :
    Peak (2^128*B) s (put fr x a) := unit h (by rw [dupLen];exact l)

theorem skip (xs ys : Bits) (a : Bool) (hf : high fr) (h : Size (xs ++ ys))
    (cap : dataSize fr+(xs++ys).length+5 ≤ B) :
    Peak (2^128*B) (Raw.skip xs.length) (Raw.put fr (xs ++ ys) a) := by
  induction xs generalizing ys fr with
  | nil => exact unit (by decide) cap
  | cons x xs ih =>
    rw [List.cons_append] at h cap ⊢
    rw [List.length_cons,Raw.skip]
    apply Peak.append (unit (by decide) cap)
    rw [Raw.one x a _ hf h,List.append_assoc]
    apply ih _ (high_flip hf _) (Raw.size_of h (by simp;omega))
    simp at cap ⊢;omega

theorem walk (xs ys : Bits) (a : Bool) (hf : high fr) (h : Ready (xs++ys))
    (cap : dataSize fr+2*(xs++ys).length+5 ≤ B) :
    Peak (2^128*B) (Paired.walk xs.length) (put fr (xs ++ ys) a) := by
  induction xs generalizing ys with
  | nil => exact pairUnit (by decide) cap
  | cons x xs ih =>
    rw [List.cons_append] at h cap ⊢
    rw [List.length_cons,Paired.walk]
    apply Peak.append (pairUnit (by decide) cap)
    rw [pair true x a 12 (by decide) hf _ h,preserve,List.append_assoc]
    apply ih _ (same h (by simp;omega))
    simp at cap ⊢;omega

theorem clear (xs ys : Bits) (a : Bool) (hf : high fr) (h : Ready (xs++ys))
    (cap : dataSize fr+2*(xs++ys).length+5 ≤ B) :
    Peak (2^128*B) (Paired.clear xs.length) (put fr (xs ++ ys) a) := by
  induction xs generalizing ys with
  | nil => exact pairUnit (by decide) cap
  | cons x xs ih =>
    rw [List.cons_append] at h cap ⊢
    rw [List.length_cons,Paired.clear]
    apply Peak.append (pairUnit (by decide) cap)
    rw [pair false x a 12 (by decide) hf _ h,preserve,List.append_assoc]
    apply ih _ (same h (by simp;omega))
    simp at cap ⊢;omega

theorem compareWord (w xs rest : Bits) (a : Bool) (hf : high fr)
    (h : Ready (xs ++ rest)) (eq : w.length = xs.length)
    (cap : dataSize fr+2*(xs++rest).length+5 ≤ B) :
    Peak (2^128*B) (Paired.compareWord w) (put fr (xs ++ rest) a) := by
  induction w generalizing xs rest a with
  | nil => exact pairUnit (by decide) cap
  | cons b w ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [List.cons_append] at h cap ⊢
      rw [Paired.compareWord]
      apply Peak.append (pairUnit (by cases b <;> decide) cap)
      rw [pair true x a _ (by cases b <;> decide) hf _ h,List.append_assoc]
      apply ih _ _ _ (same h (by simp;omega)) (Nat.succ.inj eq)
      simp at cap ⊢;omega

end SerialTag32.Live
