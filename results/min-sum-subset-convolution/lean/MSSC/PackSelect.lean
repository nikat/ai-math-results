import MSSC.PackVectorFlat

/-! Indexing the j-th selected element by counting prefixes that
contain at most j selected elements. With j=0 this is the first hit. -/
namespace MSSC.Edition2.Rows

theorem sum_head (f : Nat → Nat) (m : Nat) :
    nsum f (m+1) = f 0 + nsum (fun j => f (j+1)) m := by
  rw [Nat.add_comm,sum_split]
  simp only [nsum,Nat.zero_add,Nat.add_comm 1]

variable {A : Type}

def skip (p : A → Bool) (w : List A) (i : Nat) :=
  nsum (fun j => if ((w.take (j+1)).filter p).length ≤ i then 1 else 0) w.length

theorem skip_miss {a : A} {p : A → Bool} (h : p a = false) (w : List A) (i : Nat) :
    skip p (a::w) i = 1 + skip p w i := by
  rw [skip,List.length_cons,sum_head]
  simp [h,skip]

theorem skip_hit {a : A} {p : A → Bool} (h : p a = true) (w : List A) (i : Nat) :
    skip p (a::w) (i+1) = 1 + skip p w i := by
  rw [skip,List.length_cons,sum_head]
  simp [h,skip]

theorem skip_first {a : A} {p : A → Bool} (h : p a = true) (w : List A) :
    skip p (a::w) 0 = 0 := by
  simp [skip,h,sum_const]

theorem skip_get (w : List A) (p : A → Bool) (j : Nat) :
    (w.filter p)[j]? = w[skip p w j]? := by
  induction w generalizing j with
  | nil => simp
  | cons a w ih =>
    cases h : p a with
    | false => rw [skip_miss h,Nat.add_comm,List.getElem?_cons_succ]
               simpa only [List.filter_cons,h,Bool.false_eq_true,↓reduceIte] using ih j
    | true =>
      cases j with
      | zero => simp [skip_first h,h]
      | succ j => rw [skip_hit h,Nat.add_comm 1,List.getElem?_cons_succ]
                  simpa only [List.filter_cons,h,↓reduceIte,List.getElem?_cons_succ] using ih j

theorem skip_index [BEq A] [LawfulBEq A] (w : List A) (a : A) :
    skip (fun v => v == a) w 0 = w.idxOf a := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases h : x == a with
    | false =>
      rw [skip_miss (p:=fun v => v == a) h,ih]
      simp [List.idxOf_cons,h] <;> omega
    | true =>
      rw [skip_first (p:=fun v => v == a) h]
      simp [List.idxOf_cons,h] <;> omega

theorem count_selected [Inhabited A] (w : List A) (p : A → Bool) :
    nsum (fun i => (p (w[i]?.getD default)).toNat) w.length = (w.filter p).length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.length_cons,sum_head]
    cases h : p a <;> simp [h,ih,Nat.add_comm]

end MSSC.Edition2.Rows
