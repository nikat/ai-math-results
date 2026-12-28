import SerialTag32.Printer

/-! Operational lemmas for the table printer. The counter is popped
high bit first during dispatch, then low bit first during carry. -/
namespace SerialTag32
namespace Lower
open Source
variable {k : Nat} {f : Bits → Bits} {out : Bits}

def zeroes (i : Nat) := List.replicate i false

theorem setup (i : Nat) (hi : i ≤ k) (a : Bits)
    (tail : Run k f (.root []) (zeroes i ++ a) [] out) :
    Run k f (.setup i) a [] out := by
  induction i generalizing a with
  | zero => exact go (contains_setup 0 hi) (by rfl) tail
  | succ i ih =>
    have h : zeroes (i+1) ++ a = zeroes i ++ (false::a) := by
      rw [zeroes,zeroes,List.replicate_succ',List.append_assoc,List.singleton_append]
    rw [h] at tail
    exact go (contains_setup _ hi) rfl (ih (by omega) _ tail)

theorem clean (i : Nat) (hi : i ≤ k) (f : Bits → Bits) (out : Bits) :
    Run k f (.clean i) (zeroes i ++ out) [] out := by
  induction i with
  | zero =>
    apply Halts.halt
    simp only [Source.step,printer,found (contains_clean _ hi)]
    rfl
  | succ i ih =>
    rw [zeroes,List.replicate_succ,List.cons_append]
    exact go (contains_clean _ hi) rfl (ih (by omega))

theorem write (w : Bits) (hw : w.length ≤ k) (a b : Bits)
    (tail : Run k f (.inc k true) (w.reverse ++ a) b out) :
    Run k f (.writer w) a b out := by
  induction w generalizing a with
  | nil => exact go (contains_write [] hw) rfl tail
  | cons x w ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at tail
    rw [List.length_cons] at hw
    exact go (contains_write (x::w) hw) rfl (ih (by omega) _ tail)

def Table (k : Nat) (f : Bits → Bits) := ∀ x : Bits, x.length = k → (f x).length = k

theorem dispatch (table : Table k f) (xs saved a : Bits)
    (h : xs.length+saved.length=k)
    (tail : Run k f (.inc k true) (f (xs.reverse ++ saved) ++ a) (xs.reverse ++ saved) out) :
    Run k f (.root saved) (xs ++ a) saved out := by
  induction xs generalizing saved with
  | nil =>
    simp only [List.length_nil,Nat.zero_add] at h
    simp only [List.reverse_nil,List.nil_append] at tail
    have wr := write (k := k) (f := f) (out := out) (f saved).reverse
      (by rw [List.length_reverse,table _ h];exact Nat.le_refl _) a saved (by simpa using tail)
    exact go (contains_root _ (Nat.le_of_eq h)) (by simp [instruction,h,eval]) wr
  | cons x xs ih =>
    rw [List.length_cons] at h
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at tail
    have next := ih (x::saved) (by simp;omega) tail
    have push := go (l := .save saved x) (a := xs ++ a) (b := saved)
      (contains_save _ _ (by omega)) (by rfl) next
    apply go (contains_root saved (by omega)) _ push
    rw [instruction,ite_eq_right (by omega)]
    cases x <;> rfl

theorem carry (b c : Bool) (p a : Bits) (h : p.length+1 ≤ k)
    (tail : Run k f (.inc p.length (b && c)) ((b ^^ c)::a) p out) :
    Run k f (.inc (p.length+1) c) a (b::p) out := by
  have push := go (l := .put p.length c b) (a := a) (b := p)
    (contains_put _ _ _ (by omega)) rfl tail
  exact go (contains_inc _ _ h) (by cases b <;> rfl) push

theorem restore (p a : Bits) (h : p.length ≤ k)
    (tail : Run k f (.root []) (p.reverse ++ a) [] out) :
    Run k f (.inc p.length false) a p out := by
  induction p generalizing a with
  | nil => exact go (contains_inc 0 false h) rfl tail
  | cons b p ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at tail
    rw [List.length_cons] at h
    apply carry b false _ _ h
    simpa using ih _ (by omega) tail

end Lower
end SerialTag32
