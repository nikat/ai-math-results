import MSSC.PackGaussHistory

/-! The history is generated in one forward traversal. Entries already
read by a partial traversal remain unchanged when a column is added. -/
namespace MSSC.Edition2.Gauss
open Binary

def book (w e : Nat) : Nat → Nat
  | 0 => 0
  | t+1 =>
    let a := book w e t
    addRow w a t (size w a t) (applyTo w a (part w e t) t)

def rank (w e t : Nat) := size w (book w e t) t
def code (w e t y : Nat) := applyTo w (book w e t) y t
def decode (w e t x : Nat) := undo w (book w e t) t x
def lift (w e t k : Nat) := embed w (book w e t) k t
def entry (w e t : Nat) := code w e t (part w e t)

theorem rank_width (w e t : Nat) : rank w e t ≤ w := size_le ..
theorem code_lt {w y : Nat} (e t : Nat) (h : y < 2^w) : code w e t y < 2^w :=
  apply_lt _ _ h
theorem entry_lt (w e t : Nat) : entry w e t < 2^w := code_lt _ _ (part_lt ..)
theorem lift_lt (w e t k : Nat) : lift w e t k < 2^t := embed_lt ..

theorem next (w e t : Nat) :
    book w e (t+1) = addRow w (book w e t) t (rank w e t) (entry w e t) := rfl

theorem rank_lt (w e t : Nat) : rank w e t < 2^w :=
  Nat.lt_of_le_of_lt (rank_width ..) Nat.lt_two_pow_self

theorem book_lt (w e t : Nat) : book w e t < 2^(w*(2*t)) := by
  induction t with
  | zero => exact Nat.two_pow_pos _
  | succ t ih =>
    rw [next,Nat.mul_succ 2]
    exact put_lt (put_lt ih (rank_lt ..)) (entry_lt ..)

theorem new_row (w e t : Nat) :
    row w (book w e (t+1)) t = rank w e t := by
  rw [next,row,addRow,put_earlier _ _ _ (Nat.lt_succ_self _),put_last (book_lt ..)
    (rank_lt ..),Nat.min_eq_right (rank_width ..)]

theorem new_col (w e t : Nat) :
    col w (book w e (t+1)) t = entry w e t := by
  rw [next,col,addRow,put_last (put_lt (book_lt ..) (rank_lt ..)) (entry_lt ..)]

theorem earlier {j t : Nat} (w e : Nat) (h : j < t) :
    row w (book w e (t+1)) j = row w (book w e t) j ∧
    col w (book w e (t+1)) j = col w (book w e t) j := by
  have eq (k : Nat) (hk : k < 2*t) :
      part w (book w e (t+1)) k = part w (book w e t) k := by
    rw [next,addRow,put_earlier _ _ _ (by omega),put_earlier _ _ _ hk]
  exact ⟨congrArg (min w) (eq _ (by omega)),eq _ (by omega)⟩

theorem prefix_eq (w e t x : Nat) {i : Nat} (hi : i ≤ t) :
    applyTo w (book w e (t+1)) x i = applyTo w (book w e t) x i ∧
    embed w (book w e (t+1)) x i = embed w (book w e t) x i := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    have h := earlier w e (show i < t from hi)
    obtain ⟨a,b⟩ := ih (by omega)
    simp only [applyTo,embed,move,h.1,h.2,a,b,and_self]

theorem code_succ (w e t y : Nat) :
    code w e (t+1) y = pivot (rank w e t) (entry w e t) (code w e t y) := by
  rw [code,applyTo,move,new_row,new_col,(prefix_eq _ _ _ _ (Nat.le_refl _)).1]
  rfl

theorem lift_succ (w e t k : Nat) :
    lift w e (t+1) k = lift w e t k + 2^t *
      (if entry w e t < 2^rank w e t then 0 else k/2^rank w e t%2) := by
  rw [lift,embed,new_row,new_col,(prefix_eq _ _ _ _ (Nat.le_refl _)).2]
  rfl

theorem rank_succ (w e t : Nat) : rank w e (t+1) = more (rank w e t) (entry w e t) := by
  simp only [rank,size,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,new_col,new_row]

theorem rank_columns (w e t : Nat) : rank w e t ≤ t := by
  induction t with
  | zero => simp [rank,size]
  | succ t ih =>
    rw [rank_succ,more]
    split <;> omega

end MSSC.Edition2.Gauss
