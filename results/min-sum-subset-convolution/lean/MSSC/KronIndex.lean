import MSSC.BlockWord
import MSSC.Kronecker

/-!
Base-p enumeration of words, with the last letter least significant.
No positivity assumption is needed. The index of the empty word is
zero even for p = 0. A nonempty word or an index for a nonempty word
already implies that the alphabet is nonempty.
-/
namespace MSSC.Kron
variable {p n k d : Nat}

private def extendIndex (i : Fin (p^n)) (a : Fin p) : Fin (p^(n+1)) :=
  ⟨p*i.val + a.val, by
    have h := Nat.mul_le_mul_left p i.isLt
    rw [Nat.mul_succ] at h
    rw [Nat.pow_succ,Nat.mul_comm (p^n)]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left a.isLt _) h⟩

private theorem index_pos (i : Fin (p^(n+1))) : 0 < p := by
  have h := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  rw [Nat.pow_succ] at h
  exact Nat.pos_of_mul_pos_left h

private def initialIndex (i : Fin (p^(n+1))) : Fin (p^n) :=
  ⟨i.val / p, (Nat.div_lt_iff_lt_mul (index_pos i)).mpr (by rw [←Nat.pow_succ]; exact i.isLt)⟩

private def finalLetter (i : Fin (p^(n+1))) : Fin p :=
  ⟨i.val % p, Nat.mod_lt _ (index_pos i)⟩

private theorem initialIndex_extend (i : Fin (p^n)) (a : Fin p) :
    initialIndex (extendIndex i a) = i := by
  apply Fin.ext
  change (p*i.val+a.val) / p = i.val
  rw [Nat.mul_add_div (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt),
    Nat.div_eq_of_lt a.isLt,Nat.add_zero]

private theorem finalLetter_extend (i : Fin (p^n)) (a : Fin p) :
    finalLetter (extendIndex i a) = a := by
  apply Fin.ext
  change (p*i.val+a.val) % p = a.val
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt a.isLt]

private theorem extendIndex_eta (i : Fin (p^(n+1))) :
    extendIndex (initialIndex i) (finalLetter i) = i :=
  Fin.ext (Nat.div_add_mod i.val p)

def index : {p n : Nat} → Word p n → Fin (p^n)
  | _, 0, _ => ⟨0, Nat.zero_lt_one⟩
  | _, n+1, x => extendIndex (index (fun j : Fin n => x j.castSucc)) (x (Fin.last n))

def unindex : {p n : Nat} → Fin (p^n) → Word p n
  | _, 0, _ => Fin.elim0
  | _, _+1, i => snoc (unindex (initialIndex i)) (finalLetter i)

theorem index_snoc (x : Word p n) (a : Fin p) :
    (index (snoc x a)).val = p*(index x).val + a.val := by
  rw [index,snoc_last]
  simp only [snoc_cast,extendIndex]

theorem index_unindex (i : Fin (p^n)) : index (unindex i) = i := by
  induction n with
  | zero =>
    apply Fin.ext
    change 0 = i.val
    have h : i.val < 1 := i.isLt
    omega
  | succ n ih =>
    rw [unindex,index]
    simp only [snoc_cast,snoc_last,ih,extendIndex_eta]

theorem unindex_index (x : Word p n) : unindex (index x) = x := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    rw [index,unindex,initialIndex_extend,finalLetter_extend,ih,snoc_eta]

/-- Read each consecutive k-letter block as a single index. -/
def group (x : Word p (k*d)) : Word (p^k) d := fun j => index (pack x j)

def ungroup (y : Word (p^k) d) : Word p (k*d) := unpack (fun j => unindex (y j))

theorem group_ungroup (y : Word (p^k) d) : group (ungroup y) = y := by
  funext j
  rw [group,ungroup,pack_unpack,index_unindex]

theorem ungroup_group (x : Word p (k*d)) : ungroup (group x) = x := by
  simp only [ungroup,group,unindex_index,unpack_pack]

end MSSC.Kron
