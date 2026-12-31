import MSSC.PackSparseRead
import MSSC.PackSheetTrue

/-! Low-first rank of an array of fixed-alphabet letters. One
coordinate is read by a quotient regardless of the number of
letters. The tensor index retains its original high-first order. -/
namespace MSSC.Edition2.Little
open Kron

variable {p q n : Nat}

def code (x : Word p n) : Fin (p^n) := index (fun i => x i.rev)
def digits (x : Fin (p^n)) : Word p n := fun i => unindex x i.rev

theorem code_digits (x : Fin (p^n)) : code (digits x) = x := by
  simp only [code,digits,Fin.rev_rev,index_unindex]

theorem digits_code (x : Word p n) : digits (code x) = x := by
  funext j
  simp only [code,digits,unindex_index,Fin.rev_rev]

theorem step (x : Word p (n+1)) :
    (code x).val = p*(code fun j : Fin n => x j.succ).val+(x 0).val := by
  rw [code,Sparse.next]
  simp only [Fin.rev_castSucc,Fin.rev_last]
  rfl

theorem get (x : Word p n) (j : Fin n) :
    (code x).val/p^j.val%p = (x j).val := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [step]
    have h : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) (x 0).isLt
    cases j using Fin.cases with
    | zero => rw [Fin.val_zero,Nat.pow_zero,Nat.div_one,Nat.mul_add_mod,Nat.mod_eq_of_lt (x 0).isLt]
    | succ j =>
      rw [Fin.val_succ,Nat.pow_succ',← Nat.div_div_eq_div_mul,Nat.mul_add_div h,
        Nat.div_eq_of_lt (x 0).isLt,Nat.add_zero]
      exact ih _ _

theorem digit (x : Fin (p^n)) (j : Fin n) :
    (digits x j).val = x.val/p^j.val%p := by
  rw [← get,code_digits]

def binary (b : Nat) (x : Word (2^b) n) := (code x).val
def field (b z : Nat) (j : Fin n) : Index b :=
  ⟨Binary.part b z j.val,Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem small (b : Nat) (x : Word (2^b) n) : binary b x < 2^(b*n) := by
  rw [Nat.pow_mul]; exact (code x).isLt

theorem field_binary (b : Nat) (x : Word (2^b) n) : field (n:=n) b (binary b x) = x := by
  funext j
  apply Fin.ext
  unfold field Binary.part binary
  simp only [Nat.pow_mul,get]

theorem binary_field (b : Nat) {z : Nat} (h : z < 2^(b*n)) :
    binary (n:=n) b (field b z) = z := by
  let x : Fin ((2^b)^n) := ⟨z,by rwa [← Nat.pow_mul]⟩
  have e : field (n:=n) b z = digits x := by
    funext j
    apply Fin.ext
    simp only [field,Binary.part,digit,x,Nat.pow_mul]
  rw [e,binary,code_digits]

theorem field_xor (b z w : Nat) (j : Fin n) :
    (field b (z ^^^ w) j).val = (field b z j).val ^^^ (field b w j).val := by
  simp only [field,Binary.part,Nat.xor_div_two_pow,Nat.xor_mod_two_pow]

def addr (b z : Nat) (j : Fin n) := unravel b (field b z j).val

theorem addr_xor (b z w : Nat) (j : Fin n) :
    addr b (z ^^^ w) j = Mask.translate (addr b z j) (addr b w j) := by
  unfold addr
  rw [← unravel_offset (Mask.translate ..),xor_offset,offset_unravel (field _ _ _).isLt,
    offset_unravel (field _ _ _).isLt,field_xor]

end MSSC.Edition2.Little
