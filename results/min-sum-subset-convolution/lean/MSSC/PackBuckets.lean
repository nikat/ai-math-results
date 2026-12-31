import MSSC.PackIncrementAdd

/-! A sorted right dictionary with original ranks as payloads.
Every lookup returns the exact increasing list of right positions
having the requested key. -/
namespace MSSC.Edition2.Sort

structure Buckets where
  n : Nat
  width : Nat
  key : Fin n → Nat
  small : ∀ i, key i < 2^width

namespace Buckets
variable (b : Buckets)

def payload := b.n.log2+1
def stride := 2^b.payload
def record (i : Fin b.n) := i.val+b.stride*b.key i
def xs := List.ofFn b.record
def group (k : Nat) := (List.finRange b.n).filter fun i => b.key i == k

theorem length : b.xs.length = b.n := List.length_ofFn

theorem fits (i : Fin b.n) : i.val < b.stride := Nat.lt_trans i.isLt Nat.lt_log2_self

theorem high (i : Fin b.n) : b.record i/2^b.payload = b.key i := by
  rw [record,stride,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (show i.val < 2^b.payload from b.fits i),Nat.zero_add]

theorem low (i : Fin b.n) : b.record i%2^b.payload = i.val := by
  rw [record,stride,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show i.val < 2^b.payload from b.fits i)]

theorem bound (x : Nat) (hx : x ∈ b.xs) : x < 2^(b.payload+b.width) := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  have a := Nat.mul_le_mul_left b.stride (b.small i)
  rw [Nat.mul_succ] at a
  have e := b.fits i
  rw [Nat.pow_add]
  change i.val+b.stride*b.key i < b.stride*2^b.width
  omega

theorem filter (k : Nat) : lookup b.xs k b.payload = (b.group k).map Fin.val := by
  rw [lookup,xs,Dense.of_fn,List.filter_map,List.map_map]
  simp only [Function.comp_def,high,low,group]

theorem lookup_order (k u : Nat) {ys : List Nat} (ok : ys.Pairwise (· ≤ ·)) :
    (lookup ys k u).Pairwise (· ≤ ·) := by
  rw [lookup,List.pairwise_map]
  apply (ok.filter _).imp_of_mem
  intro x y hx hy le
  have a := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have e := beq_iff_eq.mp (List.mem_filter.mp hy).2
  have r := Nat.mod_add_div x (2^u)
  have s := Nat.mod_add_div y (2^u)
  rw [a] at r
  rw [e] at s
  omega

theorem query {ys : List Nat} (ps : b.xs.Perm ys) (ok : ys.Pairwise (· ≤ ·)) (k : Nat) :
    lookup ys k b.payload = (b.group k).map Fin.val := by
  have t := (lookup_perm ps k b.payload).symm
  rw [b.filter] at t
  refine t.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm) (lookup_order k _ ok) ?_
  rw [List.pairwise_map]
  exact ((List.pairwise_lt_finRange b.n).filter _).imp fun h => Nat.le_of_lt h

end Buckets
end MSSC.Edition2.Sort
