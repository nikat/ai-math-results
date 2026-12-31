import MSSC.PackReported

/-! Split a mask into its low and high address fields. The sum over
a concatenated binary cube factors without a division by its size. -/
namespace MSSC.Edition2.Binary
open Mask RAM.Flow.Butterfly

def join {n : Nat} (u : Addr n) : {m : Nat} → Addr m → Addr (n+m)
  | 0,.nil => u
  | _+1,.cons b v => .cons b (join u v)

theorem join_offset {n m : Nat} (u : Addr n) (v : Addr m) :
    offset (join u v) = offset u + 2^n*offset v := by
  induction v with
  | nil => simp [join,offset]
  | cons b v ih =>
    cases b <;> simp only [join,offset,ih]
    rw [Nat.mul_add,←Nat.pow_add]
    omega

theorem sum_join (n m : Nat) (f : Addr (n+m) → Int) :
    addressSum (n+m) f = addressSum m (fun v => addressSum n fun u => f (join u v)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change addressSum (n+m+1) f = _
    rw [addressSum,addressSum,ih,ih]
    rfl

def low (n m : Nat) (a : Addr (n+m)) := unravel n (offset a % 2^n)
def high (n m : Nat) (a : Addr (n+m)) := unravel m (offset a / 2^n)

theorem low_join {n m : Nat} (u : Addr n) (v : Addr m) : low n m (join u v) = u := by
  rw [low,join_offset,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (offset_lt u),unravel_offset]

theorem high_join {n m : Nat} (u : Addr n) (v : Addr m) : high n m (join u v) = v := by
  rw [high,join_offset,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (offset_lt u),Nat.zero_add,unravel_offset]

theorem loose_high {n m k : Nat} (lt : k < 2^(n+m)) : k/2^n < 2^m := by
  rw [Nat.pow_add,Nat.mul_comm] at lt
  exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr lt

theorem join_parts {n m : Nat} (a : Addr (n+m)) :
    join (low n m a) (high n m a) = a := by
  apply ix_injective
  apply Fin.ext
  simp only [ix,join_offset,low,high,offset_unravel (Nat.mod_lt _ (Nat.two_pow_pos _)),
    offset_unravel (loose_high (offset_lt a)),Nat.mod_add_div]

theorem sum_product (n m : Nat) (f : Addr n → Int) (g : Addr m → Int) :
    addressSum (n+m) (fun a => f (low n m a)*g (high n m a)) =
      addressSum n f * addressSum m g := by
  rw [sum_join]
  simp only [low_join,high_join,Suffix.sum_right,Suffix.sum_left]

def Metric.pair {n m : Nat} (a : Metric n) (b : Metric m) : Metric (n+m) where
  f := fun z => a.f (low n m z)*b.f (high n m z)
  nonneg := fun _ => Int.mul_nonneg (a.nonneg _) (b.nonneg _)
  pos := by rw [sum_product]; exact Int.mul_pos a.pos b.pos

theorem Metric.total_pair {n m : Nat} (a : Metric n) (b : Metric m) :
    (a.pair b).total = a.total*b.total :=
  sum_product n m a.f b.f

end MSSC.Edition2.Binary
