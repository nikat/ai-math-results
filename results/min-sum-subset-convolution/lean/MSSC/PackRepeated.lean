import MSSC.PackSplitMask

/-! The metric of b equal alphabet blocks is a product of b
lookups. Repeated multiplication adds at most b times the bit
length of the one-block total. -/
namespace MSSC.Edition2.Binary
open Mask RAM.Flow.Butterfly

def Metric.unit : Metric 0 := ⟨fun _ => 1,fun _ => by decide,by decide⟩

def Metric.repeated {w : Nat} (s : Metric w) : (b : Nat) → Metric (w*b)
  | 0 => unit
  | b+1 => (repeated s b).pair s

theorem Metric.total_repeated {w : Nat} (s : Metric w) (b : Nat) :
    (s.repeated b).total = s.total^b := by
  induction b with
  | zero => rw [Int.pow_zero]; rfl
  | succ b ih => rw [repeated,total_pair,ih,Int.pow_succ]

def Metric.eval {w : Nat} (s : Metric w) (e : Nat) : Nat → Int
  | 0 => 1
  | b+1 => eval s e b * s.f (unravel w (part w e b))

theorem Metric.eval_eq {w : Nat} (s : Metric w) (e b : Nat) :
    (s.repeated b).f (unravel (w*b) (e%2^(w*b))) = s.eval e b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [repeated,eval,Metric.pair]
    dsimp only [low,high]
    have eq : offset (unravel (w*b+w) (e%2^(w*b+w))) = e%2^(w*b+w) :=
      offset_unravel (Nat.mod_lt _ (Nat.two_pow_pos _))
    change (s.repeated b).f (unravel (w*b) (offset (unravel (w*b+w) (e%2^(w*b+w)))%2^(w*b))) *
      s.f (unravel w (offset (unravel (w*b+w) (e%2^(w*b+w)))/2^(w*b))) = _
    rw [eq,Nat.pow_add,Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self,ih]
    rfl

theorem translate_right {w : Nat} (a : Addr w) : translate a (zeroAddr w) = a := by
  induction a with
  | nil => rfl
  | cons b a ih => cases b <;> simp [translate,zeroAddr,addBit,ih]

theorem Metric.bound {w : Nat} (s : Metric w) (a : Addr w) : (s.f a).natAbs ≤ s.total.natAbs := by
  have pos := s.nonneg a
  have h := sum_pos w (fun x => s.f (translate a x)) (fun _ => s.nonneg _)
  rw [addressSum_translate,translate_right] at h
  unfold total
  omega

theorem Metric.eval_small {w : Nat} (s : Metric w) (e b : Nat) :
    (s.eval e b).natAbs ≤ 2^(word s.total * b) := by
  rw [← eval_eq]
  have h := (s.repeated b).bound (unravel (w*b) (e%2^(w*b)))
  rw [total_repeated,Int.natAbs_pow] at h
  rw [Nat.pow_mul 2 (word s.total) b]
  exact Nat.le_trans h (Nat.pow_le_pow_left (size_of_data (x:=s.total) (Nat.le_refl _)) _)

end MSSC.Edition2.Binary
