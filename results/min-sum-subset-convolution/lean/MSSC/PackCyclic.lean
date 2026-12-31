import MSSC.PackWeight
import MSSC.Families

/-! Elementary sums for a family of rectangular arrays. Each row has
its own cyclic shift. A fixed height gives polynomially many seeds. -/
namespace MSSC.Edition2.Rows
open Covering

theorem sum_map (f : Nat → Nat) (n : Nat) :
    nsum f n = ((List.range n).map f).sum := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ,nsum,ih]

theorem sum_add (f g : Nat → Nat) (n : Nat) :
    nsum (fun i => f i + g i) n = nsum f n + nsum g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [nsum,ih,nsum,nsum]; omega

theorem sum_const (k n : Nat) : nsum (fun _ => k) n = n*k := by
  induction n with
  | zero => simp [nsum]
  | succ n ih => rw [nsum,ih,Nat.succ_mul]

theorem sum_mul (f : Nat → Nat) (n k : Nat) :
    nsum (fun i => k*f i) n = k * nsum f n := by
  induction n with
  | zero => simp [nsum]
  | succ n ih => rw [nsum,ih,nsum,Nat.mul_add]

theorem mul_sum (f : Nat → Nat) (n k : Nat) :
    nsum (fun i => f i*k) n = nsum f n * k := by
  induction n with
  | zero => simp [nsum]
  | succ n ih => rw [nsum,ih,nsum,Nat.add_mul]

theorem sum_mono {f g : Nat → Nat} {n : Nat} (le : ∀ j, j<n → f j ≤ g j) :
    nsum f n ≤ nsum g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [nsum, nsum]
    exact Nat.add_le_add (ih (fun j lt => le j (by omega))) (le n (by omega))

theorem sum_swap (f : Nat → Nat → Nat) (m n : Nat) :
    nsum (fun i => nsum (f i) n) m =
      nsum (fun j => nsum (fun i => f i j) m) n := by
  induction m with
  | zero => simp [nsum,sum_const]
  | succ m ih => rw [nsum,ih]; simp only [nsum,sum_add]

theorem sum_split (f : Nat → Nat) (m n : Nat) :
    nsum f (m+n) = nsum f m + nsum (fun i => f (m+i)) n := by
  simp only [sum_map,List.range_add,List.map_append,List.map_map,List.sum_append]
  rfl

theorem sum_shift (f : Nat → Nat) {s q : Nat} (lt : s < q) :
    nsum (fun j => f ((j+s)%q)) q = nsum f q := by
  have a : nsum (fun j => f ((j+s)%q)) (q-s) = nsum (fun j => f (s+j)) (q-s) :=
    nsum_congr fun j h => by rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm]
  have b : nsum (fun j => f ((q-s+j+s)%q)) s = nsum f s :=
    nsum_congr fun j h => by
      rw [show q-s+j+s=j+q by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have l := sum_split (fun j => f ((j+s)%q)) (q-s) s
  have r := sum_split f s (q-s)
  rw [Nat.sub_add_cancel (by omega),a,b] at l
  rw [Nat.add_sub_of_le (by omega)] at r
  rw [l,r,Nat.add_comm]

theorem exists_mean {q : Nat} (pos : 0 < q) (f : Nat → Nat) :
    ∃ s < q, q * f s ≤ nsum f q := by
  apply Classical.byContradiction
  intro bad
  have h : nsum (fun _ => nsum f q+1) q ≤ nsum (fun s => q*f s) q :=
    sum_mono fun s lt => Nat.lt_of_not_ge fun le => bad ⟨s,lt,le⟩
  rw [sum_const,sum_mul,Nat.mul_add,Nat.mul_one] at h
  omega

def colour (f : Tint → Nat) := f 0 + f 1 + f 2

theorem colour_add (f g : Tint → Nat) :
    colour (fun c => f c + g c) = colour f + colour g := by simp only [colour]; omega

theorem colour_mul (f : Tint → Nat) (k : Nat) :
    colour (fun c => k * f c) = k * colour f := by simp only [colour,Nat.mul_add]

theorem sum_colour (f : Nat → Tint → Nat) (q : Nat) :
    nsum (fun j => colour (f j)) q = colour (fun c => nsum (fun j => f j c) q) := by
  simp only [colour,sum_add]

def unit (a c : Tint) := if a=c then 1 else 0

theorem unit_one (a : Tint) : colour (unit a) = 1 := by
  have h : a=0 ∨ a=1 ∨ a=2 := by unfold Tint at *; omega
  rcases h with rfl|rfl|rfl <;> decide

theorem unit_sq (a c : Tint) : unit a c ^ 2 = unit a c := by
  unfold unit; split <;> decide

theorem count_sum {α : Type} [BEq α] [LawfulBEq α] (f : Nat → α) (n : Nat) (c : α) :
    ((List.range n).map f).count c = nsum (fun i => if f i == c then 1 else 0) n := by
  induction n with
  | zero => simp [nsum]
  | succ n ih => simp [List.range_succ,nsum,ih,List.count_cons]

end MSSC.Edition2.Rows
