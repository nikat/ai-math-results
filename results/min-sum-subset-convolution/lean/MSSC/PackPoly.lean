import MSSC.FlowMono
import MSSC.FlowStep
import MSSC.KronWidth

/-! Polynomial bounds for finite programs. The size parameter is
an integer. The degree is independent of the instance. -/
namespace MSSC.Edition2
open RAM RAM.Flow

variable {I J : Type} {N a b : I → Nat}

def Poly (N a : I → Nat) : Prop := ∃ d : Nat, ∀ x, a x ≤ (N x+2)^d

theorem Poly.le (h : Poly N a) (le : ∀ x, b x ≤ a x) : Poly N b := by
  obtain ⟨d,cap⟩ := h
  exact ⟨d, fun x => Nat.le_trans (le x) (cap x)⟩

theorem Poly.const (N : I → Nat) (k : Nat) : Poly N (fun _ => k) := by
  refine ⟨k, fun x => Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) ?_⟩
  exact Nat.pow_le_pow_left (by omega) _

theorem Poly.size (N : I → Nat) : Poly N N := ⟨1, fun x => by simp⟩

theorem Poly.pre (h : Poly N a) (f : J → I) :
    Poly (fun y => N (f y)) (fun y => a (f y)) := by
  obtain ⟨d,cap⟩ := h
  exact ⟨d, fun y => cap (f y)⟩

theorem Poly.add (ha : Poly N a) (hb : Poly N b) : Poly N (fun x => a x + b x) := by
  obtain ⟨u,cu⟩ := ha
  obtain ⟨v,cv⟩ := hb
  refine ⟨u+v+1, fun x => ?_⟩
  have la := Nat.le_trans (cu x) (Nat.pow_le_pow_right (by omega) (Nat.le_add_right u v))
  have lb := Nat.le_trans (cv x) (Nat.pow_le_pow_right (by omega) (Nat.le_add_left v u))
  dsimp
  rw [Nat.pow_succ]
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (by omega : 2 ≤ N x+2))
  omega

theorem Poly.mul (ha : Poly N a) (hb : Poly N b) : Poly N (fun x => a x * b x) := by
  obtain ⟨u,cu⟩ := ha
  obtain ⟨v,cv⟩ := hb
  exact ⟨u+v, fun x => by rw [Nat.pow_add]; exact Nat.mul_le_mul (cu x) (cv x)⟩

theorem Poly.pow (ha : Poly N a) (d : Nat) : Poly N (fun x => (a x)^d) := by
  obtain ⟨u,cu⟩ := ha
  exact ⟨u*d, fun x => by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (cu x) _⟩

def word (x : Int) := x.natAbs.log2+2

def Short (N : I → Nat) (v : I → Int) : Prop := Poly N (fun x => word (v x))

theorem short_of_power {v : I → Int} (ha : Poly N a) (small : ∀ x, (v x).natAbs ≤ 2^(a x)) :
    Short N v :=
  (ha.add (Poly.const N 2)).le fun x => Kron.width_of_pow (small x)

theorem size_of_data {W : Nat} {x : Int} (h : Data W x) : x.natAbs ≤ 2^W :=
  Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self)
    (Nat.pow_le_pow_right (by decide) (by unfold Data at h; omega))

theorem binary_data {W V : Nat} {x y : Int} (op : Bin) (hx : Data W x) (hy : Data V y) :
    Data (W+V+3) (op.apply x y) := by
  have xx := size_of_data hx
  have yy := size_of_data hy
  have x' := Nat.le_trans xx
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right W V))
  have y' := Nat.le_trans yy
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left V W))
  suffices bound : (op.apply x y).natAbs ≤ 2^(W+V+1) from Kron.width_of_pow bound
  rw [Nat.pow_succ]
  cases op with
  | add => exact Nat.le_trans (Int.natAbs_add_le ..) (by omega)
  | sub => exact Nat.le_trans (Int.natAbs_sub_le ..) (by omega)
  | mul =>
    simp only [Bin.apply, Int.natAbs_mul, Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul xx yy) (by omega)
  | div => exact Nat.le_trans (Int.natAbs_ediv_le_natAbs ..) (by omega)

theorem Short.binary {v w : I → Int} (a : Short N v) (op : Bin) (b : Short N w) :
    Short N (fun x => op.apply (v x) (w x)) :=
  ((Poly.add a b).add (Poly.const N 3)).le fun _ =>
    binary_data op (Nat.le_refl _) (Nat.le_refl _)

theorem reg_room {W h b j : Nat} (fit : b+2 ≤ W) (inRange : j < b) :
    Addr (b+h) W j :=
  ⟨by omega,by have := Nat.log2_le_self (n:=j); omega⟩

end MSSC.Edition2
