import MSSC.PackDenseFrame

/-! A row batch of an actual mixed task. Input indices run over
representatives, all addresses, whole letters and a fixed ordinary
layer. Invalid outer donor sizes are suppressed by zero weight. -/
namespace MSSC.Edition2.Dense
open Block Masks Kron Covering.Quota Combinations MSSC.Edition2.Suffix

variable {m d r : Nat} {p : Sheet m d r}

structure Parcel (p : Sheet m d r) where
  v : Pattern p
  bits : Nat
  base : p.L.R = 2^bits
  j : Nat
  size : j < 2^v.z.n
  quota : ones v.z.n j = v.z.j
  start : Nat
  inside : start < (v.frame j).chunks (v.b*bits)

namespace Parcel
variable (w : Parcel p)

def q := w.v.frame w.j
def u := w.v.b*w.bits
def live := w.q.live w.u
def height := w.q.height
def global (i : Nat) := w.q.global w.u w.start i

theorem row_range {i : Nat} (hi : i < w.live) : w.global i < 2^w.height :=
  w.q.global_lt w.u w.inside hi

theorem available : w.live ≤ p.L.R^w.v.b := by
  rw [w.base,← Nat.pow_mul,Nat.mul_comm]
  exact w.q.live_le _

def row (i : Fin w.live) : p.Rows w.v.b := Little.digits ⟨i.val,Nat.lt_of_lt_of_le i.isLt w.available⟩

theorem row_eq (i j : Fin w.live) : w.row i = w.row j ↔ i = j := by
  constructor
  · intro e
    have h := congrArg Little.code e
    simp only [row,Little.code_digits] at h
    have q := congrArg Fin.val h
    exact Fin.ext q
  · exact fun e => congrArg w.row e

def donor (i : Nat) (a : Nat) :=
  scatter w.v.z.n (Suffix.flip w.v.z.n w.j) (w.q.donor (w.global i) a)

theorem donor_lt (i a : Nat) : w.donor i a < 2^w.v.z.n := scatter_lt ..

abbrev xLen := w.live * 2^w.v.t * p.L.xs.length^w.v.b * ways w.v.D w.v.X
abbrev yLen := p.L.ys.length^w.v.b * ways w.v.D w.v.Y
abbrev Left := Fin w.xLen
abbrev Right := Fin w.yLen

def l (s : w.Left) := leftFin (leftFin (leftFin s))
def a (s : w.Left) := (rightFin (leftFin (leftFin s))).val
def x (s : w.Left) : p.Entries w.v.b := Little.digits (rightFin (leftFin s))
def y (s : w.Right) : p.Values w.v.b := Little.digits (leftFin s)
def E (s : w.Left) := w.donor (w.l s).val (w.a s)
def U (s : w.Left) := unrank w.v.D w.v.X (rightFin s).val
def V (s : w.Right) := unrank w.v.D w.v.Y (rightFin s).val
def A (s : w.Left) := w.v.first (w.E s) (w.U s) (w.x s)
def B (s : w.Right) := w.v.second w.j (w.V s) (w.y s)

def atX (s : w.Left) := p.xWord (w.row (w.l s)) (w.v.localCode (w.a s)) (w.x s)
def atY (s : w.Right) := p.yWord (w.y s)

theorem U_valid (s : w.Left) : w.U s < 2^w.v.D ∧ ones w.v.D (w.U s) = w.v.X :=
  ⟨unrank_lt (rightFin s).isLt,unrank_ones (rightFin s).isLt⟩

theorem V_valid (s : w.Right) : w.V s < 2^w.v.D ∧ ones w.v.D (w.V s) = w.v.Y :=
  ⟨unrank_lt (rightFin s).isLt,unrank_ones (rightFin s).isLt⟩

abbrev Feed := Nat → Int × Int

def left (f : Feed) (s : w.Left) : Record p.A w.v.b :=
  (w.atX s,w.U s,(f (w.A s)).1,
    if ones w.v.z.n (w.E s) = w.v.z.i then (f (w.A s)).2 else 0)

def right (f : Feed) (s : w.Right) : Record p.B w.v.b :=
  (w.atY s,w.V s,f (w.B s))

def xs (f : Feed) := List.ofFn (w.left f)
def ys (f : Feed) := List.ofFn (w.right f)

theorem layerX (f : Feed) : Layer (w.xs f) w.v.D w.v.X := by
  intro x h
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
  exact w.U_valid j

theorem layerY (f : Feed) : Layer (w.ys f) w.v.D w.v.Y := by
  intro y h
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
  exact w.V_valid j

end Parcel
end MSSC.Edition2.Dense
