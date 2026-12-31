import MSSC.PackWalshLetter

/-! Route every mixed output through the single input frequency
selected by its transposed mask. The scale is kept explicitly. -/
namespace MSSC.Pack.Walsh
open Covering Mask RAM.Flow RAM.Flow.LetterK Kron
variable {s r : Nat} (L : Spec s r)

def key (c : Col s r) := frequency (maskOn L c) c.2.2
def coeffA (i : Fin (2^L.t)) (x : First L) :=
  character (decode L.t i) (addr L x)
def coeffB (c : Col s r) (i : Fin L.xs.length) (y : Second L) :=
  if compatible L c i y then phase (bitsOf c.2.2) (fstBits L i) else 0
def coeffZ (c : Col s r) (z : Test L) :=
  let p := pivotOf L z
  if c.1=p.1 ∧ c.2.1=p.2.1 then phase (bitsOf c.2.2) (bitsOf p.2.2) else 0
def scale := (2:Int)^(L.h-L.q)
def scaled (x : First L) (y : Second L) (z : Test L) := scale L * L.T.tensor x y z

variable (lin : ∀ i, LinearMask (fun a => L.action a i))

include lin

theorem character_sum (x : First L) (y : Second L) (z : Test L) :
    accum L.zs (fun c =>
      coeffA L (key L c) x * coeffB L c (rightFin x) y * coeffZ L c z) =
    if compatible L (pivotOf L z) (rightFin x) y ∧ shiftOK L (pivotOf L z) x then scale L else 0 := by
  let p := pivotOf L z
  let v := fun c => phase (bitsOf c.2.2) (maskOn L c (addr L x)) *
      coeffB L c (rightFin x) y * phase (bitsOf c.2.2) (bitsOf p.2.2)
  have h := restrict_cols L p (pivot_mem L z) v
  refine Eq.trans (accum_congr (g:=fun c => if c.1=p.1 ∧ c.2.1=p.2.1 then v c else 0) ?_)
    (Eq.trans h ?_)
  · intro c _
    have a : coeffA L (key L c) x = phase (bitsOf c.2.2) (maskOn L c (addr L x)) :=
      pullback (maskOn L c) (lin c.1) c.2.2 _
    rw [a]
    unfold coeffZ
    dsimp only [v,p]
    split <;> simp
  · change _ = if compatible L p (rightFin x) y ∧ shiftOK L p x then scale L else 0
    have e : ∀ i, compatible L (p.1,p.2.1,i) (rightFin x) y = compatible L p (rightFin x) y :=
      fun _ => rfl
    have g : ∀ i, maskOn L (p.1,p.2.1,i) (addr L x) = maskOn L p (addr L x) := fun _ => rfl
    by_cases a : compatible L p (rightFin x) y
    · simp only [v,coeffB,e,g,a,true_and]
      have t := orthogonal_shift (active L p) (maskOn L p (addr L x))
        (fstBits L (rightFin x)) (bitsOf p.2.2)
      rw [active_size L p (pivot_mem L z)] at t
      exact t
    · simp [v,coeffB,e,a]

def routed (ok : ∀ i, LinearMask (fun a => L.action a i)) :
    Route (scaled L) L.R L.xs.length L.zs.length (2^L.t) where
  Key := Fin (2^L.t)
  Col := Col s r
  keys := List.finRange (2^L.t)
  cols := L.zs
  key := key L
  coverage := fun _ _ => List.mem_finRange _
  maxKeys := Nat.le_of_eq List.length_finRange
  maxCols := Nat.le_refl _
  inputRow := L.packRow
  outputRow := leftFin
  inner := rightFin
  left := coeffA L
  right := coeffB L
  out := coeffZ L
  eq := by
    intro x y z
    rw [character_sum L ok,scaled,DonorK.LocalTensor.tensor]
    have e := row_event L x y z
    grind

/-- A genuine integral decomposition for a known multiple of the
mixed letter. No scaled-plan assumption is needed. -/
theorem scaled_fits {k J A B C P : Nat}
    (pa : 0 < A) (pb : 0 < B) (pc : 0 < C) (pk : 0 < k)
    (rate : (A*B+B*C+C*A)^2 < 4*A*B*C*P)
    (rows : L.R^k ≤ 2^A) (cols : L.zs.length^k ≤ (2^L.t)^k*2^B)
    (inner : L.xs.length^k ≤ 2^C) (small : (2^L.t)^k*2^P < J^k) :
    Kron.Fits (scaled L) J := by
  obtain ⟨n,pn,g⟩ := (routed L lin).rate pa pb pc pk (Nat.two_pow_pos _) rate rows cols inner small
  obtain ⟨plan,e,le⟩ := g.toPlan
  exact ⟨n,pn,plan,e,le⟩

end MSSC.Pack.Walsh
