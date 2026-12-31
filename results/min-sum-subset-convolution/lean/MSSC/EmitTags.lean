import MSSC.EmitCounts
import MSSC.MomentRecords

/-! Three scalar channels recover the two useful coefficients, even when
the original output is a donor or a right input. The weight attached to
that axis is arbitrary. The pointwise identities apply to moving terms as
well, using the actual shifted donor. -/
namespace MSSC.RAM.Flow.EmitK
open Covering Mixed MomentK

variable {n : Nat}

private theorem perm_prod {xs ys : List Int} (p : xs.Perm ys) : xs.prod = ys.prod := by
  induction p with
  | nil => rfl
  | cons i _ ih => rw [List.prod_cons,List.prod_cons,ih]
  | swap => simp only [List.prod_cons]; ac_rfl
  | trans _ _ ih jh => exact ih.trans jh

private theorem prod_inv (r : Roles) (v : Tint → Int) :
    v (r.inv 0) * v (r.inv 1) * v (r.inv 2) = v 0 * v 1 * v 2 := by
  have p := perm_prod (r.reverse.perm.map v)
  simpa only [Roles.reverse,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    Int.mul_one,Int.mul_assoc] using p

def axis (L R T : Index n) : Tint → Index n
  | 0 => L
  | 1 => R
  | 2 => complement T

def destination (r : Roles) (L R T : Index n) :=
  complement (axis L R T (r.tof 2))

theorem destination_cases (r : Roles) (L R T : Index n) :
    destination r L R T = if r.tof 2 = 0 then complement L
      else if r.tof 2 = 1 then complement R else T := by
  have : ∀ j : Tint, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases this (r.tof 2) with h | h | h <;> simp [destination,h,axis,complement_complement]

theorem destination_eq (r : Roles) {x : Cut n} (hx : Legal x) :
    let y := roleCut r x
    destination r y.2 (other y.1 y.2) y.1 = x.1 := by
  have eq : axis (roleCut r x).2 (other (roleCut r x).1 (roleCut r x).2) (roleCut r x).1 =
      classMask (encode (roleCut r x)) := by
    funext j
    have : ∀ t : Tint, t = 0 ∨ t = 1 ∨ t = 2 := by decide
    rcases this j with rfl|rfl|rfl
    · exact (classMask_zero (roleCut_legal ..)).symm
    · exact (classMask_one (roleCut_legal ..)).symm
    · exact (classMask_two (roleCut_legal ..)).symm
  dsimp only [destination]
  rw [eq,roleCut_output r hx]

variable (β k : Nat) (f g : Table n) (r : Roles) (w : Table n) (e d b : Nat)

def factor : Tint → Table n
  | 0 => fun x => if Refine.bit β k f x = (e : Int) then 1 else 0
  | 1 => fun x => if Refine.bit β k g x = (d : Int) then 1 else 0
  | 2 => fun x => w (complement x)

def channel : Payload n := fun L R T =>
  factor β k f g w e d (r.inv 0) L *
  factor β k f g w e d (r.inv 1) R *
  factor β k f g w e d (r.inv 2) (complement T)

theorem channel_eq (L R T : Index n) :
    channel β k f g r w e d L R T =
      (if Refine.bit β k f (axis L R T (r.tof 0)) = (e : Int) then 1 else 0) *
      (if Refine.bit β k g (axis L R T (r.tof 1)) = (d : Int) then 1 else 0) *
      w (destination r L R T) := by
  have h := prod_inv r (fun j => factor β k f g w e d j (axis L R T (r.tof j)))
  simp only [r.right] at h
  exact h

theorem channel_linear (L R T : Index n) :
    channel β k f g r w e d L R T =
      channel β k f g r (fun _ => 1) e d L R T * w (destination r L R T) := by
  rw [channel_eq,channel_eq,Int.mul_one]

def tagPayload : Payload n := fun L R T =>
  if roleTags β f g k r L R T = (b : Int) then w (destination r L R T) else 0

theorem tagPayload_eq {x : Cut n} (hx : Legal x) :
    let y := roleCut r x
    tagPayload β k f g r w b y.2 (other y.1 y.2) y.1 =
      if tags β f g k x.1 x.2 = (b : Int) then w x.1 else 0 := by
  dsimp only [tagPayload]
  rw [roleTags_eq β f g k r hx,destination_eq r hx]

def select (b : Nat) (zero first second : Int) :=
  if b = 0 then zero else first+second

private theorem split_bits (x y v : Int) (hx : IsDigit x) (hy : IsDigit y) (hb : b < 2) :
    (if x+y = (b : Int) then v else 0) =
      select b
        ((if x = 0 then 1 else 0)*(if y = 0 then 1 else 0)*v)
        ((if x = 1 then 1 else 0)*(if y = 0 then 1 else 0)*v)
        ((if x = 0 then 1 else 0)*(if y = 1 then 1 else 0)*v) := by
  unfold IsDigit at *
  rcases (show x = 0 ∨ x = 1 by omega) with rfl|rfl <;>
    rcases (show y = 0 ∨ y = 1 by omega) with rfl|rfl <;>
    rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl <;>
    simp [select]

theorem channels (L R T : Index n) (hb : b < 2) :
    tagPayload β k f g r w b L R T = select b
      (channel β k f g r w 0 0 L R T)
      (channel β k f g r w 1 0 L R T)
      (channel β k f g r w 0 1 L R T) := by
  have h := r.sum_inv (fun j => roleBit β f g k j (axis L R T (r.tof j)))
  simp only [r.right] at h
  change roleTags β f g k r L R T = Refine.bit β k f (axis L R T (r.tof 0)) +
    Refine.bit β k g (axis L R T (r.tof 1)) + 0 at h
  rw [tagPayload,h,Int.add_zero,channel_eq,channel_eq,channel_eq]
  simpa only [Int.natCast_zero,Int.natCast_one] using split_bits b _ _ (w (destination r L R T))
    (Refine.bit_bound β k f (axis L R T (r.tof 0))) (Refine.bit_bound β k g (axis L R T (r.tof 1))) hb

def indicator (j : Index n) : Table n := fun x => if x = j then 1 else 0

theorem tagPayload_indicator {x : Cut n} (hx : Legal x) (j : Index n) :
    let y := roleCut r x
    tagPayload β k f g r (indicator j) b y.2 (other y.1 y.2) y.1 =
      if x.1 = j ∧ tags β f g k j x.2 = (b : Int) then 1 else 0 := by
  dsimp only
  rw [tagPayload_eq β k f g r (indicator j) b hx,indicator]
  by_cases h : x.1 = j
  · simp [h]
  · simp [h]

end MSSC.RAM.Flow.EmitK
