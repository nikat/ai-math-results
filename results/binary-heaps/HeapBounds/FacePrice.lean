import HeapBounds.FaceData

namespace HeapBounds.Truncation.Concrete.Count.Serial.Edge.Face
open Boundary TermCheck.PrefixData
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option Elab.async false

open Roll

def one : ℤ := 2*Small.scale

def combine (b : Bool) (x y : Pay → ℤ) : Vec :=
  let h := x .zero + y .zero
  let tx := x .vacancy + 13020 + x .g0 + y .zero
  let ty := y .vacancy + 13020 + y .g0 + x .zero
  if b then
    ⟨one, 2*h, 2*h + 2*one + x .inc1 + y .inc1,
      2*h + 3*one + x .inc2 + y .inc2, one + tx + ty⟩
  else
    ⟨one, 2*h, 2*(h + x .inc1) + one,
      2*(h + x .inc2) + 2*one, 2*tx⟩

def look (b : Bool) (x y : X) : Option Vec :=
  if Small.index x < 240 ∧ Small.index y < 240 then
    some (combine b (Small.data (Small.index x)) (Small.data (Small.index y)))
  else none

theorem last_dir (x y : X) :
    terminal 0 (d x y) = vacancy x + 1/31 + Gk 0 x + H 0 y := by
  have a := Recover.last_zero 0 (d x y)
  rw [advance,advance,fee_dir,vacancy_eq,advance_d,read_seed] at a
  simp only [Roll.inc,sub_self,mul_zero,add_zero] at a
  rw [a]
  ring

theorem last_both (x y : X) :
    terminal 0 (u x y) = 1 + ((vacancy x + 1/31 + Gk 0 x + H 0 y) +
      (vacancy y + 1/31 + Gk 0 y + H 0 x))/2 := by
  have a := Recover.last_zero 0 (u x y)
  rw [advance,advance,fee_both,advance_eq] at a
  change terminal 0 _ = _ + Prob.half.combine
    (direct31 (read 0) 0 x y) (direct31 (read 0) 0 y x) at a
  rw [a,read_seed,read_seed]
  norm_num [Roll.inc,Prob.combine,Prob.half,Prob.reciprocal]
  ring

theorem cell (x : X) (hx : Small.index x < 240) (z : Pay) :
    (Small.data (Small.index x) z : ℝ) = 403620 * pay z x := by
  have h := Small.correct _ hx z
  rw [Small.inverse x hx] at h
  norm_num [Small.scale] at h
  exact h

theorem look_ok (b : Bool) (x y : X) (z : Col) {v : Vec} (e : look b x y = some v) :
    (get v z : ℝ) = one * value (tag z) (if b then u x y else d x y) := by
  unfold look at e
  split at e
  · rename_i h
    cases e
    have hu : read 0 (u x y) = H 0 x + H 0 y := rfl
    cases b <;> cases z <;>
      simp only [get,combine,tag,value,Bool.false_eq_true,ite_false,ite_true,
        Int.cast_add,Int.cast_mul,Int.cast_ofNat,cell x h.1,cell y h.2,
        pay,last_dir,last_both,hu,read_both,read_dir,Roll.inc,one,Small.scale]
    all_goals norm_num
    all_goals ring
  · contradiction

end
end HeapBounds.Truncation.Concrete.Count.Serial.Edge.Face
