import MSSC.FlowStep
import MSSC.KronCubeBound

/-! Contiguous RAM layout of a suffix cube. The leading address bit
selects the lower or upper half. The remaining bits index that half. -/
namespace MSSC.RAM.Flow.Butterfly
open Suffix
variable {n : Nat}

def offset : {n : Nat} → Mask.Addr n → Nat
  | 0,.nil => 0
  | _+1,.cons false a => offset a
  | n+1,.cons true a => 2^n + offset a

theorem offset_lt (a : Mask.Addr n) : offset a < 2^n := by
  induction a with
  | nil => exact Nat.zero_lt_one
  | cons b a ih =>
    rw [Nat.pow_succ]
    cases b <;> rw [offset] <;> omega

theorem offset_surj {i : Nat} (hi : i < 2^n) : ∃ a : Mask.Addr n, offset a = i := by
  induction n generalizing i with
  | zero =>
    rw [Nat.pow_zero] at hi
    exact ⟨.nil,by rw [offset]; omega⟩
  | succ n ih =>
    rw [Nat.pow_succ] at hi
    by_cases low : i < 2^n
    · obtain ⟨a,ha⟩ := ih low
      exact ⟨.cons false a,ha⟩
    · obtain ⟨a,ha⟩ := ih (by omega : i-2^n < 2^n)
      exact ⟨.cons true a,by rw [offset,ha]; omega⟩

def Holds (m : Mem) (ptr : Nat) (x : Cube n) : Prop :=
  ∀ a : Mask.Addr n, m (ptr+offset a) = x.atMask a

theorem Holds.fork {m : Mem} {ptr : Nat} {l h : Cube n} :
    Holds m ptr (.fork l h) ↔ Holds m ptr l ∧ Holds m (ptr+2^n) h := by
  constructor
  · intro hx
    refine ⟨fun a => hx (.cons false a),?_⟩
    intro a
    rw [Nat.add_assoc]
    exact hx (.cons true a)
  · rintro ⟨hl,hh⟩ a
    cases a with
    | cons b a =>
      cases b with
      | false => exact hl a
      | true =>
        rw [offset,← Nat.add_assoc]
        exact hh a

theorem Holds.frame {m t : Mem} {ptr : Nat} {x : Cube n} (hx : Holds m ptr x)
    (same : ∀ j, ptr ≤ j → j < ptr+2^n → t j = m j) : Holds t ptr x := by
  intro a
  rw [same _ (Nat.le_add_right _ _) (Nat.add_lt_add_left (offset_lt a) _),hx a]

theorem Holds.zip {x y : Cube n} {lo hi : Nat} {m t : Mem}
    (b : Bin) (hx : Holds m hi x) (hy : Holds m lo y)
    (out : ∀ i, i < 2^n → t (hi+i) = b.apply (m (hi+i)) (m (lo+i))) :
    Holds t hi (Cube.zip b.apply x y) := by
  intro a
  rw [out _ (offset_lt a),hx a,hy a,Cube.atMask_zip]

end MSSC.RAM.Flow.Butterfly
