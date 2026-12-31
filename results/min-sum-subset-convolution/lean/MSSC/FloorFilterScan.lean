import MSSC.FloorFilterChoice
import MSSC.ExactScan

/-! Enlarge the set of trials to a square. This removes tests for primality
from the search. A trial may add a fixed score for exact sums or scale all
multiplicities by the same positive integer. -/

namespace MSSC.FloorFilter
open Select

def Inside (U : Nat) (c : Choice) : Prop := 0 < c.1 ∧ c.1 ≤ U ∧ c.2 < U

def index (U : Nat) (c : Choice) := U*c.2+c.1

def decode (U i : Nat) : Choice :=
  let a := (i-1)/U
  (i-U*a,a)

theorem index_spec {U : Nat} {c : Choice} (h : Inside U c) :
    0 < index U c ∧ index U c ≤ U*U ∧ decode U (index U c) = c := by
  rcases c with ⟨q,a⟩
  rcases h with ⟨pos,le,lt⟩
  change 0 < q at pos
  change q ≤ U at le
  change a < U at lt
  have hu : 0 < U := by omega
  have cap := Nat.mul_le_mul_left U lt
  rw [Nat.mul_succ] at cap
  have div : (U*a+q-1)/U = a := by
    rw [show U*a+q-1 = U*a+(q-1) by omega,Nat.mul_add_div hu,
      Nat.div_eq_of_lt (by omega),Nat.add_zero]
  refine ⟨show 0 < U*a+q by omega,show U*a+q ≤ U*U by omega,?_⟩
  change (U*a+q-U*((U*a+q-1)/U),(U*a+q-1)/U) = (q,a)
  rw [div,Nat.add_sub_cancel_left]

theorem decode_spec {U i : Nat} (pos : 0 < i) (le : i ≤ U*U) :
    Inside U (decode U i) ∧ index U (decode U i) = i := by
  have hu : 0 < U := Nat.pos_of_ne_zero (fun z => by simp [z] at le; omega)
  have rem := Nat.mod_add_div (i-1) U
  have bound := Nat.mod_lt (i-1) hu
  have small : (i-1)/U < U := (Nat.div_lt_iff_lt_mul hu).mpr (by omega)
  simp only [Inside,decode,index]
  omega

theorem trials_inside {B p : Nat} {c : Choice} (mem : c ∈ trials B p) :
    Inside (upper B p) c := by
  obtain ⟨hq,ha⟩ := mem_trials.mp mem
  obtain ⟨pr,_,hi⟩ := (supply B p).2.2 _ hq
  exact ⟨Nat.lt_of_lt_of_le (by decide : 0 < 2) pr.1,hi,Nat.lt_of_lt_of_le ha hi⟩

theorem positive_upper (B l : Nat) (hb : 0 < B) : 0 < upper B (radix l) := by
  obtain ⟨h,_⟩ := choose_spec B l hb [] (by simp)
  have t := trials_inside h
  exact Nat.lt_of_lt_of_le t.1 t.2.1

theorem exact_inside {U : Nat} {c : Choice} {x y z : Int} (l : Nat)
    (h : Inside U c) (e : x+y=z) : Filter.Pass (radix l) c.1 c.2 x y z := by
  have hp := positive l
  have hq := h.1
  exact Filter.noFalseNegative (by omega) (by omega) e

/-- The score seen by the worker can include the exact matches. Only a
good trial from the averaging family needs a guarantee of completion. -/
structure Scores (B l : Nat) (xs : List Event) (f : Choice → Option Nat) : Prop where
  complete : ∀ c ∈ trials B (radix l), radix l * score (radix l) xs c ≤ 6 * total xs →
    ∃ y, f c = some y
  respects : ∀ a b u v, Inside (upper B (radix l)) a → Inside (upper B (radix l)) b →
    f a = some u → f b = some v → u ≤ v →
    score (radix l) xs a ≤ score (radix l) xs b

theorem affine (B l offset scale : Nat) (h : 0 < scale) (xs : List Event) :
    Scores B l xs (fun c => some (offset + scale * score (radix l) xs c)) := by
  constructor
  · exact fun _ _ _ => ⟨_,rfl⟩
  · intro a b u v _ _ hu hv lt
    cases hu
    cases hv
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left lt) h

def search (U : Nat) (f : Choice → Option Nat) :=
  ExactFilter.scan (fun i => f (decode U i)) (U*U)

theorem search_spec (B l : Nat) (hb : 0 < B) (xs : List Event)
    (valid : ∀ u ∈ xs, Small B u) (f : Choice → Option Nat) (scores : Scores B l xs f) :
    let U := upper B (radix l)
    ∃ i v, search U f = some (i,v) ∧ Inside U (decode U i) ∧
      f (decode U i) = some v ∧
      8 * (2^l * score (radix l) xs (decode U i)) ≤ 6 * total xs := by
  let U := upper B (radix l)
  let c := choose B l xs
  obtain ⟨mem,cap⟩ := choose_spec B l hb xs valid
  have box := trials_inside mem
  obtain ⟨ip,ih,ei⟩ := index_spec box
  obtain ⟨y,hy⟩ := scores.complete c mem cap
  obtain ⟨i,v,win,le⟩ := ExactFilter.scan_le (f:=fun i => f (decode U i))
    (v:=y) ip ih (by rw [show decode U _ = c from ei]; exact hy)
  obtain ⟨⟨pos,hi⟩,out⟩ := ExactFilter.scan_mem win
  have a := (decode_spec pos hi).1
  have cmp := scores.respects _ c _ y a box out hy le
  have res := Nat.le_trans (Nat.mul_le_mul_left _ cmp) cap
  rw [radix,Nat.mul_assoc] at res
  exact ⟨i,v,win,a,out,res⟩

end MSSC.FloorFilter
