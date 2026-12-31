import MSSC.PackRowCount
import MSSC.PackVector

/-! Moving a numerical mask between the global order and a task
order. The same proof is used for the relative order of a split. -/
namespace MSSC.Edition2.Masks
open MSSC.Edition2.Suffix Rows

structure Order (n : Nat) where
  slots : List Nat
  ok : (List.range n).Perm slots

namespace Order
variable {n i : Nat} (p : Order n)

def get (j : Nat) := p.slots[j]?.getD 0
def pos (j : Nat) := p.slots.idxOf j

theorem length : p.slots.length = n := p.ok.length_eq.symm.trans List.length_range

theorem val (hi : i < n) : p.get i = p.slots[i]'(by rw [p.length];exact hi) := by
  simp only [get,List.getElem?_eq_getElem (show i < p.slots.length by rwa [p.length]),
    Option.getD_some]

theorem bound (hi : i < n) : p.get i < n := by
  rw [p.val hi]
  exact List.mem_range.mp (p.ok.mem_iff.mpr (List.getElem_mem _))

theorem inside (hi : i < n) : p.pos i < n := by
  have := List.idxOf_lt_length_iff.mpr (p.ok.mem_iff.mp (List.mem_range.mpr hi))
  rwa [p.length] at this

theorem get_pos (hi : i < n) : p.get (p.pos i) = i := by
  rw [p.val (p.inside hi)]
  exact List.getElem_idxOf _

theorem pos_get (hi : i < n) : p.pos (p.get i) = i := by
  have h := (p.val (p.inside (p.bound hi))).symm.trans ((p.get_pos (p.bound hi)).trans (p.val hi))
  exact (p.ok.nodup_iff.mp List.nodup_range).getElem_inj.mp h

theorem positions : (List.range n).map p.get = p.slots := by
  apply List.ext_getElem (by simp [p.length])
  intro j _ hj
  rw [List.getElem_map,List.getElem_range,p.val (by rwa [← p.length])]

theorem reverse : (List.range n).Perm ((List.range n).map p.pos) := by
  have e : p.slots.map p.pos = List.range n := by
    rw [← p.positions,List.map_map]
    apply List.ext_getElem (by simp)
    intro j _ hj
    simp only [List.getElem_map,List.getElem_range,Function.comp_apply]
    exact p.pos_get (by rwa [List.length_range] at hj)
  exact e ▸ (p.ok.map p.pos).symm

private theorem sum_perm {x y : List Nat} (h : x.Perm y) : x.sum = y.sum := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [List.sum_cons,List.sum_cons,ih]
  | swap a b xs => simp only [List.sum_cons];omega
  | trans _ _ u v => exact u.trans v

theorem sum_get (f : Nat → Nat) : nsum (fun i => f (p.get i)) n = nsum f n := by
  have h := sum_perm (p.ok.map f).symm
  rw [← p.positions,List.map_map] at h
  rw [sum_map,sum_map]
  exact h

theorem sum_pos (f : Nat → Nat) : nsum (fun i => f (p.pos i)) n = nsum f n := by
  have h := sum_perm (p.reverse.map f).symm
  rw [List.map_map] at h
  rw [sum_map,sum_map]
  exact h

theorem position (hi : i < n) :
    p.pos i = nsum (fun j => if p.get j = i then j else 0) n := by
  have e := weighted_point id (p.pos i) n
  rw [ite_eq_left (p.inside hi)] at e
  refine e.symm.trans (nsum_congr ?_)
  intro j hj
  have s : p.pos i = j ↔ p.get j = i := by
    constructor
    · intro h;rw [←h,p.get_pos hi]
    · intro h;rw [←h,p.pos_get hj]
  simp [point,s]
  split <;> simp

end Order
end MSSC.Edition2.Masks
