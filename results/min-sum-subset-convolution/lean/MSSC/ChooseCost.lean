import MSSC.ChooseProduce
import MSSC.GatherCore

/-! Total cost of decoding both label lists and executing the join.
One key pays for two quota descriptions and the four instructions
that switch sides. Each label is decoded only for its own key. -/
namespace MSSC.RAM.Flow.QuotaK
open Covering.Quota Covering.Join

variable {n k : Nat} {side : Bool} {ks : List Nat}

theorem Desc.Good.cost_le {x : Desc n} (h : x.Good side) (len : x.parts.length ≤ k) :
    x.cost ≤ (16*n+14*k+15)*x.num + (12*n+21*k+10) := by
  have width : width x.pieces ≤ n := parts_width_le h.nd
  have pieces : x.pieces.length ≤ k := by simpa [Desc.pieces] using len
  have base : overhead x.pieces+9 ≤ 12*n+21*k+10 := by unfold overhead; omega
  have head : price x.pieces+14 ≤ 16*n+14*k+15 := by unfold price; omega
  rw [Desc.cost,Nat.add_comm,Nat.mul_comm x.num]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ head) base

theorem pair_cost {x y : Desc n} (left : x.Good true) (right : y.Good false)
    (lx : x.parts.length ≤ k) (ly : y.parts.length ≤ k) :
    x.cost + y.cost + 4 ≤ (16*n+14*k+15)*(x.num+y.num) + (24*n+42*k+24) := by
  have first := left.cost_le lx
  have second := right.cost_le ly
  rw [Nat.mul_add]
  omega

variable (D : Covering.MapSpec n) (u : Mask.Addr D.bits) (Q : Nat)
  (X Y Z : Table n) (ts js : List (Index n)) (d : Nat) (x y : Nat → Desc n)

def keyCost (g : Nat) :=
  (x g).cost + (y g).cost + 4 + GatherK.groupCost D u Q X Y Z ts js d g

theorem key_cost (g : Nat) (left : (x g).Good true) (right : (y g).Good false)
    (lx : (x g).parts.length ≤ k) (ly : (y g).parts.length ≤ k)
    (px : ((x g).list true).Perm (leftGroup D u ts g))
    (py : ((y g).list false).Perm (rightGroup D u js g)) :
    keyCost D u Q X Y Z ts js d x y g ≤
      (16*n+14*k+15)*groupSize D u ts js g + (24*n+42*k+24) +
        GatherK.groupCost D u Q X Y Z ts js d g := by
  unfold keyCost groupSize
  rw [←px.length_eq,←py.length_eq,Desc.length,Desc.length]
  exact Nat.add_le_add_right (pair_cost left right lx ly) _

theorem sum_cost
    (desc : ∀ g ∈ ks, (x g).Good true ∧ (y g).Good false ∧
      (x g).parts.length ≤ k ∧ (y g).parts.length ≤ k ∧
      ((x g).list true).Perm (leftGroup D u ts g) ∧
      ((y g).list false).Perm (rightGroup D u js g)) :
    (ks.map (keyCost D u Q X Y Z ts js d x y)).sum ≤
      (16*n+14*k+15)*(ks.map (groupSize D u ts js)).sum + (24*n+42*k+24)*ks.length +
        (ks.map (GatherK.groupCost D u Q X Y Z ts js d)).sum := by
  induction ks with
  | nil => simp
  | cons g ks ih =>
    obtain ⟨left,right,lx,ly,px,py⟩ := desc g List.mem_cons_self
    have head := key_cost D u Q X Y Z ts js d x y g left right lx ly px py
    have tail := ih (fun j hj => desc j (List.mem_cons_of_mem _ hj))
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,List.length_cons,
      List.map_cons,List.sum_cons,Nat.mul_add (16*n+14*k+15),Nat.mul_succ (24*n+42*k+24)]
    omega

theorem batch_cost (nd : ks.Nodup) (cover : Covers D u ts js ks)
    (desc : ∀ g ∈ ks, (x g).Good true ∧ (y g).Good false ∧
      (x g).parts.length ≤ k ∧ (y g).parts.length ≤ k ∧
      ((x g).list true).Perm (leftGroup D u ts g) ∧
      ((y g).list false).Perm (rightGroup D u js g)) :
    (ks.map (keyCost D u Q X Y Z ts js d x y)).sum ≤
      (16*n+14*k+15+(d*40+60))*recordCount D u ts js +
      (24*n+42*k+24+(d*16+36))*ks.length + 9*fullHits D u Q X Y Z ts js := by
  have labels := Nat.mul_le_mul_left (16*n+14*k+15) (groupSize_sum_le D u ts js nd)
  have matchesCost := GatherK.batch_cost D u Q X Y Z ts js d nd cover
  apply Nat.le_trans (sum_cost D u Q X Y Z ts js d x y desc)
  rw [Nat.add_mul (16*n+14*k+15) (d*40+60),Nat.add_mul (24*n+42*k+24) (d*16+36)]
  omega

end MSSC.RAM.Flow.QuotaK
