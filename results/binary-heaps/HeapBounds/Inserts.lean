import HeapBounds.Profile
import HeapBounds.Position

/-! Counting the possible ranks of the free key for a fixed shuffle, then
summing the four counts over the six positions of the winning seven. -/
namespace HeapBounds.Inventory.Lower.Fifteen.Allocation
open HeapBounds.Seven Finset
open scoped Classical
noncomputable section

def branches (e : Rise) (b c : ℕ) : ℕ :=
  match e with
  | .seven => 1
  | .three => 13-b
  | .leaf => b-c
  | .none => c+1

theorem before_root (s : Slots) (j : Fin 6) :
    (pos s j).val ≤ (pos s 5).val := by
  have h : j ≤ (5 : Fin 6) := by omega
  exact (s.1.orderEmbOfFin s.2).monotone h

theorem free_count (s : Slots) (j : Fin 6) (e : Rise) :
    (∑ x : Fin 15, if climbAt s j x = e then 1 else 0 : ℕ) =
      branches e (pos s 5).val (pos s j).val := by
  have h := before_root s j
  let b : Fin 15 := ⟨(pos s 5).val,by omega⟩
  let c : Fin 15 := ⟨(pos s j).val,by omega⟩
  rw [sum_boole,Nat.cast_id]
  cases e
  · have eq : univ.filter (fun x => climbAt s j x = .seven) = Ioi (13:Fin 15) := by
      ext x
      rw [Finset.mem_filter]
      simp only [mem_univ,true_and,mem_Ioi,climbAt,Fin.lt_def]
      split_ifs <;> simp <;> omega
    rw [eq,Fin.card_Ioi]
    rfl
  · have eq : univ.filter (fun x => climbAt s j x = .three) = Ioc b (13:Fin 15) := by
      ext x
      rw [Finset.mem_filter]
      simp only [mem_univ,true_and,mem_Ioc,climbAt,Fin.lt_def,Fin.le_def,b]
      split_ifs <;> simp <;> omega
    rw [eq,Fin.card_Ioc]
    rfl
  · have eq : univ.filter (fun x => climbAt s j x = .leaf) = Ioc c b := by
      ext x
      rw [Finset.mem_filter]
      simp only [mem_univ,true_and,mem_Ioc,climbAt,Fin.lt_def,Fin.le_def,c,b]
      split_ifs <;> simp <;> omega
    rw [eq,Fin.card_Ioc]
    rfl
  · have eq : univ.filter (fun x => climbAt s j x = .none) = Iic c := by
      ext x
      rw [Finset.mem_filter]
      simp only [mem_univ,true_and,mem_Iic,climbAt,Fin.le_def,c]
      split_ifs <;> simp <;> omega
    rw [eq,Fin.card_Iic]
    rfl

set_option maxRecDepth 20000 in
theorem insertions (j : Fin 6) (e : Rise) :
    (∑ s : Slots, ∑ x : Fin 15, if climbAt s j x = e then 1 else 0 : ℕ) =
      1716 * slotsPer e j.val := by
  simp_rw [free_count]
  cases e
  · simp only [branches,slotsPer,sum_const,card_univ,slots_card,smul_eq_mul,mul_one]
  · simp only [branches,slotsPer]
    rw [sum_tsub_distrib _ (fun s _ => show (pos s 5).val ≤ 13 by omega),
      sum_pos,sum_const,card_univ,slots_card]
    norm_num
  · simp only [branches,slotsPer]
    rw [sum_tsub_distrib _ (fun s _ => before_root s j),sum_pos,sum_pos]
    omega
  · simp only [branches,slotsPer]
    rw [sum_add_distrib,sum_pos,sum_const,card_univ,slots_card,smul_eq_mul]
    ring


end
end HeapBounds.Inventory.Lower.Fifteen.Allocation
#print axioms HeapBounds.Inventory.Lower.Fifteen.Allocation.insertions
