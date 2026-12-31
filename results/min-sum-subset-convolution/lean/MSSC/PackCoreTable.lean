import MSSC.PackHist

/-! One finite table for a column with prescribed core parts and
arbitrary extra letters. A separate greedy list for each possible
residual histogram avoids indexing permutations of the omissions. -/
namespace MSSC.Edition2.Rows
open Covering

variable {A B : Shape} {w : Word}

theorem arranged_prefix (ok : Arranged (A++B) w) :
    Arranged A (w.take A.flatten.length) ∧ Arranged B (w.drop A.flatten.length) := by
  induction A generalizing w with
  | nil => simp only [List.flatten_nil,List.length_nil,List.take_zero,List.drop_zero]
           exact ⟨rfl,ok⟩
  | cons a A ih =>
    rw [List.cons_append,Tier.arranged_cons] at ok
    have h := ih ok.2
    rw [List.flatten_cons,List.length_append,Tier.arranged_cons,List.take_take,
      Nat.min_eq_left (by omega),List.drop_take,Nat.add_sub_cancel_left,← List.drop_drop]
    exact ⟨⟨ok.1,h.1⟩,h.2⟩

theorem arranged_append {u v : Word} (h : Arranged A u) (k : Arranged B v) :
    Arranged (A++B) (u++v) := by
  induction A generalizing u with
  | nil => change u = [] at h; subst u; exact k
  | cons a A ih =>
    obtain ⟨x,y,rfl,p,q⟩ := h
    exact ⟨x,y++v,List.append_assoc ..,p,ih q⟩

theorem arranged_self (A : Shape) : Arranged A A.flatten := by
  induction A with
  | nil => rfl
  | cons a A ih => exact ⟨a,A.flatten,rfl,.refl _,ih⟩

def table (B : Shape) (d : Nat) : List (List Nat) :=
  (histograms d).flatMap fun z => splitCover (B++[z])

theorem table_perm (B : Shape) (d : Nat) {p : List Nat} (hp : p ∈ table B d) :
    (List.range (B.flatten.length+d)).Perm p := by
  obtain ⟨z,mem,ok⟩ := List.mem_flatMap.mp hp
  have h := (splitCover_spec _).2.1 p ok
  simpa only [slots,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,
    List.length_append,histogram_size mem] using h

theorem table_complete (B : Shape) (d : Nat) (le : Below B.flatten w)
    (len : w.length = B.flatten.length+d) :
    ∃ p ∈ table B d, Arranged B ((readOrder p w).take B.flatten.length) := by
  let z := minus w B.flatten
  have h : w.Perm (B.flatten ++ z) := minus_perm le
  have hz : z.length = d := by have := h.length_eq; rw [List.length_append] at this; omega
  have mem := canonical_mem z
  rw [hz] at mem
  have hit : w.Perm (B++[canonical z]).flatten := by
    rw [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil]
    exact h.trans ((canonical_perm z).append_left _)
  obtain ⟨p,hp,ok⟩ := (splitCover_spec _).1 w hit
  exact ⟨p,List.mem_flatMap.mpr ⟨_,mem,hp⟩,(arranged_prefix ok).1⟩

theorem table_pos (B : Shape) (d : Nat) : 0 < (table B d).length := by
  let u : Word := List.replicate d 0
  have le : Below B.flatten (B.flatten++u) := fun c => by rw [List.count_append]; omega
  obtain ⟨p,hp,_⟩ := table_complete B d le (by simp [u])
  exact List.length_pos_of_mem hp

theorem table_bound (B : Shape) {R d : Nat} (eq : B.flatten.length+d = R) :
    (table B d).length * partCount B ≤
      ((R+1)^2*(4*R+2)*R^d) * classCount B.flatten := by
  have per (z : Word) (mem : z ∈ histograms d) :
      (splitCover (B++[z])).length * partCount B ≤
        (4*R+2)*(R^d * classCount B.flatten) := by
    have hz := histogram_size mem
    have len : (B++[z]).flatten.length ≤ R := by
      rw [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,
        List.length_append,hz,eq]
      exact Nat.le_refl _
    have le := split_ratio _ len
    simp only [partCount_append,partCount,Nat.mul_one,List.flatten_append,List.flatten_cons,
      List.flatten_nil,List.append_nil] at le
    apply Nat.le_trans _ (Nat.le_trans le _)
    · exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (classCount_pos _))
    · apply Nat.mul_le_mul_left
      rw [classCount_perm List.perm_append_comm,←hz]
      exact mass_join _ _ (by omega)
  unfold table
  apply Nat.le_trans (sum_ratio per)
  rw [Nat.mul_assoc (_*_) (R^d),Nat.mul_assoc (_^2)]
  exact Nat.mul_le_mul_right _ (Nat.le_trans (histograms_length d)
    (Nat.pow_le_pow_left (by omega) _))

end MSSC.Edition2.Rows
