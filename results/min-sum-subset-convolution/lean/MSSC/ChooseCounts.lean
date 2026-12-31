import MSSC.ChooseCount

/-! Compute the product of the radices from the compact specification
while recording each factor for subsequent unranking. -/
namespace MSSC.RAM.Flow.QuotaK
open Covering.Quota

variable {H W n a b r h q C v w N A B : Nat} {m t : Mem}
  {ps : List Piece} {p : Piece}

def counts := Cmd.loop 20 2 countOne

def overhead (ps : List Piece) := 12*width ps + 21*ps.length + 1

theorem counts_eval (h : Progress m a ps.length v) (src : Spec m a ps)
    (size : width ps ≤ n) (allowed : ∀ p ∈ ps, p.need ≤ n+1) (fit : v*2^width ps ≤ 2^n)
    (bits : 2*n+7 ≤ W) (lo : 80 ≤ a) (last : Addr H W (a+cells ps)) :
    ∃ t l, l ≤ overhead ps ∧ Eval H W counts m t l ∧
      t 24 = ↑(v*volume ps : Nat) ∧ Input t a ps ∧
      (∀ j, stable j → j < a ∨ a+cells ps ≤ j → t j = m j) := by
  have reg := last.down (j:=20) (by omega)
  induction ps generalizing a v m with
  | nil =>
    exact ⟨_,1,by decide,.done reg (by rw [h.len]; simp),by simpa using h.acc,
      by trivial,fun _ _ _ => rfl⟩
  | cons p ps ih =>
    obtain ⟨len,need,ws,tail⟩ := src
    rw [List.length_cons] at h
    rw [width_cons] at size
    rw [width_cons,Nat.pow_add,←Nat.mul_assoc] at fit
    have budget : v*p.count*2^width ps ≤ 2^n :=
      Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left v (ways_le _ _))) fit
    have cap := Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) budget
    unfold cells at last
    rw [List.length_cons,width_cons] at last
    obtain ⟨s,l,time,ev,next,res,keep⟩ := countOne_eval h len need (by omega)
      (allowed p List.mem_cons_self) cap bits lo (last.down (by omega)) (last.down (by omega))
    obtain ⟨t,d,cost,run,out,hdr,save⟩ := ih next
      (tail.change (fun j hj _ => keep j (by unfold stable; omega) (by omega)))
      (by omega) (fun x hx => allowed x (List.mem_cons_of_mem _ hx)) budget
      (by omega) (last.down (by unfold cells; omega))
    have same (j : Nat) (hj : a ≤ j) (top : j < a+3+p.weights.length) (ne : j ≠ a+2) :=
      (save j (by unfold stable; omega) (.inl top)).trans (keep j (by unfold stable; omega) ne)
    refine ⟨_,_,?_,.again reg (by rw [h.len]; omega) ev (reg.down (by decide))
      (Int.le_of_eq next.zero) run,?_,?_,?_⟩
    · unfold overhead at cost ⊢
      rw [width_cons,List.length_cons]; omega
    · rw [volume_cons,←Nat.mul_assoc]
      exact out
    · exact ⟨(same _ (by omega) (by omega) (by omega)).trans len,
        (same _ (by omega) (by omega) (by omega)).trans need,
        (save _ (by unfold stable; omega) (by omega)).trans res,
        tape_congr ws (fun j hj top => same j (by omega) (by omega) (by omega)),hdr⟩
    · intro j hj away
      unfold cells at away
      rw [List.length_cons,width_cons] at away
      exact (save j hj (by unfold cells; omega)).trans (keep j hj (by omega))

end MSSC.RAM.Flow.QuotaK
