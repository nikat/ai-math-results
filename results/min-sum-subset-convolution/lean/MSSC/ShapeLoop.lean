import MSSC.ShapeBody

/-! Reduce every slice, writing a packed series of headers and
weights. Both flags record a disjunction over the visited slices. -/
namespace MSSC.RAM.Flow.ShapeK
open Covering Covering.Quota

variable {n H W a b r x y N : Nat} {m t : Mem} {F C D : Index n}
  {is : List (Fin n)}

variable {p : Part n} {ps : List (Part n)} {test : Part n → Nat}
  {over bad side : Bool}

def loop (side : Bool) := Cmd.loop 24 2 (body side)

def work (ps : List (Part n)) := 23*(coordinates ps).length + 53*ps.length + 1

theorem loop_eval (side : Bool) (h : Cursor m a b ps.length F C D over bad)
    (src : Source m a test ps) (fit : ∀ p ∈ ps, Fits test p) (bits : 2*n+7 ≤ W)
    (lo : 80 ≤ a) (sep : a+span ps ≤ b) (large : n+1 ≤ b) (far : Addr H W (b+span ps)) :
    ∃ t l, l ≤ work ps ∧ Eval H W (loop side) m t l ∧
      Cursor t (a+span ps) (b+QuotaK.cells (reduced F C ps)) 0 F C D
        (over || ps.any (overflow C)) (bad || ps.any (mismatch side C D test)) ∧
      QuotaK.Spec t b (reduced F C ps) ∧ Preserve b (QuotaK.cells (reduced F C ps)) m t := by
  have reg := far.down (j:=24) (by omega)
  induction ps generalizing m a b over bad with
  | nil =>
    rw [List.any_nil,List.any_nil,Bool.or_false,Bool.or_false]
    exact ⟨m,1,Nat.le_refl 1,.done reg (by rw [h.left]; simp),h,by trivial,fun _ _ _ => rfl⟩
  | cons p ps ih =>
    rw [List.length_cons] at h
    rw [span_cons] at sep far
    obtain ⟨s,l,time,ev,next,len,q,values,keep⟩ := body_eval side h src
      (fit _ List.mem_cons_self) bits lo (by omega) large (far.down (by omega))
      (far.down (by unfold span at sep; omega))
    obtain ⟨_,_,_,_,tail⟩ := src
    have src' : Source s (a+3+p.positions.length) test ps :=
      tail.change (fun j hj top => keep j (by unfold common; omega) (by omega))
    have small : stored F p ≤ p.positions.length := List.length_filter_le _ _
    obtain ⟨t,d,limit,run,state,tape,save⟩ := ih next src'
      (fun z hz => fit z (List.mem_cons_of_mem _ hz)) (by omega) (by omega)
      (by omega) (far.down (by omega))
    have same (j : Nat) (hj : b ≤ j) (top : j < b+3+stored F p) :=
      save j (by unfold common; omega) (by omega)
    refine ⟨_,_,?_,.again reg (by rw [h.left]; omega) ev (reg.down (by decide))
      (Int.le_of_eq next.zero) run,?_,?_,?_⟩
    · unfold work coordinates at limit ⊢
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      omega
    · rw [span_cons,cells_cons,List.any_cons,List.any_cons,←Bool.or_assoc,←Bool.or_assoc,
        show a+(3+p.positions.length+span ps) = a+3+p.positions.length+span ps by omega,
        show b+(3+(p.positions.filter (bitsOf F)).length+QuotaK.cells (reduced F C ps)) =
          b+3+stored F p+QuotaK.cells (reduced F C ps) by unfold stored; omega]
      exact state
    · change QuotaK.Spec t b ((p.remaining C (bitsOf F)).piece::reduced F C ps)
      rw [QuotaK.Spec,Part.piece,Part.remaining]
      simp only [weights,List.length_map]
      exact ⟨(same b (by omega) (by omega)).trans len,
        (same _ (by omega) (by omega)).trans q,
        QuotaK.tape_congr values (fun i hj top =>
          same _ (by omega) (by unfold stored; rw [List.length_map] at top; exact top)),tape⟩
    · rw [cells_cons]
      intro j hj away
      unfold stored at save keep
      exact (save _ hj (by omega)).trans (keep _ hj (by omega))

end MSSC.RAM.Flow.ShapeK
