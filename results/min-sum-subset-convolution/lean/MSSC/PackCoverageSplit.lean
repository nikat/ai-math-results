import MSSC.PackCoverageLetter

/-! A word of the prescribed whole-letter type admits a cut in one of
the actual finite split orders. Recover its two input masks, then join
the witnesses in digit order for an arbitrary number of letters. -/
namespace MSSC.Edition2.Dense.Pattern.Coverage
open Block Masks Covering Combinations MSSC.Edition2.Suffix

def cellOf {m i j : Nat} (w : Rows.Word) (l : w.length = m)
    (a : w.count 0 = i) (b : w.count 1 = j) : Cell m i j :=
  ⟨mask 0 w,mask 1 w,l ▸ mask_lt 0 w,l ▸ mask_lt 1 w,
    l ▸ (mask_count 0 w).trans a,l ▸ (mask_count 1 w).trans b,l ▸ mask_apart w⟩

variable {D : Design} (s : Profile.Sample D)

theorem letter_order {w : Rows.Word} (h : w.Perm s.kind) :
    ∃ j : Fin (splitCover [s.front,s.back]).length, ∃ front back : Rows.Word,
      readOrder (s.sheet.order j).slots w = front ++ back ∧
      front.Perm s.front ∧ back.Perm s.back := by
  have eq : w.Perm [s.front,s.back].flatten := by
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil]
    exact h.trans (Profile.letter_split D s.N)
  obtain ⟨o,mem,hit⟩ := (splitCover_spec [s.front,s.back]).1 w eq
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp mem
  obtain ⟨u,v,word,a,b⟩ := hit
  refine ⟨j,u,v,word,a,?_⟩
  simpa only [List.flatten_cons,List.flatten_nil,List.append_nil] using b.flatten_perm

theorem letter_length {w : Rows.Word} (h : w.Perm s.kind) :
    w.length = s.front.length + s.back.length :=
  (h.trans (show s.kind.Perm (s.front ++ s.back) from Profile.letter_split D s.N)).length_eq.trans
    List.length_append

theorem cover_letter {w : Rows.Word} (h : w.Perm s.kind) :
    ∃ c : Fin s.sheet.cells, ∃ u : Fin s.sheet.cuts,
      letterA s.sheet c u = mask 0 w ∧ letterB s.sheet c u = mask 1 w := by
  obtain ⟨o,g,y,word,a,b⟩ := letter_order s h
  let z : Cell s.front.length s.sheet.L.need s.sheet.L.q :=
    cellOf g a.length_eq (a.count_eq 0) (a.count_eq 1)
  have small : mask 0 y < 2^s.back.length := b.length_eq ▸ mask_lt 0 y
  have wt : ones s.back.length (mask 0 y) = s.sheet.L.x-s.sheet.L.need := by
    change _ = s.front.count 0 + s.back.count 0 - s.front.count 0
    rw [Nat.add_sub_cancel_left,← b.length_eq,mask_count,b.count_eq]
  let u : Fin s.sheet.cuts := ⟨_,rank_lt small wt⟩
  have left : s.sheet.U u = mask 0 y := unrank_rank small wt
  have full : y.count 2 = 0 := (b.count_eq 2).trans (Rows.form_two ..)
  have right : flip s.back.length (s.sheet.U u) = mask 1 y := by
    rw [left,← b.length_eq,mask_complement full]
  have recover (c : Tint) :
      (s.sheet.order o).push (mask c g + 2^s.front.length * mask c y) = mask c w := by
    have eq := push_read (s.sheet.order o) (letter_length s h) c
    rwa [word,mask_append,a.length_eq] at eq
  refine ⟨s.sheet.encode o z,u,?_,?_⟩
  · rw [letterA_eq s.format (shift_origin s),s.sheet.split_encode,s.sheet.cell_encode,left]
    exact recover 0
  · rw [letterB_eq s.format,s.sheet.split_encode,s.sheet.cell_encode,right]
    exact recover 1

theorem cover_letters {n : Nat} {w : Rows.Word} (h : Arranged (List.replicate n s.kind) w) :
    ∃ c : s.sheet.Tests n, ∃ u : s.sheet.Cuts n,
      s.sheet.maskX (s.sheet.source 0 c u) = mask 0 w ∧
      s.sheet.maskY (s.sheet.partner c u) = mask 1 w := by
  induction n generalizing w with
  | zero =>
    change w = [] at h
    subst w
    exact ⟨Fin.elim0,Fin.elim0,binary_empty ..,binary_empty ..⟩
  | succ n ih =>
    rw [List.replicate_succ] at h
    obtain ⟨x,y,rfl,first,rest⟩ := h
    obtain ⟨c,u,a,b⟩ := cover_letter s first
    obtain ⟨cs,us,as,bs⟩ := ih rest
    refine ⟨Fin.cons c cs,Fin.cons u us,?_,?_⟩
    · rw [x_step,mask_append,letter_length s first]
      simp only [Fin.cons_zero,Fin.cons_succ,a,as]
    · rw [y_step,mask_append,letter_length s first]
      simp only [Fin.cons_zero,Fin.cons_succ,b,bs]

end MSSC.Edition2.Dense.Pattern.Coverage
