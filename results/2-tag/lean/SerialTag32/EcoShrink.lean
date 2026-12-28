import SerialTag32.EcoAlign

/-! At the lower threshold the last quarter is occupied exactly.
The CHECK-to-CHECK path shrinks the allocation and preserves payload. -/
namespace SerialTag32.Eco
open Source Sorting Stacks Shrink
variable {m C : Nat}

theorem hot_form (n : Nat) (vs : Slots) :
    paint vs.length (List.replicate n none ++ vs.map some) = zeros n ++ hot vs := by
  induction n with
  | zero =>
    simp only [List.replicate_zero,List.nil_append,zeros]
    apply project
    · rw [paint_codes];simp [codes,hot,Function.comp_def]
    · rw [paint_marks,List.length_map,Nat.sub_self,Nat.min_self]
      simp only [List.replicate_zero,List.nil_append,hot,marks,List.map_map]
      induction vs <;> simp [List.replicate_succ,mark, *]
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,paint,List.length_append,List.length_replicate,
      List.length_map,decide_eq_false (by omega),ih]
    rw [show zeros (n+1) = filler::zeros n by simp [zeros,List.replicate_succ]]
    rfl

theorem shape {xs : Rows} {v : Slots} (h : Checked C v xs)
    (low : (contents v).length+2 = C/4) (div : ∃ j, C = 8*(j+1)) :
    xs = zeros (3*(live v).length+2+1) ++ hot (live v) := by
  have l : (live v).length = (contents v).length+1 := by simp [live]
  have a := h.len
  obtain ⟨j,e⟩ := div
  apply (canonical xs h.sorted).trans
  rw [h.count,h.loadEq,show C/4-1 = (live v).length by omega,
    show xs.length-(live v).length=3*(live v).length+2+1 by omega,hot_form]

theorem shrink (p : Program (m+1)) (i : Fin (m+1)) (t : Bool)
    {v : Slots} {xs : Rows} (h : Checked C v xs)
    (low : (contents v).length+2 = C/4) (div : ∃ j, C = 8*(j+1))
    (pow : ∃ k : Nat, C = 2^k) :
    ∃ ys, Checked (C/2) v ys ∧ Path p
      (bank (4*C) t (i,inspect xs) (stop ++ data xs))
      (bank (4*(C/2)) t (i,inspect ys) (stop ++ data ys)) := by
  have l : (live v).length = (contents v).length+1 := by simp [live]
  have form := shape h low div
  obtain ⟨j,eq⟩ := div
  obtain ⟨k,e⟩ := pow
  have a : vacancy xs = true := by
    have n : vacancy xs ≠ false := by rw [ne_eq,(checkSize h).1];omega
    cases hv : vacancy xs
    · exact False.elim (n hv)
    · rfl
  have b := (checkSize h).2.mpr (by omega)
  obtain ⟨buf,step⟩ := transfer p (i,inspect xs) _ _ h.buf stop_ok stop_ok false (i,.si)
    (by simp [tick,inspect,decideSize,a,b,next]) t
  change Wide.Buffer (4*C) (stream xs) at buf
  change ByteMachine.Edge _ _ _ (bank (4*C) t (i,.si) (stream xs)) at step
  let ys := alt false (live v)
  have ly : ys.length = (live v).length := alt_size _ _
  have small : short ys = 4*(C/2) := by unfold short;omega
  have big : 4*C = 2*short ys := by omega
  have sz : ∃ k : Nat, short ys = 2^k := ⟨k+1,by rw [Nat.pow_succ,← e];omega⟩
  have ne : live v ≠ [] := by simp [live]
  rw [form,big] at buf
  obtain ⟨u,r⟩ := prep p i t (live v) ne _ (by rw [alt_size]) buf
  have d : Sweep (pad ys) (data ys) .last := detect (contents v) false (by simp;omega)
  have f := filters p i t ys sz u d
  obtain ⟨c,g⟩ := align p i t ys sz
  obtain ⟨ll,lu,lw⟩ := aligned_effect ys
  obtain ⟨lu',lw'⟩ := alt_effect (live v) false
  have pk : Packed (C/2) v (aligned ys) := by
    refine ⟨by omega,lu.trans lu',?_⟩
    rw [lw,lw'];simp;omega
  rw [small] at c
  obtain ⟨zs,zz,fin⟩ := check p i t pk c
  have merge := (r.trans f).trans g
  rw [← form] at merge
  have mid : Path p (bank (4*C) t (i,.si) (stream xs))
      (bank (4*(C/2)) t (i,.sort) (stream (aligned ys))) := by
    rw [big,← small];exact merge
  exact ⟨zs,zz,((Path.one step).trans mid).trans fin⟩

end SerialTag32.Eco
