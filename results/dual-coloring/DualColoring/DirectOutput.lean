import DualColoring.DirectProgram

/-!
# Domain and size of the returned association list

The keys permute the given vertex list. Hence every original vertex
occurs exactly once and the default lookup value is immaterial.
-/
namespace DualColoring.Direct.Fast
open Circuit Sieve

theorem paint_keys (p : Blocks) : (paint p).map Prod.fst = p.flatten := by
  induction p with
  | nil => rfl
  | cons b p ih => simp [paint,ih,Function.comp_def]

theorem restore_keys (r : Nat) (p : Paint) (h : History) :
    (restore r p h).val.map Prod.fst = h.map Prod.fst ++ p.map Prod.fst := by
  induction h with
  | nil => rfl
  | cons z h ih =>
    obtain ⟨v,us⟩ := z
    simp [restore,ih]

theorem peel_keys (G : Graph) (V : List Nat) (r : Nat) :
    (((peel G V r).val.2.map Prod.fst) ++ (peel G V r).val.1).Perm V := by
  rw [peel]
  split
  · exact List.Perm.refl _
  next v e =>
    have hv := List.mem_of_find?_eq_some e
    have lt := erase_shorter hv
    have h := peel_keys G (V.erase v) r
    exact (h.cons v).trans (List.perm_cons_erase hv).symm
termination_by V.length

variable (X : Input)

theorem finish_keys {p : Blocks} (hp : Goal X.reduced X.N X.t p) {out : Paint}
    (ok : (finalPass X p).val = some out) : (out.map Prod.fst).Perm X.vertices := by
  simp only [finalPass,finish,Uniform.bind_val,Uniform.tick_val] at ok
  split at ok
  · obtain rfl := Option.some.inj ok
    rw [restore_keys,paint_keys]
    have perm : (relist (cut X).val.1 p).flatten.Perm (cut X).val.1 := by
      rw [survivors]
      exact (relist_partition (G := X.graph) (W := X.remaining) hp).1.1
    exact (perm.append_left _).trans (peel_keys X.graph X.vertices X.r)
  contradiction

theorem program_keys {out : Paint} {xs : List Nat}
    (ok : ((program X).val.run xs).val = some out) : (out.map Prod.fst).Perm X.vertices := by
  rw [program_val,emit] at ok
  simp only [Uniform.bind_val] at ok
  cases e : ((prepared X).val.run xs).val with
  | none => rw [e] at ok; contradiction
  | some p => rw [e] at ok; exact finish_keys X (prepared_sound X e) ok

end DualColoring.Direct.Fast
