import MSSC.TransposeParts

/-!
Each dual word records part labels. Concatenating one such word per
chunk gives the global numbers of labels, so independent choices
within chunks account for at most all global label words.
-/
namespace MSSC.Covering

private def labels (t : Triple) := (tripleShape (dual t)).flatten

private theorem labels_zero (t : Triple) : (labels t).count 0 = t.1.length := by
  simp only [labels, tripleShape, dual, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.count_append, column_zero, ← Nat.add_assoc, count_total]

private theorem labels_one (t : Triple) : (labels t).count 1 = t.2.1.length := by
  simp only [labels, tripleShape, dual, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.count_append, column_one, ← Nat.add_assoc, count_total]

private theorem labels_two (t : Triple) : (labels t).count 2 = t.2.2.length := by
  simp only [labels, tripleShape, dual, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.count_append, column_two, ← Nat.add_assoc, count_total]

private theorem labels_perm {ts : List Triple} {t : Triple}
    (a : (mergeParts ts).1.Perm t.1) (b : (mergeParts ts).2.1.Perm t.2.1)
    (c : (mergeParts ts).2.2.Perm t.2.2) :
    (ts.map labels).flatten.Perm (labels t) := by
  apply List.perm_iff_count.mpr
  intro i
  have three : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  rw [List.count_flatten, List.map_map]
  rcases three with rfl|rfl|rfl
  · simp only [Function.comp_def, labels_zero, ← a.length_eq, mergeParts,
      List.length_flatten, List.map_map]
  · simp only [Function.comp_def, labels_one, ← b.length_eq, mergeParts,
      List.length_flatten, List.map_map]
  · simp only [Function.comp_def, labels_two, ← c.length_eq, mergeParts,
      List.length_flatten, List.map_map]

private theorem labels_prod (ts : List Triple) :
    (ts.map (fun s => whole (dual s))).prod = partCount (ts.map labels) := by
  induction ts with
  | nil => rfl
  | cons s ts ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, partCount]
    rfl

theorem merged_dual {ts : List Triple} {t : Triple}
    (a : (mergeParts ts).1.Perm t.1) (b : (mergeParts ts).2.1.Perm t.2.1)
    (c : (mergeParts ts).2.2.Perm t.2.2) :
    (ts.map (fun s => whole (dual s))).prod ≤ whole (dual t) := by
  rw [labels_prod]
  exact Nat.le_trans (partCount_le _) (Nat.le_of_eq (classCount_perm (labels_perm a b c)))

end MSSC.Covering
