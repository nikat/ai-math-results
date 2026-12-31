import MSSC.TransposeParts
import MSSC.ChunkShapes

/-!
An independent word of part labels is selected for each of the three
colours in a chunk. Transpose the three words to obtain its actual part
lists. The number of compatible part words across all colours factors
exactly across chunks, including chunks with absent colours.
-/
namespace MSSC.Covering

def packColumns : Shape → Shape → Shape → List Triple
  | x::xs, y::ys, z::zs => dual (x,y,z) :: packColumns xs ys zs
  | _, _, _ => []

private theorem three (i : Tint) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide

private theorem twice (t : Triple) :
    (column (dual t) 0).Perm t.1 ∧ (column (dual t) 1).Perm t.2.1 ∧
      (column (dual t) 2).Perm t.2.2 := by
  refine ⟨?_,?_,?_⟩ <;> apply List.perm_iff_count.mpr <;> intro i <;>
    rcases three i with rfl|rfl|rfl <;>
    simp only [dual, column_zero, column_one, column_two]

private theorem count_fit {x y z q : List Tint}
    (hx : x.length = q.count 0) (hy : y.length = q.count 1) (hz : z.length = q.count 2) :
    (tripleShape (dual (x,y,z))).flatten.Perm q := by
  obtain ⟨a,b,c⟩ := twice (x,y,z)
  apply List.perm_iff_count.mpr
  intro i
  rw [← column_length]
  rcases three i with rfl|rfl|rfl
  · exact a.length_eq.trans hx
  · exact b.length_eq.trans hy
  · exact c.length_eq.trans hz

private theorem dual_product (x y z : List Tint) :
    pieces (dual (dual (x,y,z))) = classCount x * classCount y * classCount z := by
  obtain ⟨a,b,c⟩ := twice (x,y,z)
  change classCount (column (dual (x,y,z)) 0) *
    (classCount (column (dual (x,y,z)) 1) * (classCount (column (dual (x,y,z)) 2) * 1)) = _
  rw [classCount_perm a, classCount_perm b, classCount_perm c, Nat.mul_one, Nat.mul_assoc]

private theorem merge_column (s : Triple) (ts : List Triple) (i : Tint) :
    (column (mergeParts (s::ts)) i).Perm (column s i ++ column (mergeParts ts) i) := by
  apply List.perm_iff_count.mpr
  intro j
  rcases three j with rfl|rfl|rfl <;>
    simp only [List.count_append, column_zero, column_one, column_two,
      mergeParts, List.map_cons, List.flatten_cons]

private theorem pack_shape {xs ys zs qs : Shape}
    (hx : xs.map List.length = qs.map (fun q => q.count 0))
    (hy : ys.map List.length = qs.map (fun q => q.count 1))
    (hz : zs.map List.length = qs.map (fun q => q.count 2)) :
    let ts := packColumns xs ys zs
    FitsChunks ts qs ∧
    (column (mergeParts ts) 0).Perm xs.flatten ∧
    (column (mergeParts ts) 1).Perm ys.flatten ∧
    (column (mergeParts ts) 2).Perm zs.flatten ∧
    (ts.map (fun s => pieces (dual s))).prod = partCount xs * partCount ys * partCount zs := by
  induction qs generalizing xs ys zs with
  | nil =>
    simp only [List.map_nil, List.map_eq_nil_iff] at hx hy hz
    subst xs ys zs
    exact ⟨trivial,List.Perm.refl [],List.Perm.refl [],List.Perm.refl [],rfl⟩
  | cons q qs ih =>
    obtain _ | ⟨x,xs⟩ := xs
    · contradiction
    obtain _ | ⟨y,ys⟩ := ys
    · contradiction
    obtain _ | ⟨z,zs⟩ := zs
    · contradiction
    simp only [List.map_cons, List.cons.injEq] at hx hy hz
    obtain ⟨fit,a,b,c,prod⟩ := ih hx.2 hy.2 hz.2
    obtain ⟨u,v,w⟩ := twice (x,y,z)
    refine ⟨⟨count_fit hx.1 hy.1 hz.1,fit⟩,?_,?_,?_,?_⟩
    · exact (merge_column _ _ _).trans ((u.append_right _).trans (a.append_left _))
    · exact (merge_column _ _ _).trans ((v.append_right _).trans (b.append_left _))
    · exact (merge_column _ _ _).trans ((w.append_right _).trans (c.append_left _))
    · rw [packColumns,List.map_cons,List.prod_cons,dual_product,prod,
        partCount,partCount,partCount]
      ac_rfl

theorem packColumns_spec {xs ys zs qs : Shape} {t : Triple}
    (hx : xs.map List.length = qs.map (fun q => q.count 0))
    (hy : ys.map List.length = qs.map (fun q => q.count 1))
    (hz : zs.map List.length = qs.map (fun q => q.count 2))
    (ax : xs.flatten.Perm (column t 0))
    (ay : ys.flatten.Perm (column t 1))
    (az : zs.flatten.Perm (column t 2)) :
    let ts := packColumns xs ys zs
    FitsChunks ts qs ∧ (mergeParts ts).1.Perm t.1 ∧
    (mergeParts ts).2.1.Perm t.2.1 ∧ (mergeParts ts).2.2.Perm t.2.2 ∧
    (ts.map (fun s => pieces (dual s))).prod = partCount xs * partCount ys * partCount zs := by
  obtain ⟨fit,a,b,c,prod⟩ := pack_shape hx hy hz
  have perm (i : Tint) : (column (mergeParts (packColumns xs ys zs)) i).Perm (column t i) := by
    rcases three i with rfl|rfl|rfl
    · exact a.trans ax
    · exact b.trans ay
    · exact c.trans az
  refine ⟨fit,?_,?_,?_,prod⟩
  · apply List.perm_iff_count.mpr
    intro i
    simpa only [column_zero] using (perm i).count_eq 0
  · apply List.perm_iff_count.mpr
    intro i
    simpa only [column_one] using (perm i).count_eq 1
  · apply List.perm_iff_count.mpr
    intro i
    simpa only [column_two] using (perm i).count_eq 2

#guard packColumns [] [] [] == []
#guard packColumns [[1,2],[]] [[0],[1]] [[],[0,2]] == [([1],[0],[0]),([2],[1],[2])]

end MSSC.Covering
