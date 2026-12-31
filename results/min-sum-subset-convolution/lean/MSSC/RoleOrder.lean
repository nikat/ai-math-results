import MSSC.CutCover

/-!
Assign the three colours to roles by their multiplicities. Role zero
has the smallest count, role one the largest and role two the middle
count. Ties in increasing order are broken by the original colour.
-/
namespace MSSC.Covering

structure Roles where
  tof : Tint → Tint
  inv : Tint → Tint
  left : ∀ i, inv (tof i) = i
  right : ∀ i, tof (inv i) = i

def Roles.reverse (r : Roles) : Roles := ⟨r.inv, r.tof, r.right, r.left⟩

theorem Roles.map_left (r : Roles) (q : List Tint) : (q.map r.tof).map r.inv = q := by
  simp only [List.map_map, Function.comp_def, r.left]
  exact List.map_id _

theorem Roles.map_right (r : Roles) (q : List Tint) : (q.map r.inv).map r.tof = q :=
  r.reverse.map_left q

theorem Roles.count (r : Roles) (q : List Tint) (i : Tint) :
    (q.map r.tof).count i = q.count (r.inv i) := by
  rw [List.count_eq_countP, List.countP_map, List.count_eq_countP]
  apply List.countP_congr
  intro x _
  simp only [Function.comp_apply, beq_iff_eq]
  constructor
  · intro h
    rw [← h, r.left]
  · intro h
    rw [h, r.right]

theorem Roles.perm (r : Roles) : (([0,1,2] : List Tint).map r.tof).Perm [0,1,2] := by
  have once : ∀ i : Tint, ([0,1,2] : List Tint).count i = 1 := by decide
  apply List.perm_iff_count.mpr
  intro i
  rw [r.count, once, once]

theorem Roles.classCount (r : Roles) (q : List Tint) :
    classCount (q.map r.tof) = classCount q := by
  have p := (r.reverse.perm.map (fun i => fact (q.count i))).prod_nat
  simp only [reverse, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Nat.mul_one, ← Nat.mul_assoc] at p
  unfold Covering.classCount mult
  rw [List.length_map, r.count, r.count, r.count, p]

private def labels (a b c : Tint) : Tint → Tint
  | 0 => a
  | 1 => b
  | 2 => c

/-- Three comparisons suffice. Each branch specifies both maps. -/
def sortRoles (q : List Tint) : Roles :=
  let a := q.count 0
  let b := q.count 1
  let c := q.count 2
  if a ≤ b then
    if b ≤ c then ⟨labels 0 2 1, labels 0 2 1, by decide, by decide⟩
    else if a ≤ c then ⟨id, id, by decide, by decide⟩
    else ⟨labels 2 1 0, labels 2 1 0, by decide, by decide⟩
  else
    if a ≤ c then ⟨labels 2 0 1, labels 1 2 0, by decide, by decide⟩
    else if b ≤ c then ⟨labels 1 0 2, labels 1 0 2, by decide, by decide⟩
    else ⟨labels 1 2 0, labels 2 0 1, by decide, by decide⟩

theorem sortRoles_order (q : List Tint) :
    let r := sortRoles q
    let w := q.map r.tof
    w.count 0 ≤ w.count 2 ∧ w.count 2 ≤ w.count 1 := by
  simp only [Roles.count, sortRoles]
  split <;> split <;> try split
  all_goals simp only [labels, id_eq] <;> omega

#guard ([0,1,1,1,2,2] : List Tint).map (sortRoles [0,1,1,1,2,2]).tof == [0,1,1,1,2,2]
#guard ([0,0,1,2,2,2] : List Tint).map (sortRoles [0,0,1,2,2,2]).tof == [2,2,0,1,1,1]
#guard ([0,1,2] : List Tint).map (sortRoles []).tof == [0,2,1]

end MSSC.Covering
