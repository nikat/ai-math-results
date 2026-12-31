import MSSC.BundlePart

/-! Expand the dense count by mask address and recipient cut. The
recipient supplies the right operand and the target. The validity
test and the first table lookup both use the actual donor. -/
namespace MSSC.RAM.Flow.DonorK
open Covering Covering.Join Mixed ExactFilter

variable {n : Nat} (D : MapSpec n) (r : Roles) (V : Nat) (X Y Z : Table n)

def candidate (α : Mask.Addr D.bits) (t : Cut n) : Bool :=
  let z := recipient r t
  let E := donor D α z
  D.valid E && hit V (X E + Y z.2 - Z z.1)

private theorem indicator_sum {A : Type} (xs : List A) (p : A → Bool) :
    (xs.filter p).length = (xs.map fun x => if p x then 1 else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,←ih,List.filter_cons]
    cases p x <;> simp [Nat.add_comm]

theorem dense_count (t : Cut n) :
    let d := roleCut r t
    D.dense d.2 (other d.1 d.2) d.1 (Readout.query (event X Y Z) V) =
      ((addresses D.bits).filter (fun α => candidate D r V X Y Z α t)).length := by
  dsimp only [MapSpec.dense]
  apply congrArg List.length
  apply List.filter_congr
  intro α _
  dsimp only [candidate,donor]
  rw [recipient_left]
  rfl

/-- The address permutation can depend on the individual cut. -/
theorem readCount_reindex (ts : List (Cut n)) (φ : Cut n → Mask.Addr D.bits → Mask.Addr D.bits)
    (perm : ∀ t, ((addresses D.bits).map (φ t)).Perm (addresses D.bits)) :
    D.readCount r ts (Readout.query (event X Y Z) V) =
      ((addresses D.bits).map fun α => (ts.map fun t =>
        if candidate D r V X Y Z (φ t α) t then 1 else 0).sum).sum := by
  let pass := fun α t => candidate D r V X Y Z (φ t α) t
  have step (t : Cut n) :
      ((addresses D.bits).filter fun α => pass α t).length =
        ((addresses D.bits).filter fun α => candidate D r V X Y Z α t).length := by
    have eq := (perm t).countP_eq (fun α => candidate D r V X Y Z α t)
    rw [List.countP_map,List.countP_eq_length_filter,List.countP_eq_length_filter] at eq
    exact eq
  rw [MapSpec.readCount]
  refine Eq.trans ?_ ((filter_sum_swap ts (addresses D.bits) pass).symm.trans ?_)
  · exact congrArg List.sum (List.map_congr_left fun t _ =>
      (dense_count D r V X Y Z t).trans (step t).symm)
  · exact congrArg List.sum (List.map_congr_left fun α _ => indicator_sum ts (pass α))

theorem readCount_sum (ts : List (Cut n)) :
    D.readCount r ts (Readout.query (event X Y Z) V) =
      ((addresses D.bits).map fun α => (ts.map fun t =>
        if candidate D r V X Y Z α t then 1 else 0).sum).sum :=
  readCount_reindex D r V X Y Z ts (fun _ => id) (fun _ => by simp)

theorem readCount_translate_by (ts : List (Cut n)) (γ : Cut n → Mask.Addr D.bits) :
    D.readCount r ts (Readout.query (event X Y Z) V) =
      ((addresses D.bits).map fun α => (ts.map fun t =>
        if candidate D r V X Y Z (Mask.translate (γ t) α) t then 1 else 0).sum).sum :=
  readCount_reindex D r V X Y Z ts (fun t => Mask.translate (γ t))
    (fun t => CellSumK.translate_perm (γ t))

theorem readCount_translate (ts : List (Cut n)) (γ : Mask.Addr D.bits) :
    D.readCount r ts (Readout.query (event X Y Z) V) =
      ((addresses D.bits).map fun α => (ts.map fun t =>
        if candidate D r V X Y Z (Mask.translate γ α) t then 1 else 0).sum).sum :=
  readCount_translate_by D r V X Y Z ts (fun _ => γ)

variable (s : Tier.Plan n) (F : Fin n → Bool) (key : Label n)

theorem candidate_cell {t : Cut n} (mem : t ∈ s.cellCuts F key) (α : Mask.Addr D.bits) :
    candidate D s.r V X Y Z α t =
      let J := (recipient s.r t).2
      let E := D.first (other key.1 J) J α
      D.valid E && hit V (X E + Y J - Z key.1) := by
  have target : (s.cellKey F t).1 = key.1 :=
    congrArg Prod.fst ((s.mem_cellCuts F).mp mem).2
  change (recipient s.r t).1 = key.1 at target
  dsimp only [candidate,donor]
  rw [target]

variable (β k : Nat) (f g h : Table n)

theorem cell_readCount :
    D.readCount s.r (s.cellCuts F key) (Readout.query (s.encoder β k f g h) V) =
      ((addresses D.bits).map fun α => ((s.cellCuts F key).map fun t =>
        let J := (recipient s.r t).2
        let E := D.first (other key.1 J) J α
        if D.valid E && hit V (AxisK.X β k f g h s.r E + AxisK.Y β k f g h s.r J -
          AxisK.Z β k f g h s.r key.1) then 1 else 0).sum).sum := by
  rw [Tier.Plan.encoder,readCount_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro α _
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  rw [candidate_cell D V _ _ _ s F key ht]

theorem cell_readCount_translate (γ : Mask.Addr D.bits) :
    D.readCount s.r (s.cellCuts F key) (Readout.query (s.encoder β k f g h) V) =
      ((addresses D.bits).map fun α => ((s.cellCuts F key).map fun t =>
        let J := (recipient s.r t).2
        let E := D.first (other key.1 J) J (Mask.translate γ α)
        if D.valid E && hit V (AxisK.X β k f g h s.r E + AxisK.Y β k f g h s.r J -
          AxisK.Z β k f g h s.r key.1) then 1 else 0).sum).sum := by
  rw [Tier.Plan.encoder,readCount_translate D _ _ _ _ _ _ γ]
  apply congrArg List.sum
  apply List.map_congr_left
  intro α _
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  rw [candidate_cell D V _ _ _ s F key ht]

end MSSC.RAM.Flow.DonorK
