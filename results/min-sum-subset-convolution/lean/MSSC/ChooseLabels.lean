import MSSC.ChooseParts
import MSSC.ChooseBody
import MSSC.GatherState

/-! On disjoint coordinate lists, unranking and adding a free mask
to clear base fields produces exactly the labels consumed by gather. -/
namespace MSSC.Covering.Quota
open RAM.Flow

variable {n : Nat} {side : Bool} {A B : Index n} {ps : List (Part n)}

def patterns (ps : List (Part n)) : List (Index n) :=
  (sumProducts (ps.map Part.piece)).map (fun v => ⟨v % 2^n, Nat.mod_lt v (Nat.two_pow_pos n)⟩)

def moveLabel (side : Bool) (A B x : Index n) : Join.Label n :=
  (mask (fun i => bitsOf A i || bitsOf x i),
    if side then mask (fun i => bitsOf B i || bitsOf x i) else B)

def labels (side : Bool) (A B : Index n) (ps : List (Part n)) :=
  (patterns ps).map (moveLabel side A B)

def Clear (side : Bool) (A B : Index n) (ps : List (Part n)) : Prop :=
  ∀ i ∈ coordinates ps, bitsOf A i = false ∧ (side = true → bitsOf B i = false)

theorem patterns_values (nd : (coordinates ps).Nodup) :
    (patterns ps).map Fin.val = sumProducts (ps.map Part.piece) := by
  rw [patterns,List.map_map]
  exact List.map_congr_left (g := id) (fun _ hv => Nat.mod_eq_of_lt (sumProducts_lt nd hv))
    |>.trans (List.map_id _)

theorem mem_patterns (nd : (coordinates ps).Nodup) (x : Index n) :
    x ∈ patterns ps ↔ Realizes ps x := by
  rw [←mem_sumProducts nd,←patterns_values nd,List.mem_map]
  exact ⟨fun h => ⟨x,h,rfl⟩,fun ⟨_,h,e⟩ => Fin.ext e ▸ h⟩

theorem mem_labels (nd : (coordinates ps).Nodup) (_h : Clear side A B ps) (E T : Index n) :
    (E,T) ∈ labels side A B ps ↔ ∃ x, Realizes ps x ∧ moveLabel side A B x = (E,T) := by
  simp only [labels,List.mem_map,mem_patterns nd]

theorem labels_length (side : Bool) (A B : Index n) (ps : List (Part n)) :
    (labels side A B ps).length = volume (ps.map Part.piece) := by
  rw [labels,List.length_map,patterns,List.length_map,sumProducts_length]

private theorem mask_base {D x : Index n} (r : Realizes ps x)
    (off : ∀ i ∈ coordinates ps, bitsOf D i = false) :
    (mask (fun i => bitsOf D i || bitsOf x i)).val = D.val + x.val := by
  have sep (i : Fin n) (hi : bitsOf D i = true) : bitsOf x i = false := by
    apply Bool.eq_false_iff.mpr
    intro hx
    exact Bool.false_ne_true ((off i (r.1 i hx)).symm.trans hi)
  rw [←mask_add _ _ sep,mask_bitsOf,mask_bitsOf]

theorem moveLabel_entry (h : Clear side A B ps) {x : Index n} (r : Realizes ps x) :
    GatherK.asEntry (moveLabel side A B x) = QuotaK.label side A.val B.val x.val := by
  have fst := mask_base (D := A) r (fun i hi => (h i hi).1)
  cases side with
  | false => simp [GatherK.asEntry,moveLabel,QuotaK.label,fst]
  | true =>
    have snd := mask_base (D := B) r (fun i hi => (h i hi).2 rfl)
    simp [GatherK.asEntry,moveLabel,QuotaK.label,fst,snd]

theorem labels_entries (nd : (coordinates ps).Nodup) (h : Clear side A B ps) :
    (labels side A B ps).map GatherK.asEntry =
      (sumProducts (ps.map Part.piece)).map (QuotaK.label side A.val B.val) := by
  rw [labels,←patterns_values nd,List.map_map,List.map_map]
  apply List.map_congr_left
  intro x hx
  exact moveLabel_entry h ((mem_patterns nd x).mp hx)

theorem labels_nodup (nd : (coordinates ps).Nodup) (h : Clear side A B ps) :
    (labels side A B ps).Nodup := by
  refine List.Pairwise.of_map (S := Ne) GatherK.asEntry
    (fun _ _ ne e => ne (congrArg _ e)) ?_
  rw [labels_entries nd h,List.pairwise_map]
  apply (sumProducts_nodup nd).imp
  intro u v ne e
  exact ne (Nat.add_left_cancel (congrArg Prod.fst e))

end MSSC.Covering.Quota
