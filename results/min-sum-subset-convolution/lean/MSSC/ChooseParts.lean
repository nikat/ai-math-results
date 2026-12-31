import MSSC.ChooseMasks
import MSSC.ChoosePieces

/-! Compile independent quotas on disjoint coordinate lists to a
mixed-radix unranking problem. The resulting integer is the original
subset mask. -/
namespace MSSC.Covering.Quota

structure Part (n : Nat) where
  positions : List (Fin n)
  quota : Nat

variable {n : Nat} {ps : List (Part n)} {is : List (Fin n)}

def Part.piece (p : Part n) : Piece := ⟨weights p.positions,p.quota⟩

def coordinates (ps : List (Part n)) := ps.flatMap Part.positions

def Realizes (ps : List (Part n)) (x : Index n) : Prop :=
  (∀ i, bitsOf x i = true → i ∈ coordinates ps) ∧
  ∀ p ∈ ps, p.positions.countP (bitsOf x) = p.quota

theorem parts_mass (ps : List (Part n)) :
    mass (ps.map Part.piece) = (weights (coordinates ps)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons,mass_cons,ih]
    simp [coordinates,Part.piece,weights]

theorem parts_width (ps : List (Part n)) :
    width (ps.map Part.piece) = (coordinates ps).length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons,width_cons,ih]
    simp [coordinates,Part.piece,weights]

theorem parts_mass_lt (nd : (coordinates ps).Nodup) : mass (ps.map Part.piece) < 2^n := by
  rw [parts_mass]
  exact weights_sum_lt nd

theorem parts_width_le (nd : (coordinates ps).Nodup) : width (ps.map Part.piece) ≤ n := by
  rw [parts_width]
  apply Nat.le_trans _ (Nat.le_of_eq (List.length_finRange (n:=n)))
  exact nd.length_le_of_subset fun i _ => List.mem_finRange i

theorem parts_volume_le (nd : (coordinates ps).Nodup) : volume (ps.map Part.piece) ≤ 2^n :=
  Nat.le_trans (volume_le _) (Nat.pow_le_pow_right (by decide) (parts_width_le nd))

theorem sumProducts_lt (nd : (coordinates ps).Nodup) {v : Nat}
    (hv : v ∈ sumProducts (ps.map Part.piece)) : v < 2^n := by
  rw [←map_unrank] at hv
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
  exact Nat.lt_of_le_of_lt (unrank_le (List.mem_range.mp hq)) (parts_mass_lt nd)

private def selections : List (Part n) → List (List (Fin n))
  | [] => [[]]
  | p :: tl => (selections tl).flatMap fun tail =>
      (rows p.positions p.quota).map (fun head => head ++ tail)

private theorem selections_map (ps : List (Part n)) :
    sumProducts (ps.map Part.piece) =
      (selections ps).map (fun is => (weights is).sum) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons,sumProducts,ih,List.flatMap_map,selections,List.map_flatMap]
    simp only [Part.piece,rows_weights,List.map_map,Function.comp_def]
    simp only [weights,List.map_append,List.sum_append]

private theorem selections_sub (mem : is ∈ selections ps) : is.Sublist (coordinates ps) := by
  induction ps generalizing is with
  | nil => rw [selections,List.mem_singleton] at mem; subst is; exact .refl _
  | cons p ps ih =>
    obtain ⟨tail,ht,he⟩ := List.mem_flatMap.mp mem
    obtain ⟨head,hh,rfl⟩ := List.mem_map.mp he
    rw [coordinates,List.flatMap_cons]
    exact (mem_rows.mp hh).1.append (ih ht)

private theorem selections_nodup (nd : (coordinates ps).Nodup) : (selections ps).Nodup := by
  induction ps with
  | nil => simp [selections]
  | cons p ps ih =>
    rw [coordinates,List.flatMap_cons,List.nodup_append] at nd
    rw [selections,List.nodup_iff_pairwise_ne,List.pairwise_flatMap]
    constructor
    · intro tail _
      exact List.Pairwise.map _ (fun _ _ ne eq => ne ((List.append_left_inj _).mp eq))
        (rows_nodup nd.1 p.quota)
    · apply (ih nd.2.1).imp
      intro t u ne i hi j hj eq
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
      exact ne (List.append_inj_right eq ((mem_rows.mp ha).2.trans (mem_rows.mp hb).2.symm))

private theorem filter_of_sublist {as bs : List (Fin n)} {f : Fin n → Bool}
    (nd : bs.Nodup) (sub : as.Sublist bs)
    (hit : ∀ i ∈ bs, f i = true ↔ i ∈ as) :
    bs.filter f = as := by
  have fixed : as.filter f = as :=
    List.filter_eq_self.mpr fun i hi => (hit i (sub.subset hi)).mpr hi
  have incl := sub.filter f
  rw [fixed] at incl
  apply Eq.symm
  apply incl.eq_of_length
  apply List.Perm.length_eq
  apply Join.perm_of_nodup (sub.nodup nd) (List.filter_sublist.nodup nd)
  intro i
  rw [List.mem_filter]
  exact ⟨fun h => ⟨sub.subset h,(hit i (sub.subset h)).mpr h⟩,
    fun h => (hit i h.1).mp h.2⟩

private theorem selected_at (nd : (coordinates ps).Nodup) (mem : is ∈ selections ps)
    (x : Index n) (eq : (weights is).sum = x.val) :
    (coordinates ps).filter (bitsOf x) = is := by
  have sub := selections_sub mem
  apply filter_of_sublist nd sub
  intro i _
  rw [bitsOf,←eq,weights_bit (sub.nodup nd),decide_eq_true_eq]

theorem sumProducts_nodup (nd : (coordinates ps).Nodup) :
    (sumProducts (ps.map Part.piece)).Nodup := by
  rw [selections_map,List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply (selections_nodup nd).imp_of_mem
  intro u v hu hv ne eq
  let x : Index n := ⟨(weights v).sum,weights_sum_lt ((selections_sub hv).nodup nd)⟩
  exact ne ((selected_at nd hu x eq).symm.trans (selected_at nd hv x rfl))

private theorem quotas (nd : (coordinates ps).Nodup) (mem : is ∈ selections ps)
    (f : Fin n → Bool) (hit : ∀ i ∈ coordinates ps, f i = true ↔ i ∈ is) :
    ∀ p ∈ ps, p.positions.countP f = p.quota := by
  induction ps generalizing is with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨tail,ht,he⟩ := List.mem_flatMap.mp mem
    obtain ⟨head,hh,rfl⟩ := List.mem_map.mp he
    obtain ⟨sub,len⟩ := mem_rows.mp hh
    have ts := selections_sub ht
    rw [coordinates,List.flatMap_cons,←coordinates] at nd hit
    obtain ⟨first,rest,disjoint⟩ := List.nodup_append.mp nd
    intro q hq
    rcases List.mem_cons.mp hq with eq|hq
    · subst q
      rw [List.countP_eq_length_filter,←len]
      apply congrArg List.length
      apply filter_of_sublist first sub
      intro i hi
      rw [hit i (List.mem_append_left _ hi),List.mem_append]
      exact or_iff_left (fun e => disjoint i hi i (ts.subset e) rfl)
    · refine ih rest ht ?_ q hq
      intro i hi
      rw [hit i (List.mem_append_right _ hi),List.mem_append]
      exact or_iff_right (fun e => disjoint i (sub.subset e) i hi rfl)

private theorem selections_complete (f : Fin n → Bool)
    (ok : ∀ p ∈ ps, p.positions.countP f = p.quota) :
    (coordinates ps).filter f ∈ selections ps := by
  induction ps with
  | nil => exact List.mem_cons_self
  | cons p ps ih =>
    rw [coordinates,List.flatMap_cons,←coordinates,List.filter_append,selections]
    refine List.mem_flatMap.mpr ⟨_,ih (fun q hq => ok q (List.mem_cons_of_mem _ hq)),?_⟩
    refine List.mem_map.mpr ⟨_,mem_rows.mpr ⟨List.filter_sublist,?_⟩,rfl⟩
    rw [←List.countP_eq_length_filter]
    exact ok p List.mem_cons_self

theorem mem_sumProducts (nd : (coordinates ps).Nodup) (x : Index n) :
    x.val ∈ sumProducts (ps.map Part.piece) ↔ Realizes ps x := by
  rw [selections_map,List.mem_map]
  constructor
  · rintro ⟨is,mem,eq⟩
    have sub := selections_sub mem
    have hit (i : Fin n) : bitsOf x i = true ↔ i ∈ is := by
      rw [bitsOf,←eq,weights_bit (sub.nodup nd),decide_eq_true_eq]
    exact ⟨fun i hi => sub.subset ((hit i).mp hi),
      quotas nd mem (bitsOf x) (fun i _ => hit i)⟩
  · rintro ⟨all,ok⟩
    refine ⟨_,selections_complete (bitsOf x) ok,?_⟩
    rw [weights_sum (List.filter_sublist.nodup nd)]
    apply congrArg Fin.val
    apply index_ext
    intro i
    rw [mask_bit,Bool.eq_iff_iff,decide_eq_true_eq,List.mem_filter]
    exact ⟨And.right,fun hi => ⟨all _ hi,hi⟩⟩

end MSSC.Covering.Quota
