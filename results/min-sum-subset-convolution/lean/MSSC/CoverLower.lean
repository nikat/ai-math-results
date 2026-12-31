import MSSC.CutCover

/-!
Coverage puts a lower bound on the total number of placements. Summing
the disjoint histogram classes proves the exact number of cuts and the
obstruction to traversing every occurrence in a fast implementation.
-/
namespace MSSC.Covering

theorem unorder_read_list {n : Nat} {p : List Nat} (hp : (List.range n).Perm p)
    {w : List Tint} (len : w.length = n) :
    List.ofFn (unorder n p (readOrder p w)) = w := by
  subst n
  let f : Word w.length := fun i => w[i.val]
  have e : List.ofFn f = w := List.ofFn_getElem
  have u := unorder_readOrder hp f
  rw [e] at u
  rw [u,e]

theorem Family.lower {B : Shape} (F : Family B) :
    classCount B.flatten ≤ F.orders.length * partCount B := by
  let back := fun p y => List.ofFn (unorder B.flatten.length p y)
  have sub : typeWords B.flatten ⊆ F.orders.flatMap (fun p => (placementWords B).map (back p)) := by
    intro w hw
    have h := mem_typeWords.mp hw
    obtain ⟨p,hp,ok⟩ := F.covers w h
    exact List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr
      ⟨readOrder p w, mem_placementWords.mpr ok, unorder_read_list (F.valid p hp) h.length_eq⟩⟩
  have bound := (nodup_typeWords B.flatten).length_le_of_subset sub
  rw [map_product_length, placementWords_length] at bound
  rw [classCount_eq]
  exact bound

private def byType (n : Nat) := (histograms n).flatMap typeWords

private theorem mem_byType {n : Nat} {w : List Tint} : w ∈ byType n ↔ w.length = n := by
  constructor
  · intro h
    obtain ⟨q,hq,hw⟩ := List.mem_flatMap.mp h
    exact (mem_typeWords.mp hw).length_eq.trans (histogram_size hq)
  · intro eq
    subst n
    exact List.mem_flatMap.mpr ⟨_,canonical_mem w,mem_typeWords.mpr (canonical_perm w)⟩

private theorem distinct_classes {n : Nat} (qs : Shape) (uniq : qs.Nodup)
    (sub : qs ⊆ histograms n) : (qs.flatMap typeWords).Nodup := by
  induction qs with
  | nil => exact List.nodup_nil
  | cons q qs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp uniq
    have rest : qs ⊆ histograms n := fun _ h => sub (List.mem_cons_of_mem _ h)
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨nodup_typeWords _,ih tail rest,?_⟩
    intro u hu v hv eq
    subst v
    obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp hv
    have left := histogram_unique (sub List.mem_cons_self) (mem_typeWords.mp hu)
    have right := histogram_unique (rest hr) (mem_typeWords.mp h)
    exact absent ((right.symm.trans left) ▸ hr)

private theorem nodup_byType (n : Nat) : (byType n).Nodup :=
  distinct_classes _ (histograms_nodup n) (fun _ h => h)

private def extendType (n : Nat) :=
  ([0,1,2] : List Tint).flatMap fun c => (byType n).map (List.cons c)

private theorem mem_extendType {n : Nat} {w : List Tint} :
    w ∈ extendType n ↔ w.length = n+1 := by
  cases w with
  | nil => simp [extendType]
  | cons c w =>
    change Fin 3 at c
    have cases : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    rcases cases with rfl|rfl|rfl <;> simp [extendType, mem_byType]

private theorem nodup_extendType (n : Nat) : (extendType n).Nodup := by
  have distinct (cs : List Tint) (h : cs.Nodup) :
      (cs.flatMap fun c => (byType n).map (List.cons c)).Nodup := by
    induction cs with
    | nil => exact List.nodup_nil
    | cons c cs ih =>
      obtain ⟨absent,tail⟩ := List.nodup_cons.mp h
      rw [List.flatMap_cons,List.nodup_append]
      refine ⟨(nodup_byType n).map (List.cons c) (fun _ _ ne he => ne (List.cons.inj he).2),
        ih tail,?_⟩
      intro u hu v hv eq
      obtain ⟨d,hd,hv⟩ := List.mem_flatMap.mp hv
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hv
      exact absent ((List.cons.inj eq).1.symm ▸ hd)
  exact distinct _ (by decide)

private theorem byType_length (n : Nat) : (byType n).length = 3^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have forward : byType (n+1) ⊆ extendType n :=
      fun _ h => mem_extendType.mpr (mem_byType.mp h)
    have backward : extendType n ⊆ byType (n+1) :=
      fun _ h => mem_byType.mpr (mem_extendType.mp h)
    have eq := Nat.le_antisymm ((nodup_byType _).length_le_of_subset forward)
      ((nodup_extendType _).length_le_of_subset backward)
    rw [eq,extendType,map_product_length,ih,Nat.pow_succ,Nat.mul_comm]
    rfl

theorem classCount_sum (n : Nat) : ((histograms n).map classCount).sum = 3^n := by
  rw [List.map_congr_left (f := classCount) (g := fun q => (typeWords q).length) (fun q _ => classCount_eq q)]
  simpa only [byType, List.length_flatMap] using byType_length n

private theorem sum_le_mapped {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    exact Nat.add_le_add (h x) ih

/-- The lower bound applies to the length of the explicit flattened list,
without asserting any lower bound for computing with implicit cells. -/
theorem buildCover_lower (n : Nat) (design : ∀ q : List Tint, Layout q) :
    3^n ≤ (buildCover n design).groups.flatten.length := by
  rw [buildCover_occurrences, ← classCount_sum]
  apply sum_le_mapped
  intro q
  rw [classCount_perm (design q).profile]
  exact (design q).family.lower

end MSSC.Covering
