import MSSC.TierCells

/-! A cell fixes the target and the observed part of the right
operand. The remaining right bits are in one-to-one correspondence
with the cuts of the cell, with one adjusted quota per slice. -/
namespace MSSC.Covering.Tier.Plan
open Mixed Join Quota

variable {n : Nat} (s : Plan n) {F : Fin n → Bool} {k : Label n} {x : Index n} {c : Cut n}

def freeRight (F : Fin n → Bool) (k : Label n) (i : Fin n) := !F i && bitsOf k.1 i

def fiberParts (F : Fin n → Bool) (k : Label n) := freeParts k.2 (freeRight F k) s.jp

def fiberRight (k : Label n) (x : Index n) :=
  mask (fun i => bitsOf k.2 i || bitsOf x i)

def fiberCut (k : Label n) (x : Index n) := unrecipient s.r (k.1,fiberRight k x)

def fiberValue (F : Fin n → Bool) (c : Cut n) :=
  mask (fun i => !F i && bitsOf (recipient s.r c).2 i)

theorem fiberParts_nd (F : Fin n → Bool) (k : Label n) :
    (coordinates (s.fiberParts F k)).Nodup :=
  freeParts_nodup _ _ (slices_nd (second s.r) s.hp s.len)

private theorem bits_mask (f : Fin n → Bool) (i : Fin n) : bitsOf (mask f) i = f i :=
  mask_bit f i

theorem fiber_key (hk : k ∈ s.cellKeys F) :
    Layer s.tp k.1 ∧
      ∀ i, bitsOf k.2 i = true → F i = true ∧ bitsOf k.1 i = true := by
  obtain ⟨c,hc,rfl⟩ := (s.mem_cellKeys F).mp hk
  refine ⟨((mem_layer s.r s.hp s.len (splitCuts_legal hc)).mp hc).1,?_⟩
  intro i hi
  simp only [cellKey,bits_mask,Bool.and_eq_true] at hi
  exact ⟨hi.1,(valid_bits _ _).mp (recipient_valid s.r c) i hi.2⟩

theorem mem_fiberPatterns (hk : k ∈ s.cellKeys F) (x : Index n) :
    x ∈ patterns (s.fiberParts F k) ↔ Supported (freeRight F k) x ∧ Layer s.jp (fiberRight k x) := by
  have cover (i : Fin n) (_ : freeRight F k i = true) : i ∈ coordinates s.jp :=
    slices_cover (second s.r) s.hp s.len i
  have off (i : Fin n) (hi : freeRight F k i = true) : bitsOf k.2 i = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    simp [freeRight,((s.fiber_key hk).2 i h).1] at hi
  have eq : bitsOf (fiberRight k x) = fun i => bitsOf k.2 i || bitsOf x i :=
    funext fun i => mask_bit _ i
  rw [mem_patterns (s.fiberParts_nd F k),fiberParts,realizes_freeParts cover off,Layer,eq]
  rfl

theorem fiberCut_spec (hk : k ∈ s.cellKeys F)
    (hx : x ∈ patterns (s.fiberParts F k)) :
    s.fiberCut k x ∈ s.cellCuts F k ∧ s.fiberValue F (s.fiberCut k x) = x := by
  obtain ⟨target,fixed⟩ := s.fiber_key hk
  obtain ⟨support,right⟩ := (s.mem_fiberPatterns hk x).mp hx
  have valid : Valid k.1 (fiberRight k x) := by
    apply (valid_bits _ _).mpr
    intro i hi
    rw [fiberRight,bits_mask,Bool.or_eq_true] at hi
    exact hi.elim (fun h => (fixed i h).2) (fun h => (Bool.and_eq_true _ _).mp (support i h) |>.2)
  have eq : recipient s.r (s.fiberCut k x) = (k.1,fiberRight k x) :=
    recipient_unrecipient s.r valid
  have bits (i : Fin n) : (F i && bitsOf (fiberRight k x) i) = bitsOf k.2 i ∧
      (!F i && bitsOf (fiberRight k x) i) = bitsOf x i := by
    have f := fixed i
    have u := support i
    rw [fiberRight,bits_mask]
    unfold freeRight at u
    cases h : F i <;> simp [h] at f u ⊢ <;> simp_all
  rw [s.mem_cellCuts F]
  refine ⟨⟨?_,?_⟩,?_⟩
  · apply (mem_layer s.r s.hp s.len (unrecipient_legal s.r (k.1,fiberRight k x))).mpr
    change Layer s.tp (recipient s.r (s.fiberCut k x)).1 ∧
      Layer s.jp (recipient s.r (s.fiberCut k x)).2
    rw [eq]
    exact ⟨target,right⟩
  · simp only [cellKey,eq]
    exact Prod.ext rfl (index_ext fun i => (mask_bit _ i).trans (bits i).1)
  · rw [fiberValue,eq]
    exact index_ext fun i => (mask_bit _ i).trans (bits i).2

theorem fiberValue_spec (hc : c ∈ s.cellCuts F k) :
    s.fiberValue F c ∈ patterns (s.fiberParts F k) ∧ s.fiberCut k (s.fiberValue F c) = c := by
  obtain ⟨mem,rfl⟩ := (s.mem_cellCuts F).mp hc
  have hk := (s.mem_cellKeys F).mpr ⟨c,mem,rfl⟩
  have legal : Legal c := splitCuts_legal mem
  have right : fiberRight (s.cellKey F c) (s.fiberValue F c) = (recipient s.r c).2 := by
    apply index_ext
    intro i
    simp only [fiberRight,cellKey,fiberValue,mask_bit,bits_mask]
    cases F i <;> simp [bitsOf]
  constructor
  · rw [s.mem_fiberPatterns hk,right]
    refine ⟨?_,((mem_layer s.r s.hp s.len legal).mp mem).2⟩
    intro i hi
    rw [fiberValue,bits_mask,Bool.and_eq_true] at hi
    exact (Bool.and_eq_true _ _).mpr ⟨hi.1,(valid_bits _ _).mp (recipient_valid s.r c) _ hi.2⟩
  · rw [fiberCut,right]
    exact unrecipient_recipient s.r legal

theorem fiber_perm (hk : k ∈ s.cellKeys F) :
    (s.cellCuts F k).Perm ((patterns (s.fiberParts F k)).map (s.fiberCut k)) := by
  have nd : (patterns (s.fiberParts F k)).Nodup := by
    apply List.Pairwise.of_map (S:=Ne) Fin.val (fun _ _ ne eq => ne (congrArg _ eq))
    rw [patterns_values (s.fiberParts_nd F k)]
    exact sumProducts_nodup (s.fiberParts_nd F k)
  apply perm_of_nodup (s.cellCuts_nodup F k)
  · rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply nd.imp_of_mem
    intro x y hx hy ne eq
    apply ne
    rw [← (s.fiberCut_spec hk hx).2,eq,(s.fiberCut_spec hk hy).2]
  · intro c
    rw [List.mem_map]
    exact ⟨fun hc => ⟨_,s.fiberValue_spec hc⟩,fun ⟨x,hx,e⟩ => e ▸ (s.fiberCut_spec hk hx).1⟩

theorem fiber_size (hk : k ∈ s.cellKeys F) :
    (s.cellCuts F k).length = volume ((s.fiberParts F k).map Part.piece) := by
  rw [(s.fiber_perm hk).length_eq,List.length_map,patterns,List.length_map,sumProducts_length]

end MSSC.Covering.Tier.Plan
