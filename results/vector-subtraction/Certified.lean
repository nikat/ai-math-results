import Sound
namespace Grundy.Pack
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {L X Y i j : Int} {t : Tree}
def Verified (L : Int) (t : Tree) := batch (testAll L.toNat t) 0 (side L.toNat) = true

theorem checks (v : Verified L t) (i : Nat) (hi : i < side L.toNat) :
    ((checkRow L.toNat t i = true ∧ testA L.toNat t i = true) ∧ testB L.toNat t i = true) ∧
    testFail L.toNat t i = true := by
  have h := batch_spec v i (Nat.zero_le _) (by omega)
  simpa only [testAll,Bool.and_eq_true] using h

theorem has_law (v : Verified L t) : HasLaw L t :=
  fun i hi => (checks v i hi).1.1.1

theorem shift_read {l x y i j u v : Nat} (m : Nat)
    (a : (frame l t i).agree ((frame l t u).right (v*sq (pitch l))) m = true)
    (b : m.testBit (pos (pitch l) j x y) = true) :
    sampleAt l t x y i j = sampleAt l t x y u (j+v) := by
  have h := Frame.eq_of a b
  rw [Frame.shift] at h
  unfold sampleAt
  rw [h]
  congr 1
  unfold pos
  rw [Nat.add_mul]
  omega

theorem window_of (hl : 3 ≤ L) (ht : L ≤ 41) (v : Verified L t) : Window L := by
  intro X Y i j hx hy hi hj
  have hf := fits (by omega : 3 ≤ L.toNat) (by omega)
  have xu := xBound hx
  have yu := xBound hy
  have hi' := ijBound hi
  have hj' := ijBound hj
  have guard := guardX_bit hf xu yu hj'
  have e := checks v _ hi'
  have r := has_law v
  have ht' : L ≤ 43 := by omega
  have src := read_spec hl ht' r hx hy hi hj
  have iu := hi.1
  have ju := hj.1
  have a := hx.1
  have b := hy.1
  have diag (ok : i ≤ 2*L+3 ∧ j ≤ 4) :
      sampleAt L.toNat t X.toNat Y.toNat ((i+10).toNat+(2*L.toNat+2))
          ((j+10).toNat+(2*L.toNat+2)) = atIndex L X Y (i+(2*L+2)) (j+(2*L+2)) := by
    have dst := read_spec hl ht' r hx hy (show Box L (i+(2*L+2)) by unfold Box lim; omega)
      (show Box L (j+(2*L+2)) by unfold Box lim; omega)
    rw [show (i+(2*L+2)+10).toNat=(i+10).toNat+(2*L.toNat+2) by omega,
      show (j+(2*L+2)+10).toNat=(j+10).toNat+(2*L.toNat+2) by omega] at dst
    exact dst
  refine ⟨?_,?_,?_⟩
  · intro top edge g live0
    have p := e.1.1.2
    have bound : (i+10).toNat+2*L.toNat < side L.toNat := by
      unfold side; omega
    simp only [testA,if_pos bound] at p
    have mask := aMask_bit hf xu yu (i:=(i+10).toNat) (j:=(j+10).toNat) (by unfold condA at g; omega)
    have ed := edgeMask_bit hf xu yu (i:=(i+10).toNat) (j:=(j+10).toNat)
      (by unfold edgeA at edge; unfold condA at g; omega)
    have live' := (mask_spec hl ht' hx hy hi hj).mpr (by
      apply Classical.byContradiction; intro bad
      exact live0 ((index_rules hl X Y i j).2 bad))
    unfold addr at live'
    have tr := shift_read (x:=X.toNat) (y:=Y.toNat) (j:=(j+10).toNat) _ p
      (by simp only [Nat.testBit_and,frame,mask,ed,live',guard,Bool.and_self])
    have dst := read_spec hl ht' r hx hy (show Box L (i+2*L) by unfold Box lim; omega)
      (show Box L (j+2) by unfold condA at g; unfold Box lim; omega)
    rw [show (i+2*L+10).toNat=(i+10).toNat+2*L.toNat by omega,
      show (j+2+10).toNat=(j+10).toNat+2 by omega] at dst
    exact src.symm.trans (tr.trans dst)
  · intro edge g
    have p := e.1.2
    unfold condB at g
    have bound : 10 ≤ (i+10).toNat ∧ (i+10).toNat ≤ 2*L.toNat+13 := by omega
    simp only [testB,if_pos bound] at p
    have mask := bMask_bit hf xu yu (i:=(i+10).toNat) (j:=(j+10).toNat) (by omega)
    have tr := shift_read (x:=X.toNat) (y:=Y.toNat) (j:=(j+10).toNat) _ p
      (by simp only [Nat.testBit_and,mask,guard,Bool.and_self])
    exact src.symm.trans (tr.trans (diag (by omega)))
  · intro xx yy bad
    have p := e.2
    unfold failsB at bad
    have col : failColumn L.toNat (i+10).toNat = (j+10).toNat := by
      unfold failColumn; split <;> (try split) <;> omega
    simp only [testFail,col,if_neg (by omega : ¬ (j+10).toNat=0), bne_iff_ne] at p
    rw [←src,←diag (by omega),show X.toNat=2*L.toNat-2 by omega,show Y.toNat=2 by omega]
    exact p

theorem read_value {a b c d n : Nat} (hl : 3 ≤ L) (ht : L ≤ 43) (r : HasLaw L t)
    (val : sampleAt L.toNat t a b c d = n)
    (hx : Off L X) (hy : Off L Y) (hi : Box L i) (hj : Box L j)
    (ex : X.toNat = a) (ey : Y.toNat = b)
    (ei : (i+10).toNat = c) (ej : (j+10).toNat = d) : atIndex L X Y i j = n := by
  rw [← read_spec hl ht r hx hy hi hj,ex,ey,ei,ej,val]

theorem witness_of (hl : 3 ≤ L) (ht : L ≤ 41) (v : Verified L t)
    (h : corners L.toNat t = true) : Witness L := by
  simp only [corners,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := h
  have r := has_law v
  have ht' : L ≤ 43 := by omega
  refine ⟨read_value hl ht' r a ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    read_value hl ht' r b ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    read_value hl ht' r c ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    read_value hl ht' r d ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
    (try simp only [Off,Box,lim]) <;> omega
end Grundy.Pack
