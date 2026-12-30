import Bulk
namespace Grundy.Pack
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {L X Y i j : Int} {t : Tree}
theorem box_legal (hL : L ≥ 3) (hX : Off L X) (hi : Box L i) (hj : Box L j) :
    (10*(2*L.toNat-1+2) ≤ X.toNat + 2*(i+10).toNat + (2*L.toNat-1)*(j+10).toNat ↔
      0 ≤ X+2*i+(2*L-1)*j) ∧
    (10*(2*L.toNat-1+2) ≤ X.toNat + (2*L.toNat-1)*(j+10).toNat + 2*(i+10).toNat ↔
      0 ≤ X+(2*L-1)*j+2*i) := by
  unfold Box at hi hj
  unfold Off at hX
  have a : (((2*L.toNat-1)*(j+10).toNat : Nat) : Int) = (2*L-1)*j + (2*L-1)*10 := by
    rw [Int.natCast_mul, show ((2*L.toNat-1 : Nat) : Int) = 2*L-1 by omega,
      Int.toNat_of_nonneg (by omega), Int.mul_add]
  generalize hg : (2*L.toNat-1)*(j+10).toNat = k at *
  omega


def DeadFree (L X Y i j : Int) :=
    0 ≤ X+2*i+(2*L-1)*j ∧ 0 ≤ Y+(2*L-1)*i+2*j

def addr (L X Y j : Int) :=
  pos (pitch L.toNat) (j+10).toNat X.toNat Y.toNat

def HasLaw (L : Int) (t : Tree) : Prop :=
  ∀ i, i < side L.toNat → checkRow L.toNat t i = true

theorem ijBound (h : Box L i) : (i+10).toNat < side L.toNat := by
  unfold Box lim at h
  unfold side
  omega

theorem xBound (h : Off L X) : X.toNat < nx L.toNat := by
  unfold Off at h
  unfold nx
  omega

theorem mask_spec (hl : 3 ≤ L) (ht : L ≤ 43) (hx : Off L X) (hy : Off L Y)
    (hi : Box L i) (hj : Box L j) :
    (live L.toNat (pitch L.toNat) (i+10).toNat).testBit (addr L X Y j) = true ↔
      DeadFree L X Y i j := by
  rw [addr, live_bit (fits (by omega) (by omega)) (xBound hx) (xBound hy) (ijBound hj)]
  exact and_congr (box_legal hl hx hi hj).1 (box_legal hl hy hj hi).2

theorem index_rules (hl : 3 ≤ L) (X Y i j : Int) :
    (DeadFree L X Y i j →
      atIndex L X Y i j = mex (atIndex L X Y (i-1) j) (atIndex L X Y i (j-1))
                                 (atIndex L X Y (i-1) (j-1))) ∧
    (¬DeadFree L X Y i j → atIndex L X Y i j = 4) := by
  unfold DeadFree atIndex
  rw [sg.eq_1]
  constructor
  · intro h
    rw [if_neg (by omega)]
    simp only [Int.mul_sub,Int.mul_one]
    congr 2 <;> omega
  · intro h
    rw [if_pos (by omega)]

theorem raw_bits (hl : 3 ≤ L) (ht : L ≤ 43) (r : HasLaw L t)
    (hx : Off L X) (hy : Off L Y) (hi : Box L i) (hj : Box L j) :
    (t.get (i+10).toNat).bits (addr L X Y j) = tag (atIndex L X Y i j) := by
  generalize hn : (i+j+20).toNat = n
  induction n using Nat.strongRecOn generalizing i j with
  | ind n ih =>
    have law' := r _ (ijBound hi)
    unfold checkRow law at law'
    rw [same_bit law',advance_bit]
    have me := mask_spec hl ht hx hy hi hj
    have rule := index_rules hl X Y i j
    by_cases ok : DeadFree L X Y i j
    · have si := strict_edge hl hy hj hi (by unfold DeadFree at ok; omega)
      have sj := strict_edge hl hx hi hj ok.1
      have pi : Box L (i-1) := by unfold Box at *; omega
      have pj : Box L (j-1) := by unfold Box at *; omega
      have aa := ih (i-1+j+20).toNat (by omega) pi hj rfl
      have bb := ih (i+(j-1)+20).toNat (by omega) hi pj rfl
      have ab := ih (i-1+(j-1)+20).toNat (by omega) pi pj rfl
      have v : addr L X Y j = addr L X Y (j-1) + sq (pitch L.toNat) := by
        unfold addr pos
        rw [show (j+10).toNat=(j-1+10).toNat+1 by omega,Nat.succ_mul]
        omega
      rw [me.mpr ok,show (i+10).toNat-1=(i-1+10).toNat by omega,
          left_bit _ (by omega : sq (pitch L.toNat) ≤ addr L X Y j),
          left_bit _ (by omega : sq (pitch L.toNat) ≤ addr L X Y j),
          show addr L X Y j - sq (pitch L.toNat) = addr L X Y (j-1) by omega,
          aa, bb, ab,active,rule.1 ok]
    · rw [Bool.eq_false_iff.mpr (mt me.mp ok),inactive,rule.2 ok]

theorem read_spec (hl : 3 ≤ L) (ht : L ≤ 43) (r : HasLaw L t)
    (hx : Off L X) (hy : Off L Y) (hi : Box L i) (hj : Box L j) :
    sampleAt L.toNat t X.toNat Y.toNat (i+10).toNat (j+10).toNat = atIndex L X Y i j := by
  have rule := index_rules hl X Y i j
  have a : atIndex L X Y i j ≤ 4 ∧ (DeadFree L X Y i j ↔ atIndex L X Y i j ≠ 4) := by
    by_cases h : DeadFree L X Y i j
    · rw [rule.1 h]
      have z := (mex_spec (atIndex L X Y (i-1) j) (atIndex L X Y i (j-1))
        (atIndex L X Y (i-1) (j-1))).1
      exact ⟨by omega,iff_of_true h (by omega)⟩
    · rw [rule.2 h]
      simp [h]
  exact decode a.1 (raw_bits hl ht r hx hy hi hj) ((mask_spec hl ht hx hy hi hj).trans a.2)
end Grundy.Pack
