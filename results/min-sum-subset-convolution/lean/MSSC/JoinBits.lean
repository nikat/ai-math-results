import MSSC.Donors

/-! Structural matching for a fixed mask address. The third class is
the complement of T. The suffix uses the same coordinates as the
prefix, with D zero on the suffix. The two fields of each structural
key occupy disjoint, known sets of coordinates. -/
namespace MSSC.Covering.Join
open Mask

variable {n : Nat}

/-- Unrestricted pairing of two n-bit masks. -/
def pack (A B : Index n) := A.val*2^n+B.val

theorem pack_lt (A B : Index n) : pack A B < 2^(2*n) := by
  rw [Nat.two_mul,Nat.pow_add]
  have h := Nat.mul_le_mul_right (2^n) A.isLt
  rw [Nat.succ_mul] at h
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left B.isLt _) h

theorem pack_eq (A B C D : Index n) : pack A B = pack C D ↔ A = C ∧ B = D := by
  constructor
  · intro h
    rw [pack,pack,Nat.mul_comm A.val,Nat.mul_comm C.val] at h
    have low := congrArg (fun m => m % 2^n) h
    rw [Nat.mul_add_mod,Nat.mul_add_mod,Nat.mod_eq_of_lt B.isLt,Nat.mod_eq_of_lt D.isLt] at low
    rw [low] at h
    exact ⟨Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_right_cancel h)),
      Fin.ext low⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem valid_bits (T J : Index n) :
    Valid T J ↔ ∀ i, bitsOf J i = true → bitsOf T i = true := by
  constructor
  · intro h i hj
    rw [Valid] at h
    have eq := congrArg (fun a : Nat => a.testBit i.val) h
    unfold bitsOf at *
    simpa only [Nat.testBit_and,hj,Bool.true_and] using eq
  · intro h
    let S : Index n := ⟨J.val &&& T.val,Nat.and_lt_two_pow _ T.isLt⟩
    suffices S = J from congrArg Fin.val this
    apply index_ext
    intro i
    simp only [S,Nat.testBit_and]
    unfold bitsOf at h
    cases e : J.val.testBit i.val
    · rfl
    · rw [h i e]; rfl

theorem other_bit {T J : Index n} (legal : Valid T J) (i : Fin n) :
    bitsOf (other T J) i = (bitsOf T i && !bitsOf J i) := by
  rw [Bool.eq_iff_iff]
  change (other T J).val.testBit i.val = true ↔ _
  rw [←encode_one (c:=(T,J)) legal]
  simp only [encode,bitsOf]
  cases J.val.testBit i.val <;> cases T.val.testBit i.val <;> decide

variable (m : MapSpec n) (a : Addr m.bits)

/-- Inside D, E agrees with the complement of T. Outside D, E
and that complement must be disjoint. -/
def left (E T : Index n) : Prop :=
  ∀ i, if m.D a i then bitsOf E i = !bitsOf T i
       else (bitsOf E i = true → bitsOf T i = true)

/-- Only moving addresses occur on the right. The guessed common
part must lie inside D and be disjoint from J. -/
def right (J K : Index n) : Prop :=
  ¬m.fixed J a ∧ ∀ i, bitsOf K i = true → m.D a i = true ∧ bitsOf J i = false

instance (E T : Index n) : Decidable (left m a E T) := by
  unfold left
  infer_instance

instance (J K : Index n) : Decidable (right m a J K) := by
  unfold right
  infer_instance

def common (E : Index n) := mask fun i => m.D a i && bitsOf E i

def free (E T : Index n) := mask fun i => !m.D a i && !bitsOf E i && bitsOf T i

def outside (J : Index n) := mask fun i => !m.D a i && bitsOf J i

def leftKey (E T : Index n) : Nat :=
  (mask fun i => if m.D a i then bitsOf E i else !bitsOf E i && bitsOf T i).val

def rightKey (J K : Index n) : Nat :=
  (mask fun i => if m.D a i then bitsOf K i else bitsOf J i).val

theorem leftKey_lt (E T : Index n) : leftKey m a E T < 2^n :=
  (mask fun i => if m.D a i then bitsOf E i else !bitsOf E i && bitsOf T i).isLt

theorem rightKey_lt (J K : Index n) : rightKey m a J K < 2^n :=
  (mask fun i => if m.D a i then bitsOf K i else bitsOf J i).isLt

private theorem mask_val (f g : Fin n → Bool) :
    (mask f).val = (mask g).val ↔ ∀ i, f i = g i := by
  constructor
  · intro h i
    rw [←mask_bit f i,←mask_bit g i,h]
  · intro h
    rw [funext h]

private theorem mask_eq (A : Index n) (f : Fin n → Bool) :
    A = mask f ↔ ∀ i, bitsOf A i = f i := by
  constructor
  · rintro rfl i
    exact mask_bit _ _
  · intro h
    exact index_ext fun i => (h i).trans (mask_bit _ _).symm

private theorem coord (d e t j k : Bool) :
    ((if d then e = !t else (e = true → t = true)) ∧
      (k = true → d = true ∧ j = false) ∧
      (if d then e else !e && t) = (if d then k else j)) ↔
    ((j = true → t = true) ∧ e = shiftBit (t && !j) j d ∧ k = (d && e)) := by
  revert d e t j k
  decide

theorem match_iff (E T J K : Index n) :
    left m a E T ∧ right m a J K ∧ leftKey m a E T = rightKey m a J K ↔
      Valid T J ∧ E = m.first (other T J) J a ∧ ¬m.fixed J a ∧ K = common m a E := by
  rw [left,right,leftKey,rightKey,mask_val,MapSpec.first,mask_eq,common,mask_eq]
  constructor
  · rintro ⟨hl,⟨hm,hr⟩,eq⟩
    have h (i : Fin n) := (coord (m.D a i) (bitsOf E i) (bitsOf T i)
      (bitsOf J i) (bitsOf K i)).mp ⟨hl i,hr i,eq i⟩
    have legal := (valid_bits T J).mpr fun i => (h i).1
    refine ⟨legal,?_,hm,fun i => (h i).2.2⟩
    intro i
    rw [shift,other_bit legal]
    exact (h i).2.1
  · rintro ⟨legal,he,hm,hk⟩
    have h (i : Fin n) := (coord (m.D a i) (bitsOf E i) (bitsOf T i)
      (bitsOf J i) (bitsOf K i)).mpr ⟨(valid_bits T J).mp legal i,
        by rw [←other_bit legal]; exact he i,hk i⟩
    exact ⟨fun i => (h i).1,⟨hm,fun i => (h i).2.1⟩,fun i => (h i).2.2⟩

private theorem fields (d e t j k : Bool) (ok : k = true → d = true ∧ j = false) :
    (if d then e else !e && t) = (if d then k else j) ↔
      k = (d && e) ∧ (!d && !e && t) = (!d && j) := by
  revert d e t j k
  decide

/-- Equality of the short keys is precisely equality of both fields.
The right support check is independent of the left record. -/
theorem keys_iff (E T J K : Index n) (h : right m a J K) :
    leftKey m a E T = rightKey m a J K ↔
      common m a E = K ∧ free m a E T = outside m a J := by
  rw [leftKey,rightKey,mask_val,eq_comm (a:=common m a E),common,mask_eq,free,outside,
    ←Fin.val_inj,mask_val]
  have f (i : Fin n) := fields (m.D a i) (bitsOf E i) (bitsOf T i)
    (bitsOf J i) (bitsOf K i) (h.2 i)
  exact ⟨fun eq => ⟨fun i => ((f i).mp (eq i)).1,fun i => ((f i).mp (eq i)).2⟩,
    fun p i => (f i).mpr ⟨p.1 i,p.2 i⟩⟩

theorem packed_iff (E T J K : Index n) (h : right m a J K) :
    leftKey m a E T = rightKey m a J K ↔
      pack (common m a E) (free m a E T) = pack K (outside m a J) := by
  rw [pack_eq,keys_iff m a E T J K h]

/-- Each moving recipient contributes exactly one pair of records
for this address, even if other addresses generate the same donor. -/
theorem unique_match (T J : Index n) (legal : Valid T J) (moving : ¬m.fixed J a) :
    let E := m.first (other T J) J a
    let K := common m a E
    left m a E T ∧ right m a J K ∧ leftKey m a E T = rightKey m a J K ∧
      ∀ E' K', left m a E' T → right m a J K' → leftKey m a E' T = rightKey m a J K' →
        E' = E ∧ K' = K := by
  dsimp only
  obtain ⟨l,r,eq⟩ := (match_iff m a (m.first (other T J) J a) T J _).mpr
    ⟨legal,rfl,moving,rfl⟩
  refine ⟨l,r,eq,?_⟩
  intro E' K' l' r' eq'
  obtain ⟨_,he,_,hk⟩ := (match_iff m a E' T J K').mp ⟨l',r',eq'⟩
  exact ⟨he,hk.trans (congrArg (common m a) he)⟩

end MSSC.Covering.Join
