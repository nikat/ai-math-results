import MSSC.PackCoverageWord

/-! The two physical letter indices at address zero recover a common
prefix cell and complementary suffixes. The digit order for a product
of letters puts the first letter in its least significant bits. -/
namespace MSSC.Edition2.Dense.Pattern.Coverage
open Block Masks Covering Combinations MSSC.Edition2.Suffix

variable {m d r n : Nat} {p : Sheet m d r}

def letterA (p : Sheet m d r) (c : Fin p.cells) (u : Fin p.cuts) :=
  (p.wholeX (p.X (Mask.zeroAddr _) c u)).val

def letterB (p : Sheet m d r) (c : Fin p.cells) (u : Fin p.cuts) :=
  (p.wholeY (p.Y c u)).val

def letterT (p : Sheet m d r) (c : Fin p.cells) :=
  (put (p.order (p.split c)) ((p.cell c).I ^^^ (p.cell c).J) (2^d-1)).val

theorem shift_origin {D : Design} (s : Profile.Sample D) :
    s.sheet.shift (Mask.zeroAddr _) = 0 := by
  change RAM.Flow.Butterfly.offset (s.localZone.localMap s.r (Mask.zeroAddr _)) = 0
  rw [s.localZone.origin,Binary.zero_offset]

theorem addr_origin (t : Nat) (i : Fin n) : Little.addr t 0 i = Mask.zeroAddr t := by
  apply (Binary.offset_zero_iff _).mp
  rw [Little.addr,offset_unravel (Little.field _ _ i).isLt]
  simp [Little.field,Binary.part]

theorem letterA_eq (f : p.Format) (zero : p.shift (Mask.zeroAddr _) = 0)
    (c : Fin p.cells) (u : Fin p.cuts) :
    letterA p c u = (put (p.order (p.split c)) (p.cell c).I (p.U u)).val := by
  have e : p.donor (Mask.zeroAddr _) (p.cell c).I (p.cell c).J = (p.cell c).I := by
    simp only [Sheet.donor,Join.change,zero,Nat.zero_and,Nat.xor_zero]
  have wt : ones m (p.donor (Mask.zeroAddr _) (p.cell c).I (p.cell c).J) = p.L.need := by
    rw [e,(p.cell c).aI]
  have num : ones d (p.U u) = p.L.x - p.L.need := unrank_ones u.isLt
  rw [letterA,Sheet.X,p.cutX_spec _ _ (p.cell c).wI (p.cell c).wJ
    (Nat.add_sub_of_le f.front).symm wt num,e]

theorem letterB_eq (f : p.Format) (c : Fin p.cells) (u : Fin p.cuts) :
    letterB p c u = (put (p.order (p.split c)) (p.cell c).J (flip d (p.U u))).val := by
  have num : ones d (p.U u) = p.L.x - p.L.need := unrank_ones u.isLt
  rw [letterB,Sheet.Y,p.cutY_spec _ (p.cell c).wJ (p.cell c).aJ f.right num]

theorem binary_step (w : Nat) (x : Kron.Word (2^w) (n+1)) :
    Little.binary w x = (x 0).val + 2^w * Little.binary w (fun i : Fin n => x i.succ) := by
  rw [Little.binary,Little.step,Nat.add_comm]
  rfl

theorem binary_empty (w : Nat) (x : Kron.Word (2^w) 0) : Little.binary w x = 0 := by
  have h := Little.small w x
  rw [Nat.mul_zero,Nat.pow_zero] at h
  exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)

theorem x_step (c : p.Tests (n+1)) (u : p.Cuts (n+1)) :
    p.maskX (p.source 0 c u) = letterA p (c 0) (u 0) + 2^(m+d) *
      p.maskX (p.source 0 (fun i : Fin n => c i.succ) (fun i => u i.succ)) := by
  simp only [Sheet.maskX,Sheet.source,addr_origin]
  exact binary_step ..

theorem y_step (c : p.Tests (n+1)) (u : p.Cuts (n+1)) :
    p.maskY (p.partner c u) = letterB p (c 0) (u 0) + 2^(m+d) *
      p.maskY (p.partner (fun i : Fin n => c i.succ) (fun i => u i.succ)) :=
  binary_step ..

theorem z_step (c : p.Tests (n+1)) :
    p.maskZ c = letterT p (c 0) + 2^(m+d) * p.maskZ (fun i : Fin n => c i.succ) :=
  binary_step ..

end MSSC.Edition2.Dense.Pattern.Coverage
