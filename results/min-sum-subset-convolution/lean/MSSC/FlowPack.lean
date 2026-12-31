import MSSC.FlowPair
import MSSC.KronWidth

/-!
Free the first scratch register without discarding either of two signed
inputs. The signs are remembered by control flow. After the last use of
the second magnitude, its register supplies the tag and then zero, so
the same register also serves as the unconditional return guard.
-/
namespace MSSC.RAM.Flow.Pack

private def leaf (i j : Nat) (mix offset : Bin) (tag : Nat) : Cmd :=
  .seq (.op (mix.op i i j))
    (.seq (.op (.mul i i i))
    (.seq (.op (offset.op i i j))
    (.seq (.op (.add i i i))
    (.seq (.op (.add i i i))
    (.seq (.op (.literal j tag))
    (.seq (.op (.add i i j))
          (.op (.literal j 0))))))))

/-- Store the reversible pair at i and free j. The sign tests treat
zero as nonpositive, in agreement with the encoding. -/
def compress (i j : Nat) : Cmd :=
  .branch i j
    (.branch j j (leaf i j .add .add 3) (leaf i j .sub .sub 2))
    (.branch j j (leaf i j .sub .add 1) (leaf i j .add .sub 0))

variable {H W i j w : Nat} {m : Mem}

private theorem overwrite (m : Mem) (i : Nat) (x y : Int) :
    write (write m i x) i y = write m i y := by
  funext a
  by_cases h : a = i <;> simp [write,h]

private theorem final_writes (m : Mem) (i j : Nat) (x tag y : Int) :
    write (write (write (write m i x) j tag) i y) j 0 = write (write m i y) j 0 := by
  funext a
  by_cases hj : a = j <;> by_cases hi : a = i <;> simp [write,hj,hi]

private theorem leaf_eval (ai : Addr H W i) (aj : Addr H W j) (ne : i ≠ j)
    (hx : (m i).natAbs ≤ 2^w) (hy : (m j).natAbs ≤ 2^w) (bits : 2*w+7 ≤ W)
    (mix offset : Bin) (tag : Nat)
    (mag : (mix.apply (m i) (m j)).natAbs = (m i).natAbs + (m j).natAbs)
    (addY : ∀ t : Int, offset.apply t (m j) = t + ((m j).natAbs : Int))
    (signs : tag = (if 0 < m i then 2 else 0) + (if 0 < m j then 1 else 0)) :
    Eval H W (leaf i j mix offset tag) m (write (write m i (pair (m i) (m j))) j 0) 8 := by
  let d := mix.apply (m i) (m j)
  let q := d.natAbs * d.natAbs
  let z := q + (m j).natAbs
  have encoded : pair (m i) (m j) = ((4*z + tag : Nat) : Int) := by
    simp only [pair,z,q,d,mag,signs,Nat.add_assoc]
  have bound : 4*z + tag ≤ 2^(2*w+5) := by
    have h := pair_bound hx hy
    rw [encoded,Int.natAbs_natCast] at h
    exact h
  have fit (u : Nat) (le : u ≤ 4*z+tag) : Data W (u : Int) := by
    apply Nat.le_trans (Kron.width_of_pow (m := 2*w+5) _) bits
    rw [Int.natAbs_natCast]
    exact Nat.le_trans le bound
  have small : d.natAbs ≤ q := by
    rw [show q = d.natAbs^2 from (Nat.pow_two _).symm]
    exact Nat.le_self_pow (by decide) _
  have fd : Data W d :=
    Nat.le_trans (Kron.width_of_pow (Nat.le_trans small
      (Nat.le_trans (show q ≤ 4*z+tag by omega) bound))) bits
  have e₁ := Eval.binary mix (m:=m) ai ai aj fd rfl
  have e₂ := Eval.binary .mul (m:=write m i d) ai ai ai (fit q (by omega))
    (by rw [Bin.apply,write_same]; exact Int.natAbs_mul_self.symm)
  rw [overwrite] at e₂
  have e₃ := Eval.binary offset (m:=write m i q) ai ai aj (fit z (by omega))
    (by rw [write_same,write_other ne.symm,addY]; exact (Int.natCast_add ..).symm)
  rw [overwrite] at e₃
  have e₄ := Eval.binary .add (m:=write m i z) ai ai ai (fit (2*z) (by omega))
    (by rw [Bin.apply,write_same,Nat.two_mul z,Int.natCast_add z z])
  rw [overwrite] at e₄
  have e₅ := Eval.binary .add (m:=write m i (2*z : Nat)) ai ai ai (fit (4*z) (by omega))
    (by rw [Bin.apply,write_same,show 4*z = 2*z+2*z by omega,Int.natCast_add])
  rw [overwrite] at e₅
  have e₆ := Eval.op (Single.literal (m:=write m i (4*z : Nat)) aj (fit tag (by omega)))
  have e₇ := Eval.binary .add (m:=write (write m i (4*z : Nat)) j tag)
    ai ai aj (fit (4*z+tag) (Nat.le_refl _))
    (by rw [Bin.apply,write_other ne,write_same,write_same,Int.natCast_add])
  have e₈ := Eval.op (Single.literal (x:=0)
    (m:=write (write (write m i (4*z : Nat)) j tag) i (4*z+tag : Nat))
    aj (fit 0 (Nat.zero_le _)))
  have total := e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (e₇.seq e₈))))))
  rw [final_writes] at total
  rw [encoded]
  exact total

theorem compress_eval (ai : Addr H W i) (aj : Addr H W j) (ne : i ≠ j)
    (hx : (m i).natAbs ≤ 2^w) (hy : (m j).natAbs ≤ 2^w) (bits : 2*w+7 ≤ W) :
    ∃ k, k ≤ 12 ∧ Eval H W (compress i j) m (write (write m i (pair (m i) (m j))) j 0) k := by
  have ret : write (write m i (pair (m i) (m j))) j 0 j ≤ 0 := by simp
  rw [compress]
  by_cases x : 0 < m i <;> by_cases y : 0 < m j
  · refine ⟨12, by decide, .thenPos ai x (.thenPos (k:=8) aj y ?_ aj ret) aj ret⟩
    apply leaf_eval ai aj ne hx hy bits
    · simp only [Bin.apply]; omega
    · intro t; simp only [Bin.apply]; omega
    · simp [x,y]
  · refine ⟨11, by decide, .thenPos ai x (.elseNonpos (k:=8) aj (Int.not_lt.mp y) ?_) aj ret⟩
    apply leaf_eval ai aj ne hx hy bits
    · simp only [Bin.apply]; omega
    · intro t; simp only [Bin.apply]; omega
    · simp [x,y]
  · refine ⟨11, by decide, .elseNonpos ai (Int.not_lt.mp x) (.thenPos (k:=8) aj y ?_ aj ret)⟩
    apply leaf_eval ai aj ne hx hy bits
    · simp only [Bin.apply]; omega
    · intro t; simp only [Bin.apply]; omega
    · simp [x,y]
  · refine ⟨10, by decide, .elseNonpos ai (Int.not_lt.mp x) (.elseNonpos (k:=8) aj (Int.not_lt.mp y) ?_)⟩
    apply leaf_eval ai aj ne hx hy bits
    · simp only [Bin.apply]; omega
    · intro t; simp only [Bin.apply]; omega
    · simp [x,y]

end MSSC.RAM.Flow.Pack
