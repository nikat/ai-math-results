import MSSC.FloorFilterRAM
import MSSC.FloorFilterScan
import MSSC.ExactScanRAM

/-! Decode an index of the square scan. This uses U from register 58.
Registers 59 and 60 receive a and q respectively. Register 3 holds one. -/

namespace MSSC.FloorFilter
open MSSC.RAM.Flow

variable {H W U i j : Nat} {m : Mem}

def decodeCmd (j : Nat) : Cmd :=
  .seq (.op (.sub 59 j 3))
  (.seq (.op (.div 59 59 58))
  (.seq (.op (.mul 60 58 59))
        (.op (.sub 60 j 60))))

theorem decode_eval (reg : Addr H W 60) (fits : Data W ((U*U : Nat) : Int))
    (one : m 3 = 1) (bound : m 58 = U) (idx : m j = i) (src : j < 59)
    (pos : 0 < i) (le : i ≤ U*U) :
    ∃ t, Eval H W (decodeCmd j) m t 4 ∧ t 59 = ↑(decode U i).2 ∧
      t 60 = ↑(decode U i).1 ∧ (∀ k, k ≠ 59 → k ≠ 60 → t k = m k) := by
  have r₃ : Addr H W 3 := reg.down (by decide)
  have r₅₈ : Addr H W 58 := reg.down (by decide)
  have r₅₉ : Addr H W 59 := reg.down (by decide)
  have rj : Addr H W j := reg.down (by omega)
  let a := (i-1)/U
  have small (x : Nat) (h : x ≤ i) : Data W (x : Int) :=
    data_of_bound fits (Nat.le_trans h le)
  have ax : U*a ≤ i := Nat.le_trans (Nat.mul_div_le (i-1) U) (by omega)
  let m₁ := write m 59 (i-1 : Nat)
  let m₂ := write m₁ 59 a
  let m₃ := write m₂ 60 (U*a : Nat)
  have e₁ := Eval.binary .sub (m:=m) r₅₉ rj r₃ (small (i-1) (by omega))
    (by rw [Bin.apply,idx,one,Int.natCast_sub (by omega)]; rfl)
  have e₂ := Eval.binary .div (m:=m₁) r₅₉ r₅₉ r₅₈
    (small a (Nat.le_trans (Nat.div_le_self _ _) (by omega)))
    (by simp [Bin.apply,m₁,write,a,Int.natCast_ediv,bound])
  have e₃ := Eval.binary .mul (m:=m₂) reg r₅₈ r₅₉ (small (U*a) ax)
    (by simp [Bin.apply,m₂,m₁,write,bound])
  have e₄ := Eval.binary .sub (m:=m₃) reg rj reg (small (i-U*a) (by omega)) (by
    rw [Bin.apply,Int.natCast_sub ax]
    simp [m₃,m₂,m₁,write,idx,show j ≠ 59 by omega,show j ≠ 60 by omega])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq e₄)),?_,write_same ..,?_⟩
  · simp [write,m₃,m₂,a,decode]
  · intro k u v
    simp [m₃,m₂,m₁,write,u,v]

def frame (A : Nat → Prop) (k : Nat) := (A k ∨ k = 58) ∧ k ≠ 59 ∧ k ≠ 60

/-- A scorer receives a positive modulus and a bounded multiplier.
Its output can be absent. It preserves the outer scan registers, U and
the caller's protected cells outside the working registers. -/
def Worker (c : Cmd) (f : Select.Choice → Option Nat) (U H W T : Nat)
    (A : Nat → Prop) (m : Mem) : Prop :=
  ∀ b, Inside U b → ∀ s : Mem, s 2 = 0 → s 3 = 1 → s 60 = b.1 → s 59 = b.2 →
    Exact.Frame (frame A) m s →
    ∃ t l, l ≤ T ∧ Eval H W c s t l ∧ t 54 = Exact.score (f b) ∧
      Data W (Exact.score (f b)) ∧ (∀ j, 50 ≤ j → j ≤ 53 → t j = s j) ∧
      Exact.Frame (frame A) m t

variable {T : Nat} {c : Cmd} {f : Select.Choice → Option Nat} {A : Nat → Prop}

theorem asScorer (worker : Worker c f U H W T A m)
    (reg : Addr H W 60) (fits : Data W ((U*U : Nat) : Int)) (bound : m 58 = U) :
    Exact.Scorer (.seq (decodeCmd 51) c) (fun i => f (decode U i)) (U*U) H W
      (4+T) (frame A) m := by
  intro i pos le u z o idx fr
  have size := (fr 58 ⟨.inr rfl,by decide,by decide⟩
    (by decide) (by decide) (by decide)).trans bound
  obtain ⟨s,run,a,q,keep⟩ := decode_eval reg fits o size idx (by decide) pos le
  have sframe : Exact.Frame (frame A) m s := by
    intro j hj x y p
    exact (keep j hj.2.1 hj.2.2).trans (fr j hj x y p)
  obtain ⟨t,l,cost,ev,out,data,ctrl,stable⟩ := worker _ (decode_spec pos le).1 s
    ((keep _ (by decide) (by decide)).trans z)
    ((keep _ (by decide) (by decide)).trans o) q a sframe
  exact ⟨t,4+l,by omega,run.seq ev,out,data,
    fun j x y => (ctrl j x y).trans (keep j (by omega) (by omega)),stable⟩

end MSSC.FloorFilter
