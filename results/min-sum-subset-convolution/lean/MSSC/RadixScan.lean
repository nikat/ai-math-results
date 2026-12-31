import MSSC.RadixLoop

/-! Invoke a scan with the shared length in register 38. -/
namespace MSSC.RAM.Flow.Radix
open Butterfly

def scan (x y : Nat) (c : Cmd) : Cmd :=
  .seq (.op (.add 23 x 2))
  (.seq (.op (.add 24 y 2))
  (.seq (.op (.add 26 38 2)) (scanLoop c)))

def Saved (j : Nat) := Stable j ∧ j ≠ 23 ∧ j ≠ 24

theorem scan_eval {n k p q H W T x y : Nat} {m : Mem} {s : Spec n} {c : Cmd}
    (worker : Action s c k p q H W T m) (base : Base n k m)
    (len : m 38 = ↑(2^n : Nat)) (src : m x = p) (dst : m y = q)
    (_xx : 38 ≤ x) (ax : x ≤ 44) (yy : 38 ≤ y) (ay : y ≤ 44)
    (reg : Addr H W 44) (num : Addr H W (2^n)) (pa : Addr H W p) (qa : Addr H W q) :
    ∃ t l, l ≤ 2^n*(T+3)+4 ∧ Eval H W (scan x y c) m t l ∧
      Base n k t ∧ (∀ a j, s.cells a j → t j = s.val a j) ∧
      (∀ j, Saved j → (∀ a, ¬ s.cells a j) → t j = m j) := by
  have r₂ := reg.down (j:=2) (by decide)
  have r₂₆ := reg.down (j:=26) (by decide)
  let s₁ := write m 23 p
  let s₂ := write s₁ 24 q
  let s₃ := write s₂ 26 ((2^n : Nat) : Int)
  have load₁ := Eval.binary .add (m:=m) (reg.down (j:=23) (by decide))
    (reg.down ax) r₂ pa.data (by simp [Bin.apply,src,base.z])
  have load₂ := Eval.binary .add (m:=s₁) (reg.down (j:=24) (by decide))
    (reg.down ay) r₂ qa.data (by simp [s₁,write,Bin.apply,dst,base.z,show y ≠ 23 by omega])
  have count := Eval.binary .add (m:=s₂) r₂₆ (reg.down (j:=38) (by decide))
    r₂ num.data (by simp [s₂,s₁,write,Bin.apply,len,base.z])
  have same (j : Nat) (hj : Saved j) : s₃ j = m j := by
    unfold s₃ s₂ s₁
    unfold Saved Stable at hj
    rw [write_other (by omega),write_other (by omega),write_other (by omega)]
  have cur : Cursor n k p q s₃ :=
    ⟨base.frame (fun j hj => same j (by unfold Saved Stable; omega)),
      by simp [s₃,s₂,s₁,write],by simp [s₃,s₂,write]⟩
  obtain ⟨t,l,cap,ev,out,keep⟩ := scanLoop_eval worker cur (show s₃ 26 = ↑(2^n : Nat)
    from write_same ..) (Nat.le_refl _) (fun j hj _ => same j (by unfold Saved Stable; omega))
    r₂₆ num
  have frame (j : Nat) (hj : Saved j) (miss : ∀ a, ¬ s.cells a j) : t j = m j :=
    (keep _ hj.1 (fun a _ => miss a)).trans (same _ hj)
  refine ⟨_,_,by omega,load₁.seq (load₂.seq (count.seq ev)),base.frame ?_,
    fun a => out a (offset_lt a),frame⟩
  intro j hj
  exact frame j (by unfold Saved Stable; omega) (fun a bad => by have := s.far a j bad; omega)

end MSSC.RAM.Flow.Radix
