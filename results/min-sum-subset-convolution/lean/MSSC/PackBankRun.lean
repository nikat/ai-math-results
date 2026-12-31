import MSSC.PackBankLayout
import MSSC.PackRebaseCmd

/-! Compute one cyclic tensor product in the caller's heap. The
input bound B covers the number of records and the bit size of
each signed entry. -/
namespace MSSC.Edition2.CyclicBank
open RAM RAM.Flow Kron RAM.Flow.MosaicK FuseK DonorK RingK BankK

variable {a₁ b c K J digit a m H B W : Nat}
    {Z : CyclicBank.Plan a₁ b c K J digit} {p : Task a₁ b} {mem : Mem}

theorem Stream.source {pos : 0 < K} {pad : Fin a} {d i sp len : Nat}
    {xs : List (Suffix.Record a m)} (h : Stream pos pad d xs mem i p.base B)
    (slot : Addr H W p.base)
    (ptr : p.header mem K sp = ↑i) (count : p.header mem K len = ↑xs.length) :
    HistK.Source (p.header mem K) H W i sp len B B (points pos pad d xs) := by
  have lo := h.high
  have le := h.low
  exact ⟨ptr,by rwa [points_length],lo,slot.down (by rw [points_length];omega),
    HistK.stream_congr h.tape (fun j hj _ => p.header_far mem K j (by omega)),h.sound⟩

variable (Z p)
def depth (p : Task a b) := p.E+p.m+1
def degree := groupWidthDegree (combined 0 (factors Z.plan)).widthConstant 0 digit 1

def width (H B : Nat) := (depth p+(B+B)+2)^(degree Z) +
  (Z.δ*K*(p.m/K+1)+(p.m/K+1)+2) + (H.log2+2)

def duration (B : Nat) := 3*price Z.plan 0 digit 0 J (depth p) (B+B) p.m p.E p.D

variable {Z p}

theorem run (h : Ready Z p H B mem) :
    ∃ out, Done Z p mem out ∧ ∃ l, l ≤ duration Z p B ∧
      Eval H (width Z p H B) (scaledCall Z.plan 0 digit Z.δ) (p.header mem K) out l := by
  let W := width Z p H B
  have far : Addr H W (last Z p) := by
    refine ⟨h.space,?_⟩
    have top : Addr (H+1) W H := ⟨Nat.le_refl _,Nat.le_add_left ..⟩
    exact (top.down (Nat.le_of_lt h.space)).width
  have slot := far.down h.last_base
  have scale : Z.δ*K*(p.m/K+1)+(p.m/K+1)+2 ≤ W := by unfold W width;omega
  have power : Data W (↑(p.m/K+1:Nat)) :=
    Nat.le_trans (Nat.add_le_add_right (Nat.log2_le_self (p.m/K+1)) 2) (by omega)
  have input : B+B ≤ (depth p+(B+B)+2)^1 := by rw [Nat.pow_one];omega
  have limit : p.V ≤ (depth p+(B+B)+2)^0 * 2^p.E := by rw [Nat.pow_zero,Nat.one_mul,p.volume]; exact Nat.le_refl _
  have enough : (depth p+(B+B)+2)^(degree Z) ≤ W := Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)
  have size : p.m < depth p := by unfold depth;omega
  have bits : p.E ≤ depth p := by unfold depth;omega
  obtain ⟨out,l,time,ev,ans,_,_,ptr,safe⟩ := scaled_call_eval p.V (items K p.d p.xs)
    (items K p.d p.ys) Z.hk Z.one Z.ok (Suffix.layer_zero _ _ _) (Suffix.layer_zero _ _ _)
    (st:=p.header mem K) rfl (p.header_fit mem power) rfl rfl rfl h.start far
    Z.budget Z.hp Z.hq Z.hs Z.fits p.positive Z.div
    (h.left.source slot rfl rfl) (h.right.source slot rfl rfl)
    (.inl (by rw [items,List.length_map]; exact h.left.low))
    (.inl (by rw [items,List.length_map]; exact h.right.low))
    size bits limit input scale enough
  refine ⟨out,⟨ptr,?_,?_⟩,l,?_,ev⟩
  · intro z f hf hw w
    exact (ans z _ (Suffix.empty_weight _) _).trans
      (Suffix.answer_eq _ _ _ _ h.layerX h.layerY _ _ _ hf hw _)
  · intro j hj hi
    exact (safe j (by unfold kept;omega) hi).trans (p.header_far mem K j hj)
  · simp only [items,List.length_map] at time
    exact Nat.le_trans (Nat.le_add_right ..) time

end MSSC.Edition2.CyclicBank
