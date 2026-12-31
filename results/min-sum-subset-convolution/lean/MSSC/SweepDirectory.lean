import MSSC.SweepState

/-! Refresh the directory and split descriptors after collecting the
packet sums. The source tape includes a zero at the working address
x+2, which the moving reader itself need not preserve. -/
namespace MSSC.RAM.Flow.SweepK
open Covering Covering.Bundle ScoreK BundleK

def Avoid (R : Nat → Prop) (slots : List Nat) (j : Nat) := R j ∧ j ∉ slots

variable {H W d : Nat} {R : Nat → Prop} {slots ptrs : List Nat} {v t : Mem}

theorem directory_transfer (rd : Directory R v H W d ptrs)
    (away : ∀ j, d ≤ j → j < d+1+ptrs.length → j ∉ slots) (reg : 49 ∉ slots)
    (anc : Anchor (Avoid R slots) v t) : Directory R t H W d ptrs := by
  have same (j : Nat) (lo : d ≤ j) (hi : j < d+1+ptrs.length) : t j = v j :=
    anc j ⟨rd.static j lo hi,away j lo hi⟩
  exact ⟨rd.safe,(anc 49 ⟨rd.reg,reg⟩).trans rd.base,rd.reg,rd.low,rd.static,
    (same d (by omega) (by omega)).trans rd.len,
    QuotaK.tape_congr rd.read (fun j lo hi => same j (by omega) hi),rd.far⟩

variable {n β k q i j x a b : Nat} {p : Part n} {f g h : Table n}

theorem located_zero (rd : Located p β k f g h q i j H W R v x a b) : v (x+2) = 0 :=
  rd.source.2.1

theorem located_transfer (hn : 1 ≤ n) (rd : Located p β k f g h q i j H W R v x a b)
    (away : ∀ z, needs p i j x a z → z ∉ slots) (pad : t (x+2) = 0)
    (anc : Anchor (Avoid R slots) v t) : Located p β k f g h q i j H W R t x a b := by
  have same (z : Nat) (hz : needs p i j x a z) : t z = v z :=
    anc z ⟨(rd.need z hz).1,away z hz⟩
  refine ⟨prepared_transfer hn rd.axes (fun z hz => same z (.inl hz)),
    QuotaK.tape_congr rd.source ?_,QuotaK.tape_congr rd.gens ?_,
    StageK.get_params rd.params (fun z lo hi => same z (.inr (.inr (.inl ⟨lo,hi⟩)))),
    rd.low,rd.mid,rd.sep,rd.far,rd.need,rd.protect⟩
  · intro z lo hi
    rw [ShiftK.dataWords_length] at hi
    by_cases eq : z = x+2
    · rw [eq,pad,located_zero rd]
    apply same
    unfold needs
    rw [ShapeK.base_eq]
    omega
  · intro z lo hi
    rw [ShiftK.basis_length] at hi
    exact same z (.inr (.inl ⟨lo,hi⟩))

theorem located_transfer_iff (hn : 1 ≤ n) (rd : Located p β k f g h q i j H W R v x a b)
    (away : ∀ z, needs p i j x a z → z ∉ slots)
    (anc : Anchor (Avoid R slots) v t) :
    Located p β k f g h q i j H W R t x a b ↔ t (x+2) = 0 :=
  ⟨located_zero,fun pad => located_transfer hn rd away pad anc⟩

end MSSC.RAM.Flow.SweepK
