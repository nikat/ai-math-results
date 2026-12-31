import MSSC.RadixInit
import MSSC.RadixFill
import MSSC.RadixScan
import MSSC.RadixConvolve

/-! Initialize the shared registers and fill two adjacent cubes in
the order expected by the transform. -/
namespace MSSC.RAM.Flow.Radix
open Butterfly

def charge (n k : Nat) := 2^n*(48*n+16*k+131)+4

def prepare : Cmd := .seq Radix.initCode (.seq (scan 41 44 encode) (scan 42 43 encode))

variable {n β k H W : Nat} {m t : Mem} {f g : Table n}

theorem scaled_frame (h : Scale.Scaled β k f g m)
    (eq : ∀ j, j < 2 ∨ j = 8 ∨ j = 9 ∨ 64 ≤ j ∧ j < work n → t j = m j) :
    Scale.Scaled β k f g t := by
  have room := Pack.base_room n
  refine ⟨Scale.preserve h.toCurrent (fun j hj => eq j (by unfold work; omega)),?_,?_⟩
  · intro i
    have := i.isLt
    exact (eq _ (by unfold work Scale.start; omega)).trans (h.lword i)
  · intro i
    have := i.isLt
    exact (eq _ (by unfold work Scale.start; omega)).trans (h.rword i)

theorem prepare_eval (cur : Scale.Scaled β k f g m)
    (high : 256*2^n ≤ H) (bits : 3*n+2*payload n k+14 ≤ W) :
    ∃ t l, l ≤ 16*n+4*k+100+2*charge n k ∧ Eval H W prepare m t l ∧
      Base n k t ∧ Pointers n t ∧ Scale.Scaled β k f g t ∧
      Holds t (work n+2^n) (encoded β k f) ∧ Holds t (work n) (encoded β k g) := by
  obtain ⟨s,l,cap,init,base,pts,save⟩ := init_eval cur.arrays.size cur.level high bits
  have first : Scale.Scaled β k f g s := scaled_frame cur (fun j hj => save j (by omega))
  have room := Pack.base_room n
  have far : 64 ≤ Scale.start n := by unfold Scale.start; omega
  have sep : Scale.start n+2^n+2^n = work n := by unfold work; omega
  have last := Radix.last_addr n high (W:=W) (by omega)
  have reg := last.down (j:=44) (by omega)
  have num := last.down (j:=2^n) (by omega)
  obtain ⟨u,l₁,c₁,ev₁,base₁,h₁,k₁⟩ := scan_eval
    (fill_action first.lword far (by omega) last high bits)
    base pts.len pts.f pts.high (by decide) (by decide) (by decide) (by decide)
    reg num (last.down (by omega)) (last.down (by omega))
  have second : Scale.Scaled β k f g u := scaled_frame first
    (fun j hj => k₁ j (by unfold Saved Stable; omega) (fill_miss β k f (by omega)))
  have pts₁ : Pointers n u := pts.frame
    (fun j hj hj' => k₁ j (by unfold Saved Stable; omega) (fill_miss β k f (by omega)))
  have last' := last.down (j:=work n+2^n) (by omega)
  obtain ⟨t,l₂,c₂,ev₂,base₂,h₂,k₂⟩ := scan_eval
    (fill_action second.rword (by omega) (by omega) last' high bits)
    base₁ pts₁.len pts₁.g pts₁.low (by decide) (by decide) (by decide) (by decide)
    reg num (last.down (by omega)) (last.down (by omega))
  have pts₂ : Pointers n t := pts₁.frame
    (fun j hj hj' => k₂ j (by unfold Saved Stable; omega) (fill_miss β k g (by omega)))
  have third : Scale.Scaled β k f g t := scaled_frame second
    (fun j hj => k₂ j (by unfold Saved Stable; omega) (fill_miss β k g (by omega)))
  refine ⟨_,_,?_,init.seq (ev₁.seq ev₂),base₂,pts₂,third,?_,fill_holds (by omega) h₂⟩
  · change l₁ ≤ charge n k at c₁
    change l₂ ≤ charge n k at c₂
    omega
  · exact (fill_holds (by omega) h₁).frame
      (fun j hj _ => k₂ j (by unfold Saved Stable; omega) (fill_miss β k g (by omega)))

end MSSC.RAM.Flow.Radix
