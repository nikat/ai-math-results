import MSSC.ButterflyProduct
import MSSC.ButterflyCuts
import MSSC.FlowCosts

/-! Start from two layered arrays and their pointer and dimension.
The same program works for every size and both layer weights. -/
namespace MSSC.RAM.Flow.Butterfly
open Suffix

def code := Cmd.seq initCode convolve

def cost (n : Nat) := 4*n+8+productSteps n

theorem cost_eq (n : Nat) :
    2 * cost n = 56*n + 27*n*2^n + 60*2^n + 4 := by
  have eq := steps_eq n 0
  simp only [Nat.add_zero] at eq
  rw [Nat.mul_assoc 9] at eq
  unfold cost productSteps
  rw [Nat.mul_assoc 27]
  omega

variable {n w v p H W : Nat} {x y : Cube n} {m : Mem}

theorem code_eval (hx : Holds m (p+2^n) x) (hy : Holds m p y) (sx : Small w x) (sy : Small v y)
    (pos : m 10 = p) (dim : m 15 = n)
    (far : 64 ≤ p) (last : Addr H W (p+2^n+2^n)) (bits : 3*n+w+v+2 ≤ W) :
    ∃ t, Eval H W code m t (cost n) ∧
      Holds t (p+2^n) (x.convolve y) ∧ Holds t p y.zeta ∧
      (∀ j, (j < 2 ∨ 3 < j ∧ j < 10 ∨ j = 15 ∨ 22 < j) →
        (j < p ∨ p+2^n+2^n ≤ j) → t j = m j) := by
  obtain ⟨s,start,reg,keep⟩ := init_eval pos dim far (last.down (Nat.le_add_right ..))
  have a := hx.frame (t:=s) (fun j hj _ => keep j (by omega))
  have b := hy.frame (t:=s) (fun j hj _ => keep j (by omega))
  obtain ⟨t,run,_,hi,lo,out⟩ := convolve_eval a b sx sy reg
    ((keep 15 (by omega)).trans dim) far last bits
  exact ⟨_,start.seq run,hi,lo,fun j hj away =>
    (out j (by unfold Untouched; omega) away).trans (keep _ (by omega))⟩

def slice (u : Nat) (f : Table n) := Cube.init n (layer u (fun a => f (ix a)))

theorem slice_small {u : Nat} {f : Table n} (h : ∀ i, (f i).natAbs ≤ 2^w) :
    Small w (slice u f) := by
  intro i
  rw [slice,Cube.atMask_init,layer]
  split
  · exact h _
  · exact Nat.zero_le _

theorem cuts_eval {u r : Nat} {f g : Table n}
    (hx : Holds m (p+2^n) (slice u f)) (hy : Holds m p (slice r g))
    (hf : ∀ i, (f i).natAbs ≤ 2^w) (hg : ∀ i, (g i).natAbs ≤ 2^v)
    (pos : m 10 = p) (dim : m 15 = n)
    (far : 64 ≤ p) (last : Addr H W (p+2^n+2^n)) (bits : 3*n+w+v+2 ≤ W) :
    ∃ t, Eval H W code m t (cost n) ∧
      (∀ s : Mask.Addr n, weight s = u+r →
        t (p+2^n+offset s) = cutSum u r (fun a => f (ix a)) (fun b => g (ix b)) s) ∧
      (∀ s : Mask.Addr n, weight s = u+r → (∀ i, 0 ≤ f i) → (∀ i, 0 ≤ g i) →
        (0 < t (p+2^n+offset s) ↔ Supported u r f g (ix s))) := by
  obtain ⟨t,ev,out,_,_⟩ := code_eval hx hy (slice_small hf) (slice_small hg)
    pos dim far last bits
  have exactSum (s : Mask.Addr n) (hs : weight s = u+r) :=
    (out s).trans (suffix_correct u r _ _ s hs)
  refine ⟨_,ev,exactSum,?_⟩
  intro s hs l h
  rw [exactSum s hs]
  exact cut_support u r l h s

theorem cuts_run {u r pc : Nat} {f g : Table n} {program : Program} {s : State}
    (contains : Contains program pc (code.emit pc)) (entry : At H W pc m s)
    (hx : Holds m (p+2^n) (slice u f)) (hy : Holds m p (slice r g))
    (hf : ∀ i, (f i).natAbs ≤ 2^w) (hg : ∀ i, (g i).natAbs ≤ 2^v)
    (pos : m 10 = p) (dim : m 15 = n)
    (far : 64 ≤ p) (last : Addr H W (p+2^n+2^n)) (bits : 3*n+w+v+2 ≤ W) :
    let t := run program s (cost n)
    t.pc = pc+code.size ∧ t.halted = false ∧ t.elapsed ≤ s.elapsed+cost n*W^2 ∧
      space t ≤ H*W ∧ t.high ≤ H ∧ t.width ≤ W ∧
      ∀ a : Mask.Addr n, weight a = u+r →
        t.mem (p+2^n+offset a) = cutSum u r (fun a => f (ix a)) (fun b => g (ix b)) a := by
  obtain ⟨t,ev,out,_⟩ := cuts_eval hx hy hf hg pos dim far last bits
  obtain ⟨done,time,mem⟩ := ev.cost contains entry
  refine ⟨done.pcEq,done.live,time,mem,done.high,done.width,?_⟩
  rw [done.memEq]
  exact out

end MSSC.RAM.Flow.Butterfly
