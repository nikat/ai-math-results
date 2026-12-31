import MSSC.PackRoundSelected
import MSSC.PackNormalizedScratch
import MSSC.PackEvidenceFeed

/-! Add one trial coordinate to a packed history and determine the
precision and gain used on the correction scan. -/
namespace MSSC
open MSSC.Edition2 FloorFilter FloorFilter.Packed

variable {I : Type} {S : Scope I} {c : I → Lane} {cs : I → List Lane}

theorem Edition2.VectorRead.single {x : I → Nat} (a : Reads S x) :
    VectorRead S (fun i => [x i]) := by
  apply VectorRead.intro (Reads.const _ 1) (Poly.const _ 1)
  intro J D q ctx j idx lt
  apply (a.view ctx).congr
  intro i
  rw [show j i = 0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (lt i))]
  rfl

theorem FloorFilter.Packed.Input.cons (h : Input S cs) (a : Access S c) :
    Input S (fun i => c i :: cs i) :=
  ⟨(VectorRead.single a.width).append h.widths,
   (VectorRead.single a.modulus).append h.moduli,
   (VectorRead.single a.factor).append h.factors,
   ((a.small.add (.const _ 5)).add h.short).le fun _ => Nat.le_of_eq (bits_cons ..),
   fun i => lanes.mpr ⟨a.pos i,h.valid i⟩⟩

namespace Edition2.Rounds
variable {n j B : Nat} {ys : List Lane}

structure Uniform (n j : Nat) (ys : List Lane) : Prop where
  len : ys.length = j
  widths : ∀ a ∈ ys, a.1 = h n

theorem Uniform.data (u : Uniform n j ys) : (ys.map Prod.fst).sum = d n j := by
  have eq : ys.map Prod.fst = List.replicate j (h n) := by
    rw [← u.len]
    induction ys generalizing j with
    | nil => rfl
    | cons a xs ih =>
      rw [List.map_cons,List.length_cons,List.replicate_succ,u.widths _ List.mem_cons_self]
      have old : Uniform n xs.length xs :=
        ⟨rfl,fun a ha => u.widths a (List.mem_cons_of_mem _ ha)⟩
      clear u
      exact congrArg _ (ih old)
  rw [eq,List.sum_replicate_nat]
  rfl

theorem Uniform.precision (u : Uniform n j ys) : bits ys = e n j := by
  rw [bits,u.len,u.data];rfl

theorem Uniform.gain (u : Uniform n j ys) : d n j ≤ Tags.gain ys := by
  rw [Tags.gain,u.data];exact Nat.le_add_right ..

theorem Uniform.step (u : Uniform n j ys) (a : Select.Choice) :
    Uniform n (j+1) ((h n,a)::ys) := by
  refine ⟨by rw [List.length_cons,u.len],?_⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl|e
  · rfl
  · exact u.widths _ e

theorem uniform (n : Nat) (p : 0 < B) (f : Evaluator) (j : Nat) :
    Uniform n j (history n B f j) :=
  ⟨history_length ..,fun a ha => (history_fits n p f j a ha).1⟩

end Edition2.Rounds
end MSSC
