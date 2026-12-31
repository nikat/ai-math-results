import MSSC.PackEventSweep
import MSSC.PackIncrementSingle
import MSSC.PackRoundScratchTags

/-! The ordinary list-counting routine supplies the test needed
by the tag algorithm. The tag table is passed in a register. -/
namespace MSSC.Edition2.Dense.Trial
open Block Contraction FloorFilter FloorFilter.Packed

variable {m d r : Nat} {p : Sheet m d r} {I : Type} {S : Scope I}
    {v : I → Pattern p} {t : I → Trial} {dest H : I → Nat} {w : Binary.Zone}

/-- All cells and lane lists stay fixed. An invocation may replace tags. -/
def Counter (S : Scope I) (v : I → Pattern p) (w : Binary.Zone) (t : I → Trial) : Prop :=
  ∀ {J : Type} {D : Scope J} {q : J → I}, View S D q →
    ∀ {u : J → Trial}, Input D (fun i => (v (q i)).n) (fun i => (v (q i)).cellCount) u →
      (∀ i, (u i).cs = (t (q i)).cs) →
    ∀ {e b dst : J → Nat}, Reads D e → Poly D.n e → Reads D b → Reads D dst →
      (∀ i, D.h i + (v (q i)).scanSpace ≤ dst i) →
      Increment D dst (fun _ => 1) (fun i => (v (q i)).scanCost w (u i).cs.length)
        (fun i j => (v (q i)).sweep (Rectangle.paid (v:=v (q i)) (u i) .cell .z false
          (e i) (b i) j))

theorem read_unpack {k z n : I → Nat} (width : Reads S k) (cap : Poly S.n k)
    (code : Reads S z) (size : Reads S n) (limit : Poly S.n n) :
    Reads (S.pick n) (fun a => Tags.unpack (k a.1) (z a.1) a.2.val) := by
  have ctx := View.pick S n
  have radix := ((Reads.const S 2).power width cap).view ctx
  have poly : Poly (S.pick n).n (fun a => a.2.val) :=
    (limit.view ctx).le fun a => Nat.le_of_lt a.2.isLt
  exact ((code.view ctx).div (radix.power size.index poly)).mod radix

theorem Input.retag {n C : I → Nat} {g : I → Tags.Table}
    (h : Input S n C t) (read : Reads (S.pick n) (fun i => g i.1 i.2.val)) :
    Input S n C (fun i => (t i).retag (g i)) :=
  ⟨h.size,h.cap,h.X,h.Y,h.Z,h.gate,h.cs,read⟩

theorem Input.candidate {n C z b a : I → Nat} (h : Input S n C t)
    (code : Reads S z) (pos : Reads S b) (val : Reads S a) :
    Input S n C (fun i => (t i).retag (Tags.put (Tags.unpack (bits (t i).cs) (z i))
      (b i) (a i))) := by
  have ctx := View.pick S n
  exact h.retag (h.size.index.ite_eq (pos.view ctx) (val.view ctx)
    (read_unpack h.cs.bits_read h.cs.short code h.size h.cap))

end MSSC.Edition2.Dense.Trial
