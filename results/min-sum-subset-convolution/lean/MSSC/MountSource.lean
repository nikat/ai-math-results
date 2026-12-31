import MSSC.DocketLinked

/-! A moving source can also serve the packet stage. Its temporary
word at offset two must be reset, and the packet data must lie outside
the working region shared by the two readers. -/
namespace MSSC.RAM.Flow.MountK
open Covering Covering.Bundle ScoreK BundleK SweepK CollectK

variable {n β k q i B j J I H W d x a b z : Nat} {f g h : Table n}
    {R S U : Nat → Prop} {v t : Mem} {p : Part n} {ps : List (Part n)}
    {ls : List (Join.Label n)} {slots : List Nat}

theorem located (hn : 1 ≤ n) (source : Located p β k f g h q i j H W R v x a b)
    (anc : Anchor R v t) (pad : t (x+2) = 0)
    (sub : ∀ l, R l → S l) (span : b+2^(p.maps i).bits ≤ x-offset (I-1)-3)
    (allowed : ∀ l, fixed S l → Exact.stable (familyRegion p.plan b x I) l) :
    Located p β k f g h q i j H W S t x a b := by
  have step := located_transfer (slots:=[]) hn source
    (fun _ _ => List.not_mem_nil) pad (fun l hl => anc l hl.1)
  refine {step with need := fun l hl => ⟨sub l (step.need l hl).1,(step.need l hl).2⟩,
                    protect := ?_}
  intro l hl
  obtain ⟨⟨stable,off,_,_,_,outside⟩,_⟩ := allowed l hl
  change b+2^(p.stage i).D.bits ≤ _ at span
  exact ⟨⟨stable,by omega⟩,by omega⟩

end MSSC.RAM.Flow.MountK
