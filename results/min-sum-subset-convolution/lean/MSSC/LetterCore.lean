import MSSC.LetterDecode
import MSSC.LetterQuota
import MSSC.LetterSame
import MSSC.LetterEngine

/-! A query to the explicit local tensor needs the positional
conditions and layer counts. Its three letters are computed. -/
namespace MSSC.RAM.Flow.LetterK.Frame
open Covering Covering.Bundle DonorK Kron MosaicK GridK

variable {n m s r d w i : Nat} {L : Spec s r} {p : Part n}
    (C : Frame L p i m d w) (l : Join.Label n) (A B tail : Nat)

theorem query (counts : C.Counts l A B tail)
    (geo : Geometry p i C.input C.slot)
    (right : ∀ j, C.F j = true → bitsOf C.J j = bitsOf l.2 j)
    (mem : C.key l ∈ C.pool)
    (full : ∀ j a, p.field (C.slot j a) = false → bitsOf l.1 (C.slot j a) = true)
    (size : suffixWeight (pack C.loc l.1) = A+B) :
    Query C.input L.T C.slot A B p i l (C.output l) :=
  ⟨rfl,C.shift l,C.J,C.pool,OrbitK.tag L.R m C.pool,(fun E => C.ok E = true),
    (fun _ => tail),geo,C.rows,C.output_ok l counts.fit A B right mem full size,
    C.alphabet l counts.fit,counts.layers⟩

end MSSC.RAM.Flow.LetterK.Frame
