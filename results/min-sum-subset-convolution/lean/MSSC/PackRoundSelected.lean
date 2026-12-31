import MSSC.PackRoundPrice

/-! After the coordinate search, the continuation sees all chosen
lanes as input and can reuse the full heap interval immediately.
The bound on the remaining false mass uses the same chosen list. -/
namespace MSSC.Edition2.Rounds
open MSSC.FloorFilter.Packed

variable {I : Type} {S : Scope I} {n B K J H T U : I → Nat} {f : I → Evaluator}
    {w : I → Int}

theorem result_input (size : Reads S n) (small : Poly S.n n)
    (b : Reads S B) (p : ∀ i, 0 < B i)
    (cnt : Reads S J) (cap : Poly S.n J)
    (value : Reads S (fun i => rcode (n i) (B i) (f i) (J i))) :
    Input S (fun i => history (n i) (B i) (f i) (J i)) :=
  input size small b (cnt.congr fun _ => (history_length ..).symm)
    (cap.le fun _ => Nat.le_of_eq (history_length ..)) value (fun i => history_fits _ (p i) _ _)

def selected (n B K : Nat) (f : Evaluator) := history n B f (jMax n K)
def register (n B K : Nat) (f : Evaluator) : Int := ↑(rcode n B f (jMax n K))

abbrev Scoped (S : Scope I) (n B K : I → Nat) (f : I → Evaluator) :=
  S.bind (fun i => register (n i) (B i) (K i) (f i))

def bill (n T : Nat) := (T+1)*2^(2*h n)

theorem finish (size : Reads S n) (small : Poly S.n n)
    (b : Reads S B) (bnd : Poly S.n B) (p : ∀ i, 0 < B i)
    (addr : Reads S S.h) (room : ∀ i, S.h i < H i)
    (m : Reads S K) (l : ∀ i, (K i).log2 ≤ n i)
    (job : Worker S n B (fun i => jMax (n i) (K i)) H T f)
    (run : Input (Scoped S n B K f) (fun i => selected (n i) (B i) (K i) (f i)) →
      Scratch (Scoped S n B K f) H w U) :
    Scratch S H w (fun i => bill (n i) (T i)+U i) := by
  have cnt := read_jMax size small m l
  have cap := length_poly (S:=S) small l
  have sel := charged size small b bnd p addr room cnt cap job
  apply sel.next addr
  apply run
  exact result_input (f:=f) (size.bind _) small (b.bind _) p (cnt.bind _) cap
    (Read.bound_arg _ sel.small)

theorem selected_stage {C K n B : Nat} {g : DataSet C K} {live : Fin C → Bool} {f : Evaluator}
    (p : 0 < B) (small : ∀ c u, (gap g c u).natAbs < 2^B)
    (cost : ∀ j, j < jMax n K → ∀ cs, Stage g live n j cs → Fits n B cs →
      ∃ r, ExactScores g cs live B (h n) r (f j cs)) :
    Stage g live n (jMax n K) (selected n B K f) :=
  history_stage p small cost

end MSSC.Edition2.Rounds
