import MSSC.PackBinaryAction

/-! Search a whole column by minimizing the sum of translated
scores on the preceding address cube. No table of cube elements
is stored. -/
namespace MSSC.Edition2.Binary
open Mask RAM.Flow.Butterfly

variable {I : Type} {S : Scope I} {w t : I → Nat} {f : (x : I) → Addr (w x) → Int}

def total {n : Nat} (f : Addr n → Int) (t z : Nat) :=
  Columns.score (map f t) (fun _ => f) (unravel n z)

theorem sum_score (width : Reads S w) (count : Reads S t)
    (W : Poly S.n w) (T : Poly S.n t) (ready : Feed S w f)
    (encoded : Reads S (fun x => matrix (f x) (t x)))
    {z : I → Nat} (candidate : Reads S z) (limit : ∀ x, z x < 2^w x) :
    Scan S (fun x => total (f x) (t x) (z x)) (fun x => 2^t x) := by
  let k := fun x => 2^t x
  let summand := fun x j =>
    f x (translate (map (f x) (t x) (unravel (t x) j)) (unravel (w x) (z x)))
  have bound : Reads S k := (Reads.const S 2).power count T
  let ctx := View.pick S k
  have value := action (width.view ctx) (encoded.view ctx) bound.index
    (count.view ctx) (W.view ctx) (T.view ctx)
  have shift := value.xor (candidate.view ctx) (width.view ctx) (W.view ctx)
    (fun _ => act_lt ..) (fun i => limit i.1)
  have test := ready ctx _ shift (fun i => Nat.xor_lt_two_pow (act_lt ..) (limit i.1))
  have body : Read (S.pick k) (fun i => summand i.1 i.2.val) := by
    apply test.congr
    intro i
    dsimp only [summand]
    rw [act_image _ _ _ _ (Nat.le_refl _),Nat.mod_eq_of_lt i.2.isLt]
    have eq := xor_offset (map (f i.1) (t i.1) (unravel (t i.1) i.2.val))
      (unravel (w i.1) (z i.1))
    rw [offset_unravel (limit i.1)] at eq
    rw [←eq,unravel_offset]
  exact (Read.tally (f:=summand) bound body).congr fun x =>
    tally_eq (t x) (fun a => f x (translate (map (f x) (t x) a) (unravel (w x) (z x))))

theorem column (width : Reads S w) (count : Reads S t)
    (W : Poly S.n w) (T : Poly S.n t) (ready : Feed S w f)
    (encoded : Reads S (fun x => matrix (f x) (t x))) :
    Scan S (fun x => ↑(offset (col (f x) (t x)))) (fun x => (2^t x+1)*2^w x) := by
  let score := fun x => total (f x) (t x)
  have search : Scores S (fun x => 2^w x) (fun x => 2^t x) score := by
    intro J D q ctx v idx inside
    exact sum_score (width.view ctx) (count.view ctx) (W.view ctx) (T.view ctx)
      (ready.view ctx) (encoded.view ctx) idx inside
  apply (Scan.best ((Reads.const S 2).power width W) search).congr
  intro x
  exact congrArg Int.ofNat (best_eq (w x)
    (Columns.score (map (f x) (t x)) (fun _ => f x)))

end MSSC.Edition2.Binary
