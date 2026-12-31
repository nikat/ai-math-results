import MSSC.PackRoundInput

/-! A worker evaluates one visible count on a borrowed arena.
The selector only needs the corresponding read interface at valid
prefixes. Scores can depend on the current list of lanes. -/
namespace MSSC.Edition2.Rounds
open MSSC.FloorFilter MSSC.FloorFilter.Packed

variable {I : Type} {S : Scope I} {n B J H T : I → Nat} {f : I → Evaluator}

def rcode (n B : Nat) (f : Evaluator) (j : Nat) := pack n B (history n B f j)
def price (n B T : Nat) := (T+T+1) * trialsPerStep n B

def Worker (S : Scope I) (n B J H T : I → Nat) (f : I → Evaluator) : Prop :=
  ∀ {A : Type} {D : Scope A} {p : A → I}, View S D p →
    ∀ {j v : A → Nat}, Reads D j → (∀ i, j i < J (p i)) →
      Input D (fun i => history (n (p i)) (B (p i)) (f (p i)) (j i)) →
      Reads D v → (∀ i, v i < trialsPerStep (n (p i)) (B (p i))) →
      Access D (fun i => (h (n (p i)),trial (n (p i)) (B (p i)) (v i))) →
      Scratch D (fun i => H (p i)) (fun i =>
        f (p i) (j i) (history (n (p i)) (B (p i)) (f (p i)) (j i))
          (trial (n (p i)) (B (p i)) (v i))) (fun i => T (p i))

theorem code_short (size : Reads S n) (small : Poly S.n n) (b : Reads S B)
    (p : ∀ i, 0 < B i) (cap : Poly S.n J) (f : I → Evaluator) :
    Short S.n (fun i => ↑(rcode (n i) (B i) (f i) (J i))) := by
  have t := read_trials size small b
  apply short_of_power (t.bits_poly.mul cap)
  intro i
  have u := pack_lt (history_fits (n i) (p i) (f i) (J i))
  rw [history_length] at u
  rw [Int.natAbs_natCast,Nat.pow_mul]
  exact Nat.le_trans (Nat.le_of_lt u)
    (Nat.pow_le_pow_left (Nat.le_of_lt (Significant.bits_lt _)) _)

private theorem selection (size : Reads S n) (small : Poly S.n n) (b : Reads S B)
    (p : ∀ i, 0 < B i) (addr : Reads S S.h) (room : ∀ i, S.h i < H i)
    (cnt : Reads S J) (cap : Poly S.n J) (job : Worker S n B J H T f) :
    let d := fun i j => (↑(rcode (n i) (B i) (f i) j) : Int)
    Scratch (S.fold J d) (fun a => H a.1) (fun a => d a.1 (a.2.val+1))
      (fun a => price (n a.1) (B a.1) (T a.1)) := by
  let d := fun i j => (↑(rcode (n i) (B i) (f i) j) : Int)
  let D := S.fold J d
  let q := fun a : Cursor J => trialsPerStep (n a.1) (B a.1)
  let xs := fun a : Cursor J => history (n a.1) (B a.1) (f a.1) a.2.val
  let values := fun (a : Cursor J) v =>
    f a.1 a.2.val (xs a) (trial (n a.1) (B a.1) v)
  have v := View.fold S J d
  have index := Read.fold_index cnt d
  have slim : Poly D.n (fun a => a.2.val) := (cap.view v).le fun a => Nat.le_of_lt a.2.isLt
  have x := size.view v
  have y := small.view v
  have z := b.view v
  have ptr : Reads D D.h := addr.view v
  have code : Reads D (fun a => pack (n a.1) (B a.1) (xs a)) :=
    Read.acc (S:=S) (d:=d) (code_short x y z (fun a => p a.1) slim (fun a => f a.1))
  have seq : Input D xs :=
    input x y z (index.congr fun _ => (history_length ..).symm)
      (slim.le fun _ => Nat.le_of_eq (history_length ..)) code (fun a => history_fits _ (p a.1) _ _)
  have u : Reads D q := read_trials x y z
  have w := View.pick D q
  have trialCost : Scratch (D.pick q) (fun a => H a.1.1)
      (fun a => values a.1 a.2.val) (fun a => T a.1.1) :=
    job (v.trans w) (index.view w) (fun a => a.1.2.isLt) (seq.view w)
      u.index (fun a => a.2.isLt)
      (read_trial (x.view w) (y.view w) (z.view w) u.index (fun a => a.2.isLt))
  have sel := Scratch.best (T:=fun a => T a.1) (f:=values) ptr u (fun a => room a.1) trialCost
  let chosen := fun a : Cursor J => (↑(Scratch.winner (values a) (q a)) : Int)
  apply sel.use ptr
  apply ((Read.bound_arg D sel.small).add (Read.mul (u.bind chosen) (code.bind chosen))).congr
  intro a
  change (↑(bestIndex (n a.1) (B a.1) (f a.1 a.2.val (xs a))) : Int) +
    ↑(q a) * ↑(pack (n a.1) (B a.1) (xs a)) = ↑(pack (n a.1) (B a.1)
      (history (n a.1) (B a.1) (f a.1) (a.2.val+1)))
  rw [pack_step _ (p _),Int.natCast_add,Int.natCast_mul]

theorem program (size : Reads S n) (small : Poly S.n n) (b : Reads S B)
    (p : ∀ i, 0 < B i) (addr : Reads S S.h) (room : ∀ i, S.h i < H i)
    (cnt : Reads S J) (cap : Poly S.n J) (job : Worker S n B J H T f) :
    Scratch S H (fun i => ↑(rcode (n i) (B i) (f i) (J i)))
      (fun i => (price (n i) (B i) (T i)+1)*J i) := by
  let d := fun i j => (↑(rcode (n i) (B i) (f i) j) : Int)
  have zero : Read S (fun i => d i 0) := Read.literal S 0
  apply (Scratch.fold (d:=d) (T:=fun a => price (n a.1) (B a.1) (T a.1))
    addr cnt room zero (selection size small b p addr room cnt cap job)).mono
  intro i
  have eq := fee_eq (fun _ => price (n i) (B i) (T i)) 0 (J i)
  rw [charges_fixed] at eq
  exact Nat.le_of_eq eq.symm

end MSSC.Edition2.Rounds
