import MSSC.ProfileTapeWorker
import MSSC.PackEvidenceBank
import MSSC.PackScratchIncrement
import MSSC.PackRoundClosePositive

/-! Scan a square grid of histogram candidates using a single counter.
Every invalid index selects the valid triple (0,0,n), so the loop
body always takes the same interface. Repetition preserves existence
because each contribution is nonnegative. -/
namespace MSSC.Edition2.Profile.Fixed.Worker
noncomputable section
open MSSC.Edition2.Dense MSSC.Edition2.Dense.Contraction Kron

variable {D : Design} {c digit k : ℕ} {F : Fixed D c digit}

private def choose (n a u x : ℕ) := if a ≤ u then if a+u+u ≤ n then x else 0 else 0

private theorem sorted (n a u : ℕ) :
    choose n a u a ≤ choose n a u u ∧
    choose n a u u ≤ n - (choose n a u a + choose n a u u) ∧
    choose n a u a + choose n a u u + (n - (choose n a u a + choose n a u u)) = n := by
  unfold choose
  split <;> try split
  all_goals omega

private def select (F : Fixed D c digit) {n : ℕ} (pos : 0 < n)
    (z : Fin ((n+1)*(n+1))) :=
  let a := (leftFin z).val
  let u := (rightFin z).val
  let i := choose n a u a
  let l := choose n a u u
  let h := sorted n a u
  F.sample i l (n-(i+l)) h.1 h.2.1 (h.2.2.symm ▸ pos)

private theorem select_n (F : Fixed D c digit) {n : ℕ} (pos : 0 < n)
    (z : Fin ((n+1)*(n+1))) : (select F pos z).n = n :=
  (sorted n (leftFin z).val (rightFin z).val).2.2

private theorem complete (F : Fixed D c digit) {n : ℕ} (pos : 0 < n) {a u b : ℕ}
    (hi : a ≤ u) (hl : u ≤ b) (sum : a+u+b=n) :
    ∃ z, (select F pos z).i = a ∧ (select F pos z).j = b := by
  have le : a+u+u ≤ n := by omega
  refine ⟨pairFin (⟨a,by omega⟩ : Fin (n+1)) (⟨u,by omega⟩ : Fin (n+1)),?_⟩
  simp only [select,leftFin_pairFin,rightFin_pairFin,choose,hi,le,ite_true,sample]
  exact ⟨trivial,by omega⟩

variable {I : Type} {S : Scope I} {n : I → ℕ}

private theorem read_choose {a u x : I → ℕ} (size : Reads S n) (A : Reads S a)
    (U : Reads S u) (X : Reads S x) :
    Reads S (fun i => choose (n i) (a i) (u i) (x i)) :=
  A.ite_le U (((A.add U).add U).ite_le size X (.const _ 0)) (.const _ 0)

private theorem run (h : F.Worker k) {s : I → Sample D} (same : ∀ i, (s i).N = F.base.N)
    (eq : (fun i => (s i).n) = n) (big : ∀ i, F.base.height k ^ 2 ≤ n i)
    (A : Reads S (fun i => (s i).i)) (U : Reads S (fun i => (s i).l))
    (B : Reads S (fun i => (s i).j)) (N : Poly S.n n)
    (l : Leg) {X Y Z : I → Parcel.Feed} (x : Parcel.Source S n X)
    (y : Parcel.Source S n Y) (z : Parcel.Source S n Z)
    {b : I → ℕ} (read : Reads S b) (cap : Poly S.n b) (pos : ∀ i, 0 < b i)
    (ok : ∀ i, Evidence.Admissible (n i) (b i) (X i) (Y i) (Z i))
    {dest : I → ℕ} (addr : Reads S S.h) (dst : Reads S dest)
    (reg : ∀ i, 80 ≤ S.h i) (init : ∀ i j, j < 80 → S.data i j = 0)
    (room : ∀ i, S.h i + F.reserve (n i) ≤ dest i) :
    ∃ f, Increment S dest (fun i => 2^n i) (fun i => F.duration k (n i)) f ∧
      ∀ i j, 0 ≤ f i j ∧ (0 < f i j ↔
        Evidence.Hit (n i) (s i).i (s i).j l (X i) (Y i) (Z i) j) := by
  subst n
  have large (i : I) : (s i).height k ^ 2 ≤ (s i).n := by
    rw [Sample.height,Sample.kind,same]
    exact big i
  exact h same large A U B N l x y z read cap pos ok addr dst reg init room

private theorem fee_flat (n t : ℕ) : fee n (fun _ => t) = n*(t+1) := by
  unfold fee
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.sum_cons,Nat.succ_mul,Nat.add_comm]
    exact congrArg (· + (t+1)) ih

theorem bank (h : F.Worker k) :
    Evidence.Bank (F.base.height k ^ 2) F.reserve (F.duration k) := by
  intro I S n big pos size small l X Y Z x y z b read cap positive ok dest addr dst reg init room
  let grid := fun i => (n i+1)*(n i+1)
  let s := fun i : Cursor grid => select F (pos i.1) i.2
  let ctx := View.pick S grid
  have side := size.add (.const _ 1)
  have count : Reads S grid := side.mul side
  have limit : Poly S.n grid := (small.add (.const _ 1)).mul (small.add (.const _ 1))
  have a := count.index.div (side.view ctx)
  have u := count.index.mod (side.view ctx)
  have i : Reads (S.pick grid) (fun t => (s t).i) := read_choose (size.view ctx) a u a
  have m : Reads (S.pick grid) (fun t => (s t).l) := read_choose (size.view ctx) a u u
  have j : Reads (S.pick grid) (fun t => (s t).j) := (size.view ctx).sub (i.add m)
  have eq : (fun a => (s a).n) = (fun t => n t.1) :=
    funext fun t => select_n F (pos t.1) t.2
  obtain ⟨f,body,correct⟩ := run h (s:=s) (n:=fun t => n t.1) (S:=S.pick grid)
    (X:=fun t => X t.1) (Y:=fun t => Y t.1) (Z:=fun t => Z t.1)
    (b:=fun t => b t.1) (dest:=fun t => dest t.1) (fun _ => rfl)
    eq (fun i => big i.1) i m j (small.view ctx) l
    (x.view ctx) (y.view ctx) (z.view ctx) (read.view ctx) (cap.view ctx)
    (fun i => positive i.1) (fun i => ok i.1) (addr.view ctx) (dst.view ctx)
    (fun i => reg i.1) (fun i => init i.1) (fun i => room i.1)
  have low (i : I) : S.h i ≤ dest i := (Nat.le_add_right ..).trans (room i)
  have loop := Increment.loop (dest:=dest) (L:=fun i => 2^n i) count body low
  refine ⟨Increment.amount f,loop.reprice limit (fun i => (fee_flat (grid i) (F.duration k (n i))).le),?_⟩
  intro i j
  have nn (t : Fin (grid i)) : 0 ≤ f ⟨i,t⟩ j := (correct _ j).1
  refine ⟨total_nonneg nn,(total_pos_iff nn).trans ?_⟩
  constructor
  · rintro ⟨t,p⟩
    let q := s ⟨i,t⟩
    exact ⟨q.i,q.l,q.j,q.hi,q.hl,select_n F (pos i) t,(correct _ j).2.mp p⟩
  · rintro ⟨a,u,b,hi,hl,sum,hit⟩
    obtain ⟨t,first,second⟩ := complete F (pos i) hi hl sum
    refine ⟨t,(correct _ j).2.mpr ?_⟩
    rw [← first,← second] at hit
    exact hit

end
end MSSC.Edition2.Profile.Fixed.Worker
#print axioms MSSC.Edition2.Profile.Fixed.Worker.bank
