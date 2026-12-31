import MSSC.PackRoundScratchBit

/-! Tag selection with reuse of temporary arrays. The cost of a scan
is preserved up to the polynomial factors in the expression compiler. -/

namespace MSSC.FloorFilter.Tags.Reuse
open MSSC.Filter MSSC.Select

open MSSC.Edition2 Packed
variable {I : Type} {S : Scope I} {k n H T : I → Nat} {xs : I → List Event}
    {os : I → List Nat} {cs : I → List Lane}

/-- A scan counts matches for the supplied position v, precision,
candidate residue and previously assigned tags. The positions are
zero-based. No materialized list of moving pairs is an input. -/
def Worker (S : Scope I) (k n H T : I → Nat) (xs : I → List Event) (os : I → List Nat) : Prop :=
  ∀ {J : Type} {D : Scope J} {p : J → I}, View S D p →
    ∀ v w : J → Nat, Reads D v → (∀ y, v y < n (p y)) →
    Reads D w → (∀ y, w y < (2^(k (p y)))^(v y)) →
    Counts D (fun y => k (p y)) (fun y => H (p y)) (fun y => T (p y))
      (fun y => score (cohort (xs (p y)) (v y)) (os (p y))
        (unpack (k (p y)) (w y)))

theorem book_scan (addr : Reads S S.h) (room : ∀ i, S.h i < H i)
    (positions : Reads S n) (N : Poly S.n n) (width : Reads S k)
    (K : Poly S.n k) (ready : Worker S k n H T xs os) :
    Scratch S H (fun x => ↑(book (xs x) (os x) (k x) (n x))) T := by
  let d := fun x i => (↑(book (xs x) (os x) (k x) i):Int)
  let P := S.fold n d
  let ctx := View.fold S n d
  have step : Scratch P (fun a => H a.1) (fun a => d a.1 (a.2.val+1)) (fun a => T a.1) := by
    have idx := Read.fold_index positions d
    have short : Poly P.n (fun i => i.2.val) := (N.view ctx).le fun i => Nat.le_of_lt i.2.isLt
    have w := width.view ctx
    have a := K.view ctx
    have sz : Short (fun b : Cursor n => S.n b.1) (fun b => d b.1 b.2.val) := by
      apply short_of_power (a.mul short)
      intro i
      dsimp only [d]
      rw [Nat.pow_mul]
      exact Nat.le_of_lt (book_lt ..)
    let prev := fun i : Cursor n => book (xs i.1) (os i.1) (k i.1) i.2.val
    have q : Reads P prev := Read.acc (S:=S) (d:=d) sz
    have power := ((Reads.const P 2).power w a).power idx short
    have cases : Counts P (fun i => k i.1) (fun i => H i.1) (fun i => T i.1)
        (fun i => score (cohort (xs i.1) i.2.val) (os i.1) (unpack (k i.1) (prev i))) :=
      ready ctx _ prev idx (fun i => i.2.isLt) q (fun _ => book_lt ..)
    have bit := bit_scan (T:=fun i : Cursor n => T i.1)
      (f:=fun i => score (cohort (xs i.1) i.2.val) (os i.1) (unpack (k i.1) (prev i)))
      (addr.view ctx) (fun i => room i.1) w a cases
    let v := fun i : Cursor n => (↑(choose (score (cohort (xs i.1) i.2.val) (os i.1)
      (unpack (k i.1) (prev i))) (k i.1)):Int)
    have selected : Read (P.bind v) v := Read.bound_arg P bit.small
    apply bit.use (addr.view ctx)
    apply ((Read.bind q v).add ((Read.bind power v).mul selected)).congr
    intro i
    simp only [d,v,prev,unpack_book,book,next,Int.natCast_add,Int.natCast_mul]
  exact Scratch.small_fold (T:=T) (d:=d) positions N addr room (Read.literal _ 0) step

theorem tag_program (addr : Reads S S.h) (room : ∀ i, S.h i < H i)
    (input : Input S cs) (positions : Reads S n) (N : Poly S.n n)
    (ready : Worker S (fun i => bits (cs i)) n H T xs (fun i => offsets (cs i)))
    (h : ∀ i, ∀ e ∈ xs i, e.last < n i) :
    ∃ z : I → Nat, Scratch S H (fun x => ↑(z x)) T ∧ ∀ i,
      z i < (volume (cs i))^(n i) ∧
      2^gain (cs i) * (xs i).countP (hit (cs i) (unpack (bits (cs i)) (z i))) ≤
        (xs i).length := by
  refine ⟨fun i => book (xs i) (offsets (cs i)) (bits (cs i)) (n i),
    book_scan (xs:=xs) (os:=fun i => offsets (cs i)) (T:=T)
      addr room positions N input.bits_read input.short ready,fun i => ⟨book_lt ..,?_⟩⟩
  rw [unpack_book]
  exact price _ _ _ (h i)

end MSSC.FloorFilter.Tags.Reuse
#print axioms MSSC.FloorFilter.Tags.Reuse.tag_program
