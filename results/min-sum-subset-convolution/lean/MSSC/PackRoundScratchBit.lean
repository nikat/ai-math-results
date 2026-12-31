import MSSC.FloorFilterTagScan
import MSSC.PackRoundScratchPair

/-! The bit loop in a reused temporary array, with a parameter for the scan that
counts matches at the requested precision. Only two scans are needed
per bit. The surviving counts can be exponentially large. -/

namespace MSSC.FloorFilter.Tags.Reuse
open MSSC.Filter MSSC.Select

open MSSC.Edition2
variable {I : Type} {S : Scope I} {k H T : I → Nat} {f : I → Nat → Nat → Nat}

/-- The counter only needs to work on a power of two and a valid low
residue. Both are supplied explicitly by the caller. -/
def Counts (S : Scope I) (k H T : I → Nat) (f : I → Nat → Nat → Nat) : Prop :=
  ∀ {J : Type} {D : Scope J} {p : J → I}, View S D p →
    ∀ j t : J → Nat, Reads D j → (∀ y, j y < k (p y)) →
    Reads D t → (∀ y, t y < 2^(j y+1)) →
    Scratch D (fun y => H (p y)) (fun y => ↑(f (p y) (2^(j y+1)) (t y))) (fun y => T (p y))

theorem bit_scan (addr : Reads S S.h) (room : ∀ i, S.h i < H i)
    (width : Reads S k) (small : Poly S.n k) (count : Counts S k H T f) :
    Scratch S H (fun x => ↑(choose (f x) (k x))) T := by
  let d := fun x j => (↑(choose (f x) j):Int)
  let P := S.fold k d
  let ctx := View.fold S k d
  have step : Scratch P (fun i => H i.1) (fun i => d i.1 (i.2.val+1)) (fun i => T i.1) := by
    let o := fun i : Cursor k => choose (f i.1) i.2.val
    have ok : ∀ i : Cursor k, o i < 2^i.2.val := fun _ => choose_lt ..
    have short : Short (fun a : Cursor k => S.n a.1) (fun a => d a.1 a.2.val) :=
      short_of_power (small.view ctx) fun i => Nat.le_trans (Nat.le_of_lt (ok i))
        (Nat.pow_le_pow_right (Nat.zero_lt_succ _) (Nat.le_of_lt i.2.isLt))
    have acc : Reads P o := Read.acc (S:=S) (d:=d) short
    have idx : Reads P (fun i => i.2.val) := Read.fold_index width d
    have len : Poly P.n (fun i => i.2.val) := (small.view ctx).le fun i => Nat.le_of_lt i.2.isLt
    have top := (Reads.const _ 2).power idx len
    let z := fun i : Cursor k => o i + 2^i.2.val
    have up : Reads P z := acc.add top
    have bound : ∀ i, z i < 2^(i.2.val+1) := by
      intro i; have := ok i; unfold z; rw [Nat.pow_succ]; omega
    have a := count ctx _ o idx (fun i => i.2.isLt) acc
      (fun i => Nat.lt_of_le_of_lt (Nat.le_add_right ..) (bound i))
    have b := count ctx _ z idx (fun i => i.2.isLt) up bound
    apply a.combine b (addr.view ctx)
    let u := fun i : Cursor k => (↑(f i.1 (2^(i.2.val+1)) (o i)):Int)
    let v := fun i : Cursor k => (↑(f i.1 (2^(i.2.val+1)) (z i)):Int)
    have left := (Read.bound_arg (v:=u) P a.small).bind v
    have right := Read.bound_arg (v:=v) (P.bind u) b.small
    have low := Read.bind (Read.bind acc u) v
    have high := Read.bind (Read.bind up u) v
    apply ((left.sub right).ifPos high low).congr
    intro i
    dsimp only [u,v,z,d,o]
    rw [choose]
    dsimp only
    split <;> split <;> omega
  exact Scratch.small_fold (d:=d) (T:=T) width small addr room (Read.literal _ 0) step

end MSSC.FloorFilter.Tags.Reuse
