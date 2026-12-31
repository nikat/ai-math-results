import MSSC.PackTally

/-! A finite scan returns the first minimizer, including when the
minimum is attained several times. A candidate and the incumbent
are scored by the same program. -/
namespace MSSC.Edition2
open RAM RAM.Flow

def best (f : Nat → Int) : Nat → Nat
  | 0 => 0
  | i+1 => if f i < f (best f i) then i else best f i

theorem best_size (f : Nat → Int) (i : Nat) : best f i < i ∨ best f i = 0 := by
  induction i with
  | zero => exact .inr rfl
  | succ i ih => rw [best]; split <;> omega

theorem best_spec (f : Nat → Int) (i j : Nat) (lt : j < i) :
    f (best f i) < f j ∨ f (best f i) = f j ∧ best f i ≤ j := by
  induction i generalizing j with
  | zero => omega
  | succ i ih =>
    have bound := best_size f i
    by_cases eq : j = i
    · subst j; rw [best]; split <;> omega
    have := ih j (by omega)
    rw [best]
    split <;> omega

variable {I : Type} {S : Scope I} {k T : I → Nat} {f : I → Nat → Int}

def Scores (S : Scope I) (k T : I → Nat) (f : I → Nat → Int) : Prop :=
  ∀ {J : Type} {D : Scope J} {p : J → I}, View S D p →
    ∀ v : J → Nat, Reads D v → (∀ y, v y < k (p y)) →
      Scan D (fun y => f (p y) (v y)) (fun y => T (p y))

theorem Scan.best (count : Reads S k) (scores : Scores S k T f) :
    Scan S (fun x => ↑(Edition2.best (f x) (k x))) (fun x => (T x+1)*k x) := by
  let d := fun x i => (↑(Edition2.best (f x) i) : Int)
  apply Scan.fold (d:=d) count (Read.literal _ 0)
  let P := S.fold k d
  have ctx := View.fold S k d
  let o := fun i : Cursor k => Edition2.best (f i.1) i.2.val
  have valid (i : Cursor k) : o i < k i.1 := by
    have := best_size (f i.1) i.2.val
    have := i.2.isLt
    unfold o
    omega
  have small : Short (fun a : Cursor k => S.n a.1) (fun a => d a.1 a.2.val) := by
    have h : Poly S.n (fun x => word (k x)) := count.short
    exact (h.pre (fun i : Cursor k => i.1)).le fun i =>
      Data.smaller (Nat.le_refl _) (Nat.le_of_lt (valid i))
  have old : Reads P o := Read.acc (S:=S) (d:=d) small
  have idx : Reads P (fun i => i.2.val) := Read.fold_index count d
  have a := scores ctx o old valid
  have b := scores ctx _ idx (fun i => i.2.isLt)
  apply a.pair b
  let v := fun i : Cursor k => f i.1 (o i)
  let w := fun i : Cursor k => f i.1 i.2.val
  have ra := (Read.bound_arg (v:=v) P a.short).bind w
  have rb := Read.bound_arg (v:=w) (P.bind v) b.short
  have earlier := (Read.bind (Read.bind old v) w)
  have now := (Read.bind (Read.bind idx v) w)
  apply ((ra.sub rb).ifPos now earlier).congr
  intro i
  dsimp only [v,w,d,o]
  rw [Edition2.best]
  split <;> split <;> omega

end MSSC.Edition2
