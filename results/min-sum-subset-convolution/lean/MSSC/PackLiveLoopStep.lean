import MSSC.PackIncrementLoop
import MSSC.PackGrowArray

/-! Each stage adds to a destination vector and replaces an array of
one-bit flags. The flags start at the first free source address. -/
namespace MSSC.Edition2.Stages
open Dense Dense.Contraction RAM RAM.Flow

def Stored (m : Mem) (base C : Nat) (live : Fin C → Bool) : Prop :=
  ∀ c, m (base+c.val) = if live c then 1 else 0

variable {I J : Type} {S : Scope I} {D : Scope J} {q : J → I}
    {C dest L T : I → Nat} {before after : ∀ i, Fin (C i) → Bool}
    {f : I → Nat → Int}

def Step (S : Scope I) (C dest L T : I → Nat)
    (before after : ∀ i, Fin (C i) → Bool) (f : I → Nat → Int) : Prop :=
  ∀ {J : Type} {D : Scope J} {q : J → I}, Borrow S D q →
    ∀ {H : J → Nat}, Dense.Contraction.Array D (fun i => dest (q i)) (fun i => L (q i)) H →
      (∀ i, Stored (D.data i) (D.h i) (C (q i)) (before (q i))) →
        ∃ out, Write (D.grow H) out (fun i => T (q i)) ∧
          Effect D (fun i => dest (q i)) (fun i => L (q i)) (fun i => f (q i)) out ∧
          ∀ i, Stored (out i) (D.h i) (C (q i)) (after (q i))

theorem Step.borrow (h : Step S C dest L T before after f) (ctx : Borrow S D q) :
    Step D (fun i => C (q i)) (fun i => dest (q i)) (fun i => L (q i)) (fun i => T (q i))
      (fun i => before (q i)) (fun i => after (q i)) (fun i => f (q i)) :=
  fun ref => h (ctx.trans ref)

theorem load_flag {ptr : I → Nat} {flag : I → Bool} (addr : Reads S ptr)
    (inside : ∀ i, ptr i < S.h i)
    (eq : ∀ i, S.data i (ptr i) = if flag i then 1 else 0) :
    Read S (fun i => if flag i then 1 else 0) := by
  have size : Short S.n (fun i => S.data i (ptr i)) := by
    apply short_of_power (Poly.const _ 0)
    intro i
    rw [eq]
    split <;> decide
  exact (addr.load inside size).congr eq

theorem read_live {live : ∀ i, Fin (C i) → Bool}
    (addr : Reads S S.h) (cnt : Reads S C)
    (old : ∀ i, Stored (S.data i) (S.h i) (C i) (live i)) :
    Read ((S.grow (fun i => S.h i+C i)).pick C)
      (fun j => if live j.1 j.2 then 1 else 0) := by
  let D := S.grow (fun i => S.h i+C i)
  let ext : Extends S D id := Extends.self (fun _ => Nat.le_add_right ..)
  have ptr := ((addr.grow ext).view (View.pick D C)).add (cnt.grow ext).index
  exact load_flag ptr (fun j => Nat.add_lt_add_left j.2.isLt _) (fun j => old j.1 j.2)

end MSSC.Edition2.Stages
