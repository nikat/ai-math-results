import Guard.Table

/-!
A quotient preserves the write and move for each read bit and respects
the designated state where applicable. The argument concerns direct row
identification only. It gives no lower bound for redesigned programs.
-/
set_option autoImplicit false

namespace Guard
open BeeperPA

def action (M : Spec.Machine) (q : Nat) (x : Bool) :=
  (delta M q x).map fun t => (t.write, t.dir)

def dest (M : Spec.Machine) (q : Nat) (x : Bool) :=
  ((delta M q x).bind (·.next)).getD M.table.length

private def label (M : Spec.Machine) (obs : Nat → Bool) (q : Nat) :=
  let code (v : Option (Bool × Spec.Dir)) : Nat :=
    match v with
    | none => 4
    | some (b,d) => (if b then 2 else 0) + (if d = .L then 1 else 0)
  (if obs q then 25 else 0) + 5 * code (action M q false) + code (action M q true)

private def sig2 (M : Spec.Machine) (obs : Nat → Bool) (q : Nat) :=
  (label M obs q, label M obs (dest M q false), label M obs (dest M q true))

/-- The kernel of any direct row quotient has these properties.
    The out-of-range sentinel in dest is never used on these total machines. -/
def Compatible (M : Spec.Machine) (obs : Nat → Bool) (R : Nat → Nat → Prop) : Prop :=
  ∀ i j, R i j → obs i = obs j ∧ ∀ x, action M i x = action M j x ∧ R (dest M i x) (dest M j x)

private theorem separates (M : Spec.Machine) (obs : Nat → Bool)
    (h : ∀ i j : Fin M.table.length, sig2 M obs i.val = sig2 M obs j.val → i = j)
    {R : Nat → Nat → Prop} (hc : Compatible M obs R)
    (i j : Fin M.table.length) (hr : R i.val j.val) : i = j := by
  have hl : ∀ a b, R a b → label M obs a = label M obs b := by
    intro a b hab
    obtain ⟨ho, hx⟩ := hc a b hab
    unfold label
    rw [ho, (hx false).1, (hx true).1]
  apply h
  unfold sig2
  have hx := (hc _ _ hr).2
  rw [hl _ _ hr, hl _ _ (hx false).2, hl _ _ (hx true).2]

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem noMerge25 {R : Nat → Nat → Prop} (h : Compatible M25 (fun _ => false) R)
    (i j : Fin 25) (hr : R i.val j.val) : i = j :=
  separates M25 (fun _ => false) (by decide +kernel) h i j hr

theorem noMerge26 {R : Nat → Nat → Prop} (h : Compatible M26 (· == 25) R)
    (i j : Fin 26) (hr : R i.val j.val) : i = j :=
  separates M26 (· == 25) (by decide +kernel) h i j hr

end Guard
