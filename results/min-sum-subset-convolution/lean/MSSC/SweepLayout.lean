import MSSC.SweepSeed
import MSSC.SweepStored
import MSSC.SweepRun
import MSSC.SweepInvoke
import MSSC.SweepCover

/-! A stage template never depends on the trial modulus. Its immutable
table omits exactly the words that accumulate dense answers. -/
namespace MSSC.RAM.Flow.SweepK
open Covering Covering.Bundle ExactFilter ScoreK BundleK CollectK

variable {V H W T a d A B : Nat} {m t v : Mem} {R : Nat → Prop} {c : Cmd}

variable {n β k i j q L J b K x t₀ : Nat} {r : Roles} {f g h : Table n}
    (p : Part n) (ps : List (Part n))

variable {I z y : Nat} {ls : List (Join.Label n)}

variable {δ : Type} {U S : Nat → Prop} {w : Mem} {ws : List (Nat × Nat)}
    {root base work : Part n → Nat} {labels : Part n → List (Join.Label n)}
    {body : Cmd} {tasks : List δ} {jobs : δ → List Request} {cost : δ → Nat}

def slots (ps : List (Part n)) (base : Part n → Nat)
    (labels : Part n → List (Join.Label n)) := ps.map (slotOf base labels)

structure Layout (β k : Nat) (f g h : Table n) (q i B j J H W d x y a b : Nat)
    (R : Nat → Prop) (v : Mem) (ws : List (Nat × Nat))
    (U S : Nat → Prop) (w : Mem) (root base work : Part n → Nat)
    (labels : Part n → List (Join.Label n)) (r : Nat) : Prop where
  image : Stored H W d j a b R v ws
  give : ∀ l, U l → Supplies R v ws w l
  sub : ∀ l, R l → S l
  live : ∀ l, S l → U l
  hold : ∀ l, BundleK.fixed U l → zone y l
  fixed : ∀ p ∈ ps, ¬ R (slotOf base labels p)
  table : Directory S w H W d (ps.map root)
  clear : ∀ l, d ≤ l → l < d+1+ps.length → l ∉ slots ps base labels
  ready : ∀ p ∈ ps, ∃ a' I, Blank p β k f g h q i B j J I H W S w (root p)
    a' (work p) (base p) (labels p) (slots ps base labels)
  pad : ∀ p ∈ ps, U (root p+2) ∧ root p+2 ∉ slots ps base labels
  endAt : ∀ p ∈ ps, base p+2*(labels p).length+8 ≤ y
  apart : PacketApart ps base labels
  start : U (d-1) ∧ w (d-1) = x
  len : U (d-2) ∧ w (d-2) = r
  fits : Data W (r : Int)
  mid : d < y
  sep : y ≤ x-9
  last : Addr H W x

theorem slots_low (low : ∀ p ∈ ps, 80 ≤ base p) (labels : Part n → List (Join.Label n)) :
    49 ∉ slots ps base labels := by
  intro h
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp h
  have := low p hp
  unfold slotOf slot at eq
  omega

theorem anchor_after {xs : List Request}
    (step : Delta y m t xs) (same : t 49 = m 49)
    (hold : ∀ l, BundleK.fixed U l → zone y l)
    (anc : Anchor U w m)
    (cover : (xs.map erase).Perm (allRequests ps id (slotOf base labels)
      (fun _ _ => 0) labels β k f g h i V)) :
    Anchor (Avoid U (slots ps base labels)) w t := by
  intro l hl
  apply Eq.trans _ (anc _ hl.1)
  by_cases eq : l = 49
  · exact eq.symm ▸ same
  apply step.frame (hold _ ⟨hl.1,eq⟩)
  intro e he h
  obtain ⟨p,hp,out⟩ := dst_of_perm cover he
  exact hl.2 (List.mem_map.mpr ⟨p,hp,(h.trans out).symm⟩)

end MSSC.RAM.Flow.SweepK
