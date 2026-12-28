import HartBasis.Semantics

/-!
A law holds in a projected algebra if every assignment of the predicate
slots validates it. Under an instance the assignment changes uniformly.
This is why counterexamples to derivability survive arbitrary rewrites.
-/
namespace HartBasis.Schema
open F Hexagon SingleLower

structure Test (A : Type) where
  top : A
  op : A → A → A
  n : A → A
  one : ∀ x, op top x = x
  assoc : ∀ x y z, op (op x y) z = op x (op y z)
  comm : ∀ x y, op x y = op y x

variable {A : Type}

def run (M : Test A) (v : Nat → A) : T Nat → A
  | .one => M.top
  | .var i => v i
  | .and x y => M.op (run M v x) (run M v y)
  | .not x => M.n (run M v x)

theorem runPlug (M : Test A) (v : Nat → A) (B : Nat → F) (f g : Nat → Nat) (x : F) :
    run M v (erase (plug B f g x)) = run M (fun i => run M v (erase (B i))) (erase x) := by
  induction x generalizing f g <;> simp_all [plug, erase, run, erase_ren]

theorem invariant {L : Family} {x y : F} (M : Test A)
    (ok : ∀ p ∈ L, ∀ v, run M v (erase p.1) = run M v (erase p.2))
    (d : Derives L x y) (v : Nat → A) :
    run M v (erase x) = run M v (erase y) := by
  induction d with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact (ih.trans jh)
  | prod _ _ ih jh => exact (congr (congrArg M.op ih) jh : M.op _ _ = M.op _ _)
  | underNeg _ ih => exact congrArg M.n ih
  | underEx _ ih => exact ih
  | assoc => exact M.assoc _ _ _
  | comm => exact M.comm _ _
  | one | dup => exact M.one _
  | pull | exch => simp only [erase, wk, erase_ren]
  | diagonal | swap | edge => rfl
  | law p hp B f =>
    rw [runPlug, runPlug]
    exact ok p hp _

def hex : Test H :=
  ⟨5, Hexagon.meet, Hexagon.neg,
    fun x => (structureLaws.2.1 5 x).trans (structureLaws.1 x),
    structureLaws.2.2, structureLaws.2.1⟩

def bit (n : Bool → Bool) : Test Bool :=
  ⟨true, Bool.and, n, by decide, by decide, by decide⟩

theorem runHex (v : Nat → H) (t : T Nat) : run hex v t = hv v t := by
  induction t <;> simp_all [run, hv, hex]

theorem runBit (n : Bool → Bool) (v : Nat → Bool) (t : T Nat) :
    run (bit n) v t = dv n v t := by
  induction t <;> simp_all [run, dv, bit]

theorem needsHex {L : Family} (h : Five L) :
    ∃ p ∈ L, ∃ v, hv v (erase p.1) ≠ hv v (erase p.2) := by
  apply Classical.byContradiction
  intro none
  have ok : ∀ p ∈ L, ∀ v, run hex v (erase p.1) = run hex v (erase p.2) := by
    intro p hp v
    rw [runHex, runHex]
    exact Classical.byContradiction fun bad => none ⟨p,hp,v,bad⟩
  let x := atom 0 []
  let y := atom 1 []
  have d := (h.dt x (F.neg y)).trans (Derives.prod (.refl x) (h.dn y))
  have bad := invariant hex ok d (fun i => if i = 0 then 2 else 1)
  exact witness bad

theorem needsId {L : Family} (h : Five L) :
    ∃ p ∈ L, ∃ v, dv id v (erase p.1) ≠ dv id v (erase p.2) := by
  apply Classical.byContradiction
  intro none
  have ok : ∀ p ∈ L, ∀ v, run (bit id) v (erase p.1) = run (bit id) v (erase p.2) := by
    intro p hp v
    rw [runBit, runBit]
    exact Classical.byContradiction fun bad => none ⟨p,hp,v,bad⟩
  have bad := invariant (bit id) ok (h.an (atom 0 [])) (fun _ => false)
  exact Bool.false_ne_true bad

theorem needsTop {L : Family} (h : Five L) :
    ∃ p ∈ L, ∃ v, dv (fun _ => true) v (erase p.1) ≠ dv (fun _ => true) v (erase p.2) := by
  apply Classical.byContradiction
  intro none
  have ok : ∀ p ∈ L, ∀ v, run (bit (fun _ => true)) v (erase p.1) =
      run (bit (fun _ => true)) v (erase p.2) := by
    intro p hp v
    rw [runBit, runBit]
    exact Classical.byContradiction fun bad => none ⟨p,hp,v,bad⟩
  have bad := invariant (bit (fun _ => true)) ok (h.dn (atom 0 [])) (fun _ => false)
  exact Bool.false_ne_true bad.symm

end HartBasis.Schema
