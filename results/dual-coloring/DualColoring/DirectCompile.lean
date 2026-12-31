import DualColoring.DirectPivot

/-!
# Compiling a list of targets

All pending targets are materialized before the next elimination step.
The recorded images support any number of later restricted replays.
-/
namespace DualColoring.Direct
open Lean.Grind Lean.Grind.Semiring Lean.Grind.CommSemiring
open Square Projection Substitution Convolution Circuit

variable {F : Type} [Field F] (ct : ∀ x : F, x + x = 0) (t : Nat)

structure Plan where
  saved : List (Algebra ct t)
  updates : Nat

def compile (i : Nat) : List (Algebra ct t) → Plan ct t
  | [] => ⟨[],0⟩
  | w :: ws =>
    let u := inverse ct t i w
    let tail := compile (i+1) (ws.map (change ct t i u))
    ⟨w :: tail.saved, ws.length + tail.updates⟩
termination_by ws => ws.length
decreasing_by simp

def replay (i : Nat) : List (Algebra ct t) → Algebra ct t → Algebra ct t
  | [] => id
  | w :: ws => change ct t i w ∘ replay (i+1) ws

theorem compile_count (i : Nat) (ws : List (Algebra ct t)) :
    (compile ct t i ws).saved.length = ws.length ∧
    2 * (compile ct t i ws).updates + ws.length = ws.length * ws.length := by
  match ws with
  | [] => simp [compile]
  | w :: ws =>
    have h := compile_count (i+1) (ws.map (change ct t i (inverse ct t i w)))
    rw [compile]
    simp only [List.length_map, List.length_cons, Nat.mul_succ, Nat.succ_mul] at h ⊢
    exact ⟨by omega, by omega⟩
termination_by ws.length
decreasing_by simp

/-- A prefix certificate for the next stage. -/
theorem extend {p : List F} {R : Algebra ct t → Algebra ct t}
    (hp : Prefix ct t p R) (nd : p.Nodup) (hi : p.length < t)
    {a : F} (ha : a ∉ p) {h : Algebra ct t} (hh : h*h=1) :
    let w := R (Target ct t a h)
    Prefix ct t (p ++ [a]) (change ct t p.length (inverse ct t p.length w) ∘ R) := by
  intro w
  have hz : w*w=0 := by
    unfold w
    rw [← hp.hom.mul, target_square, hp.hom.zero]
  have hb : linear ct t p.length w ≠ 0 := by
    rw [show w = _ from rfl, pivot ct t hp nd hi a hh]
    exact factors_ne ct ha
  have g := invMove ct t hi hz
  refine ⟨g.hom.comp hp.hom, ?_, ?_⟩
  · intro j hj
    simp only [List.length_append, List.length_cons, List.length_nil] at hj
    rw [Function.comp_apply, hp.future _ (by omega), g.miss _ (by omega)]
  · intro b hb'
    rcases List.mem_append.mp hb' with h' | h'
    · obtain ⟨j,hj,z,hz',e⟩ := hp.past b h'
      refine ⟨j, by simp; omega, z,hz',?_⟩
      rw [Function.comp_apply, e, g.miss _ (by omega)]
    · have e : b=a := by simpa using h'
      subst b
      exact ⟨p.length, by simp, h,hh, backHit ct t hi hz hb⟩

theorem plan_correct (us : List Nat) (p : List F) (a : Nat → F)
    (h : Nat → Algebra ct t) (R : Algebra ct t → Algebra ct t)
    (hp : Prefix ct t p R) (nd : (p ++ us.map a).Nodup)
    (len : p.length + us.length ≤ t)
    (hh : ∀ u ∈ us, h u * h u = 1) :
    let g := fun u => R (Target ct t (a u) (h u))
    let plan := compile ct t p.length (us.map g)
    let φ := replay ct t p.length plan.saved
    IsEndo (scalars (model ct t)) φ ∧
    (∀ j, j < p.length ∨ p.length + us.length ≤ j →
      φ (variableAt ct t j) = variableAt ct t j) ∧
    (∀ u ∈ us, φ (variableAt ct t (p.length + us.idxOf u)) = g u) := by
  induction us generalizing p R with
  | nil =>
    simp only [List.map_nil, compile, replay]
    exact ⟨IsEndo.id _,fun _ _ => rfl,by simp⟩
  | cons u us ih =>
    let i := p.length
    let w := R (Target ct t (a u) (h u))
    let f := change ct t i w
    let b := change ct t i (inverse ct t i w)
    let tail := compile ct t (i+1)
      (us.map (fun v => b (R (Target ct t (a v) (h v)))))
    let ψ := replay ct t (i+1) tail.saved
    have hi : i < t := by rw [List.length_cons] at len; omega
    rw [List.map_cons] at nd
    obtain ⟨pd, l, dis⟩ := List.nodup_append.mp nd
    have hu : a u ∉ p := fun e => dis _ e _ (List.mem_cons_self ..) rfl
    have hnd : ((p ++ [a u]) ++ us.map a).Nodup := by
      rw [List.append_assoc, List.singleton_append]
      exact List.nodup_append.mpr ⟨pd,l,dis⟩
    have hz : w*w = 0 := by
      unfold w
      rw [← hp.hom.mul, target_square, hp.hom.zero]
    have hb : linear ct t i w ≠ 0 := by
      unfold w
      rw [pivot ct t hp pd hi _ (hh _ (List.mem_cons_self ..))]
      exact factors_ne ct hu
    have sub := ih (p ++ [a u]) (b ∘ R)
      (extend ct t hp pd hi hu (hh u (List.mem_cons_self ..))) hnd
      (by simp only [List.length_cons, List.length_append, List.length_nil] at len ⊢; omega)
      (fun v hv => hh v (by simp [hv]))
    simp only [List.length_append, List.length_cons, List.length_nil] at sub
    obtain ⟨hom, fixed, image⟩ := sub
    have hm := move ct t hi hz
    simp only [List.map_cons, compile, List.map_map, replay]
    refine ⟨hm.hom.comp hom, ?_, ?_⟩
    · intro j hj
      rw [List.length_cons] at hj
      change f (ψ (variableAt ct t j)) = variableAt ct t j
      have hfix : ψ (variableAt ct t j) = variableAt ct t j := fixed j (by omega)
      rw [hfix]
      exact hm.miss _ (by omega)
    · intro v hv
      change f (ψ (variableAt ct t (i + (u :: us).idxOf v))) = _
      rcases List.mem_cons.mp hv with e | hv
      · subst v
        have hfix : ψ (variableAt ct t i) = variableAt ct t i := fixed i (by omega)
        rw [List.idxOf_cons_self, Nat.add_zero, hfix]
        exact hm.hit
      · have hne : u ≠ v := fun e => (List.nodup_cons.mp l).1
          (List.mem_map.mpr ⟨v,hv,congrArg a e.symm⟩)
        have him : ψ (variableAt ct t (i+1 + us.idxOf v)) =
            b (R (Target ct t (a v) (h v))) := image _ hv
        rw [List.idxOf_cons, show (u==v)=false by simp [hne],
          ite_eq_right (by decide : ¬ false=true),
          show i + (us.idxOf v + 1) = i + 1 + us.idxOf v by omega, him]
        exact congrFun (inverse_laws ct t hi hz hb).2 _

end DualColoring.Direct
