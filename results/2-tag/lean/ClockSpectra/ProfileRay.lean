import ClockSpectra.ProfileCheck

/-! Preservation of an eventually constant input as a negative certificate. -/
namespace ClockSpectra.Profile
open Window

structure Ray where
  nodes : List Word
  bit : Bool
  steps : Nat

def Ray.follow (R : Ray) (g : Pair) (w : Word) : Nat → Word
  | 0 => w
  | n+1 => R.follow g (child g R.bit w) n

def Ray.valid (R : Ray) (g : Pair) : Bool :=
  decide ([false] ∈ R.nodes) && decide ([true] ∈ R.nodes) &&
    R.nodes.all fun w => decide (child g false w ∈ R.nodes) &&
      decide (child g true w ∈ R.nodes) &&
      !(root g (R.follow g w R.steps))

namespace Ray
variable {P : Rules}

private theorem RayStep (he : P 2 = []) (u : Word) (p : Mask) (n : Nat) :
    action P (expand P u) p (n+1) =
      action P (expand P (child (profile P) (p 0) u)) (shift p) n := by
  simp only [action,run_history,child_correct he,shift]

private theorem stable (R : Ray) (he : P 2 = []) (u : Word) (p : Mask) (n : Nat)
    (hp : ∀ j, p j = R.bit) :
    action P (expand P u) p n = (R.bit ^^ root (profile P) (R.follow (profile P) u n)) := by
  induction n generalizing u p with
  | zero =>
    change (p 0 ^^ parity (expand P u)) = _
    rw [hp,root_correct]; rfl
  | succ n ih =>
    rw [RayStep he,hp,follow,ih _ (shift p) (fun j => hp (j+1))]

def ConstantTail (R : Ray) (p : Mask) := ∃ k, ∀ n, k ≤ n → p n = R.bit

theorem preserves (R : Ray) (he : P 2 = []) (h : R.valid (profile P) = true)
    (w : Word) (p : Mask) (hp : R.ConstantTail p) :
    R.ConstantTail (action P (expand P w) p) := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h
  obtain ⟨⟨hf,ht⟩,hc⟩ := h
  have one (u : Word) (hu : u ∈ R.nodes) (q : Mask) (hq : R.ConstantTail q) :
      R.ConstantTail (action P (expand P u) q) := by
    obtain ⟨k,hk⟩ := hq
    refine ⟨k+R.steps,fun n hn => ?_⟩
    rw [show n = n-R.steps + R.steps by omega]
    let i := n-R.steps
    have hx : ∀ j, i ≤ j → q j = R.bit := fun j hj => hk j (by unfold i at hj; omega)
    change action P (expand P u) q (i+R.steps) = R.bit
    clear hk
    generalize i = d at hx ⊢
    induction d generalizing u q with
    | zero =>
      rw [Nat.zero_add,stable R he _ _ _ (fun j => hx j (by omega)),(hc u hu).2,Bool.xor_false]
    | succ d ih =>
      rw [Nat.succ_add,RayStep he]
      apply ih
      · cases q 0
        · exact (hc u hu).1.1
        · exact (hc u hu).1.2
      · exact fun j hj => hx (j+1) (by omega)
  induction w generalizing p with
  | nil =>
    have eq : action P (expand P []) p = p := by funext i; simp [expand,action]
    simpa [eq] using hp
  | cons i w ih =>
    have eq : expand P (i::w) = expand P [i] ++ expand P w := by simp [expand]
    rw [eq,action_append]
    exact ih _ (one [i] (by cases i; exact hf; exact ht) _ hp)

theorem excludes (R : Ray) {P : Rules} (he : P 2 = []) (h : R.valid (profile P) = true) :
    Missing P flat := by
  intro hw
  obtain ⟨u,hu⟩ := expand_exists he hw
  let p : Mask := fun _ => R.bit
  obtain ⟨k,hk⟩ := R.preserves he h u p ⟨0,fun _ _ => rfl⟩
  have eq := hk k (Nat.le_refl _)
  rw [(stream_iff.mp hu).2] at eq
  have hf : tail flat k = true := by
    match k with
    | 0 | 1 => rfl
    | j+2 => simp [tail,shift,Window.read,flat]
  simp [p,add,hf] at eq

end Ray
end ClockSpectra.Profile
