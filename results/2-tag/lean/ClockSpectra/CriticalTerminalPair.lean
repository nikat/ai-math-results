import ClockSpectra.CriticalTerminalBase

/-! Exact dynamics of a stripe containing both upper copies. -/

namespace ClockSpectra.CriticalTerminal
open Profile Terminal
variable {P : Rules} {u v : L}

def Sync (P : Rules) (u v : L) : Prop :=
  ∃ x, sweep P x u = u ++ u ∧ sweep P (!x) u = v ++ v

def Cross (P : Rules) (u v : L) : Prop :=
  ∀ x, sweep P x u = u ++ v ∨ sweep P x u = v ++ u

def doubles (P : Rules) (u : L) : Bool :=
  (sweep P false u == u ++ u) || (sweep P true u == u ++ u)

theorem sync_doubles (hs : Sync P u v) : doubles P u = true := by
  obtain ⟨x,hx,_⟩ := hs
  cases x <;> simp [doubles,hx]

theorem cross_doubles (hc : Cross P u v) (hu : u ≠ []) (hv : ∀ x, sweep P x v = []) :
    doubles P u = false := by
  have hn : u ≠ v := by
    intro he
    have hx := hc false
    rw [he,hv] at hx
    have ht : v = [] := by simpa using hx
    exact hu (he.trans ht)
  have hl (x) : sweep P x u ≠ u ++ u := by
    rcases hc x with h|h <;> rw [h] <;> simp [Ne.symm hn]
  simp [doubles,hl]

theorem growth (h0 : parity u = false) (hne : u ≠ []) (hs : Sync P u v) :
    ¬ Bounded P u := by
  obtain ⟨x,hx,_⟩ := hs
  have double (k) : sweep P x (pow u k) = pow u (k+k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ,sweep_append,hx,h0,Bool.xor_false,ih]
      rw [show k+1+(k+1) = k+k+1+1 by omega,pow_succ,pow_succ,List.append_assoc]
  have length (k) : k ≤ (pow u k).length := by
    have hu := List.length_pos_iff.mpr hne
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,List.length_append]; omega
  rintro ⟨M,hM⟩
  suffices ∀ t j, 0 < j → M < j+t →
      (∀ xs, (run P (pow u j) xs).length ≤ M) → False by
    exact this M 1 (by decide) (by omega) (fun xs => by simpa using hM xs)
  intro t
  induction t with
  | zero =>
    intro j _ ht hall
    have he : (pow u j).length ≤ M := hall []
    have := length j
    omega
  | succ t ih =>
    intro j hj ht hall
    exact ih (j+j) (by omega) (by omega) (fun xs => by
      rw [← double];exact hall (x::xs))


theorem sync_atomic (hs : Sync P u v) (hp : parity u = true)
    (hv : ∀ x, sweep P x v = []) : Atomic P false u := by
  obtain ⟨z,hz,hn⟩ := hs
  let a := u ++ u
  let b := v ++ v
  have hb (x) : sweep P x b = [] := by simp [b,sweep_append,hv]
  have ha (x) : sweep P x a = a ++ b ∨ sweep P x a = b ++ a := by
    rw [show a = u ++ u from rfl,sweep_append,hp]
    rcases (show x = z ∨ x = !z by cases x <;> cases z <;> decide) with rfl|rfl
    · left; simp [hz,hn,b]
    · right; simp [hz,hn,b]
  have hx (w : L) (hw : w = a ++ b ∨ w = b ++ a) : Realizes P w zero := by
    apply stable_two P (a ++ b) (b ++ a) false
      (by simp [a,b,parity_append]) (by simp [a,b,parity_append]) _ w hw
    rintro _ (rfl|rfl) x
    · rw [sweep_append,hb,List.append_nil]
      exact ha x
    · rw [sweep_append,hb,List.nil_append]
      exact ha _
  have za : Realizes P a zero :=
    realizes_iff.mpr ⟨by simp [a,zero,parity_append],fun x => hx _ (ha x)⟩
  have zb : Realizes P b zero := by
    have ht := dead_atomic P b hb
    unfold Atomic at ht
    rw [show parity b = false by simp [b,parity_append],atom_false] at ht
    exact ht
  refine realizes_iff.mpr ⟨rfl,fun x => ?_⟩
  rcases (show x = z ∨ x = !z by cases x <;> cases z <;> decide) with rfl|rfl
  · rw [hz]; exact za
  · rw [hn]; exact zb

theorem cross_pairs (hc : Cross P u v) (hv : ∀ x, sweep P x v = [])
    (w : L) (hw : w = u ++ v ∨ w = v ++ u) :
    Realizes P w (fun _ => parity u ^^ parity v) := by
  apply stable_two P (u ++ v) (v ++ u) _
    (parity_append _ _) (by rw [parity_append,Bool.xor_comm]) _ w hw
  rintro _ (rfl|rfl) x
  · rw [sweep_append,hv,List.append_nil]
    exact hc x
  · rw [sweep_append,hv,List.nil_append]
    exact hc _

theorem cross_atomic (hc : Cross P u v) (hp : parity u = parity v)
    (hv : ∀ x, sweep P x v = []) : Atomic P false u := by
  refine realizes_iff.mpr ⟨rfl,fun x => ?_⟩
  have he := cross_pairs hc hv _ (hc x)
  rw [hp,Bool.xor_self] at he
  exact he

end ClockSpectra.CriticalTerminal
