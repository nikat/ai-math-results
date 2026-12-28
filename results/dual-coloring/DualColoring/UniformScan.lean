import DualColoring.UniformRoot

/-!
# A single pass over the residual vertices

The bank stores one handle per completed vertex. A second handle holds the
running product. Neither the input to a substitution nor an earlier vertex
is recomputed when the product is updated.
-/
namespace DualColoring.Uniform
open Binary RAM RAM.Word Square Convolution Circuit

variable {N t : Nat}

def scan (K : Engine) (G : Graph) (rank : t ≤ N)
    (deg : ∀ v < N, G.complement.degree (List.range N) v < t)
    (xs e : Vec) : (m : Nat) → m ≤ N → Work (Bank × Vec)
  | 0, _ => pure (#[], e)
  | m+1, h => do
    let prev ← scan K G rank deg xs e m (Nat.le_of_lt h)
    let x ← vertex K G rank deg xs e prev.1 ⟨m,h⟩
    let a ← product K.tab K.zero t x prev.2
    tick 16 (prev.1.push x, a)

def residualRun (K : Engine) (G : Graph) (rank : t ≤ N)
    (deg : ∀ v < N, G.complement.degree (List.range N) v < t)
    (xs : Vec) : Work Nat := do
  let e ← unitVec K.zero K.one t
  let result ← scan K G rank deg xs e N (Nat.le_refl _)
  tick (64*(t+1)^2) (read result.2 (layout t))

section
variable (S : Supply) (G : Graph) (rank : t ≤ N)
    (deg : ∀ v < N, G.complement.degree (List.range N) v < t)
    (large : N ≤ S.values.length) (xs : List Nat) {e : Vec}

local notation "D" => spec S G rank deg large xs

theorem scan_rep (he : Rep S t e 1) (m : Nat) (hm : m ≤ N) :
    let r := (scan (engine S) G rank deg xs.toArray e m hm).val
    r.1.size = m ∧
    (∀ j < m, Rep S t (r.1[j]?.getD e) ((D).value () j)) ∧
    Rep S t r.2 (activeProd ((D).value ()) (fun _ => true) m) := by
  induction m with
  | zero => exact ⟨rfl,fun _ h => False.elim (Nat.not_lt_zero _ h),he⟩
  | succ m ih =>
    let r := (scan (engine S) G rank deg xs.toArray e m (Nat.le_of_lt hm)).val
    let x := (vertex (engine S) G rank deg xs.toArray e r.1 ⟨m,hm⟩).val
    obtain ⟨len,prev,prod⟩ := ih (Nat.le_of_lt hm)
    have curr : Rep S t x ((D).value () m) :=
      vertex_rep S G rank deg large xs ⟨m,hm⟩ he prev
    simp only [scan,bind_val,tick_val]
    refine ⟨by rw [Array.size_push,len], ?_, product_rep curr prod⟩
    intro j hj
    rw [Array.getElem?_push,len]
    split
    · subst j
      exact curr
    · exact prev j (by omega)

theorem residual_eq :
    (residualRun (engine S) G rank deg xs.toArray).val =
      enc S ((D).output ()) := by
  have result := (scan_rep S G rank deg large xs (unit_rep S t) N (Nat.le_refl N)).2.2
  have h := result (layout t) (mem_masks.mpr (List.Sublist.refl _))
  rw [Family.read_top] at h
  exact h

end

theorem scan_cost (K : Engine) (G : Graph) (rank : t ≤ N)
    (deg : ∀ v < N, G.complement.degree (List.range N) v < t)
    (xs e : Vec) (m : Nat) (hm : m ≤ N) :
    (scan K G rank deg xs e m hm).cost ≤
      m * (rootRate K.tab.q N t + (1080*(t+1)^4*2^t + 16)) := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    rw [Nat.succ_mul m]
    simp only [scan,bind_cost,tick_cost]
    exact Nat.add_le_add (ih _) (Nat.add_le_add (vertex_cost _ _ _ _ _ _ _ _)
      (Nat.add_le_add_right (product_cost_sharp _ _ _ _ _) 16))

theorem residual_cost (K : Engine) (G : Graph) (rank : t ≤ N)
    (deg : ∀ v < N, G.complement.degree (List.range N) v < t) (xs : Vec) :
    (residualRun K G rank deg xs).cost ≤
      100*(t+1)^2*2^t + (N * (rootRate K.tab.q N t + (1080*(t+1)^4*2^t + 16)) +
        64*(t+1)^2) := by
  simp only [residualRun,bind_cost,tick_cost]
  exact Nat.add_le_add (unit_cost _ _ _) (Nat.add_le_add_right (scan_cost _ _ _ _ _ _ _ _) _)

end DualColoring.Uniform
