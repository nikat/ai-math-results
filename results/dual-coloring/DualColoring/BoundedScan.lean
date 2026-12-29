import DualColoring.UniformScan
import DualColoring.BoundedGraph
import DualColoring.BoundedFactor
import DualColoring.BoundedRows

/-!
# A word program for the residual scan

The scan maintains a bank of completed vertex tables and the product
of these tables. A push copies only the list of handles. Each vertex
table is computed once and shared between the push and the product.
-/

namespace DualColoring.Uniform.Bounded
variable {N t : Nat}

/-- A total fold body. The fold below invokes it only for legal vertices. -/
private def scanStep (K : Engine) (G : Graph) (rank : t ≤ N)
    (deg : ∀ v < N, G.complement.degree (List.range N) v < t)
    (xs e : Vec) (v : Nat) (r : Bank × Vec) : Bank × Vec :=
  if h : v < N then
    let a := (vertex K G rank deg xs e r.1 ⟨v,h⟩).val
    (r.1.push a, (product K.tab K.zero t a r.2).val)
  else r

private theorem scan_fold (K : Engine) (G : Graph) (rank : t ≤ N)
    (deg : ∀ v < N, G.complement.degree (List.range N) v < t)
    (xs e : Vec) (m : Nat) (hm : m ≤ N) :
    (scan K G rank deg xs e m hm).val =
      (List.range m).reverse.foldr (scanStep K G rank deg xs e) (#[], e) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.reverse_append]
    change _ = scanStep K G rank deg xs e m
      ((List.range m).reverse.foldr (scanStep K G rank deg xs e) (#[], e))
    rw [scanStep, dif_pos (show m < N from hm)]
    simp only [scan, bind_val, tick_val, ih]

private theorem bank_length (K : Engine) (G : Graph) (rank : t ≤ N)
    (deg : ∀ v < N, G.complement.degree (List.range N) v < t)
    (xs e : Vec) (l : List Nat) :
    (l.foldr (scanStep K G rank deg xs e) (#[], e)).1.size ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih =>
    rw [List.foldr_cons, List.length_cons, scanStep]
    split
    · simpa only [Array.size_push] using Nat.succ_le_succ ih
    · exact Nat.le_succ_of_le ih

end DualColoring.Uniform.Bounded

namespace DualColoring.Uniform.Bounded.Real
open Square Convolution

variable {Γ : Ctx} {W : Γ.X → CodeField} {G : Γ.X → Graph}
    {N t v m : Γ.X → Nat} {xs e : Γ.X → Vec} {a : Γ.X → Bank}

private theorem multipliers (hw : P Γ W) (hq : Small Γ (fun x => (W x).tab.q))
    (ht : P Γ t) (hk : ∀ x, t x ≤ Γ.k x)
    (iv : ∀ x, v x < N x) (he : P Γ e) (ha : P Γ a)
    (J : ∀ x, Slots (G x) (v x) (N x) (t x))
    (hp : P Γ (fun x => (J x).points)) (hi : P Γ (fun x => (J x).active))
    (si : Small Γ (fun x => (J x).active.length)) :
    D Γ (fun x => (walk (List.range (t x))
      (multiplier (direct (W x)) ⟨v x,iv x⟩ (J x) (e x) (a x))).val) := by
  have st : Small Γ t := (Small.n Γ).mono (fun x => Nat.le_trans (hk x) (Γ.hk x))
  simp only [walk_val]
  refine Real.map (ht.range st) (st.mono (fun _ => Nat.le_of_eq List.length_range))
    (fun x i => (multiplier (direct (W x)) ⟨v x,iv x⟩ (J x) (e x) (a x) i).val) ?_
  intro Δ p i hidx _
  have leaf : P Δ (fun y => slotLeaf (J (p.get y)) (i y)) :=
    (hp.lift p).atD hidx (num Δ 0)
  have active := hidx.mem (hi.lift p) (si.lift p)
  have selected : P Δ (fun y => if i y ∈ (J (p.get y)).active then
      (a (p.get y))[slotLeaf (J (p.get y)) (i y)]?.getD (e (p.get y)) else e (p.get y)) :=
    (active.cond ((ha.lift p).get leaf (he.lift p)) (he.lift p)).eq (fun _ => by simp)
  exact hidx.big.pair (Real.change (hw.lift p) (hq.lift p) (ht.lift p)
    (fun y => by rw [p.k]; exact hk _) (bool Δ true) (hp.lift p)
    (fun y => (J (p.get y)).length) selected)

private theorem vertex_d (hw : P Γ W) (hq : Small Γ (fun x => (W x).tab.q))
    (h : Adj Γ G) (hN : P Γ N) (ht : P Γ t) (hn : ∀ x, N x ≤ Γ.n x)
    (hk : ∀ x, t x ≤ Γ.k x) (rank : ∀ x, t x ≤ N x)
    (deg : ∀ x u, u < N x → (G x).complement.degree (List.range (N x)) u < t x)
    (hx : P Γ xs) (he : P Γ e) (ha : P Γ a) (hv : P Γ v) (iv : ∀ x, v x < N x) :
    D Γ (fun x => (vertex (direct (W x)) (G x) (rank x) (deg x) (xs x)
      (e x) (a x) ⟨v x,iv x⟩).val) := by
  let J := fun x => makeSlots (G x) (iv x) (rank x) (deg x _ (iv x))
  have hp := slot_points h hv hN ht hn iv rank (fun x => deg x _ (iv x))
  have hi := slot_active h hv hN ht hn iv rank (fun x => deg x _ (iv x))
  have st : Small Γ t := (Small.n Γ).mono (fun x => Nat.le_trans (hk x) (Γ.hk x))
  have si : Small Γ (fun x => (J x).active.length) :=
    st.mono (fun x => Nat.le_trans (J x).size (Nat.le_of_lt (deg x _ (iv x))))
  have ms := multipliers hw hq ht hk iv he ha J hp hi si
  simp only [vertex, bind_val, buildSlots_eq, tick_val]
  refine share (init_d h hv hN ht hk hw hx hn iv J hp hi) ?_
  intro Δ p initial
  refine share (ms.lift p) ?_
  intro Θ q ps
  let pq := p.comp q
  have kt : ∀ y, t (pq.get y) ≤ Θ.k y := fun y => by rw [pq.k]; exact hk _
  refine share (Real.factor (hw.lift pq) (ht.lift pq) kt (initial.lift q) ps
    ((st.lift pq).mono (fun _ => by simp [pq, Ext.comp]))) ?_
  intro Λ r out
  let u := pq.comp r
  exact Real.change (hw.lift u) (hq.lift u) (ht.lift u)
    (fun y => by rw [u.k]; exact hk _) (bool Λ false) (hp.lift u)
    (fun y => (J (u.get y)).length) out

private theorem scan_d (hw : P Γ W) (hq : Small Γ (fun x => (W x).tab.q))
    (h : Adj Γ G) (hN : P Γ N) (ht : P Γ t) (hn : ∀ x, N x ≤ Γ.n x)
    (hk : ∀ x, t x ≤ Γ.k x) (rank : ∀ x, t x ≤ N x)
    (deg : ∀ x u, u < N x → (G x).complement.degree (List.range (N x)) u < t x)
    (hx : P Γ xs) (he : P Γ e) (hm : P Γ m) (le : ∀ x, m x ≤ N x) :
    D Γ (fun x => (scan (direct (W x)) (G x) (rank x) (deg x) (xs x)
      (e x) (m x) (le x)).val) := by
  have sm : Small Γ m := (Small.n Γ).mono (fun x => Nat.le_trans (le x) (hn x))
  have sl : Small Γ (fun x => (List.range (m x)).reverse.length) :=
    sm.mono (fun _ => by simp)
  let step := fun x => scanStep (direct (W x)) (G x) (rank x) (deg x) (xs x) (e x)
  simp only [scan_fold]
  refine foldrSuffix (hm.layout sm) sl ((empty Γ (α := Vec)).pair he).big step ?_
  intro Δ p i r hi hr mem suffix
  have iv : ∀ y, i y < N (p.get y) := fun y =>
    Nat.lt_of_lt_of_le (List.mem_range.mp (List.mem_reverse.mp (mem y))) (le _)
  have sb : Small Δ (fun y => (r y).1.size) := by
    refine (sl.lift p).mono fun y => ?_
    obtain ⟨l, bound, eq⟩ := suffix y
    rw [eq]
    exact Nat.le_trans (bank_length _ _ _ _ _ _ l) bound
  have kt : ∀ y, t (p.get y) ≤ Δ.k y := fun y => by rw [p.k]; exact hk _
  refine share (vertex_d (hw.lift p) (hq.lift p) (h.lift p)
    (hN.lift p) (ht.lift p) (fun y => by rw [p.n]; exact hn _) kt
    (fun y => rank (p.get y)) (fun y => deg (p.get y))
    (hx.lift p) (he.lift p) hr.fst hi iv) ?_
  intro Θ q z
  have pushed := (hr.fst.lift q).push z (sb.lift q)
  have prod := Real.product ((hw.lift p).lift q) ((ht.lift p).lift q)
    (fun y => by rw [q.k]; exact kt _) z (hr.snd.lift q)
  refine (pushed.big.pair prod).eq ?_
  intro y
  unfold step scanStep
  rw [dif_pos (iv (q.get y))]
  rfl

/-- The complete residual computation admits one finite program. The
unit vector and the result of the scan are saved before their uses. -/
theorem residual (hw : P Γ W) (hq : Small Γ (fun x => (W x).tab.q))
    (h : Adj Γ G) (hN : P Γ N) (ht : P Γ t) (hn : ∀ x, N x ≤ Γ.n x)
    (hk : ∀ x, t x ≤ Γ.k x) (rank : ∀ x, t x ≤ N x)
    (deg : ∀ x v, v < N x → (G x).complement.degree (List.range (N x)) v < t x)
    (hx : P Γ xs) :
    D Γ (fun x => (Uniform.residualRun (direct (W x)) (G x) (rank x) (deg x) (xs x)).val) := by
  have st : Small Γ t := (Small.n Γ).mono (fun x => Nat.le_trans (hk x) (Γ.hk x))
  simp only [residualRun, bind_val, tick_val]
  refine share (Real.unitVec hw ht hk) ?_
  intro Δ p he
  refine share (scan_d (hw.lift p) (hq.lift p) (h.lift p) (hN.lift p)
    (ht.lift p) (fun y => by rw [p.n]; exact hn _)
    (fun y => by rw [p.k]; exact hk _) (fun y => rank (p.get y)) (fun y => deg (p.get y))
    (hx.lift p) he (hN.lift p) (fun _ => Nat.le_refl _)) ?_
  intro Θ q hr
  let u := p.comp q
  exact (hr.snd.read ((ht.layout st).lift u)
    ((st.lift u).mono (fun _ => by simp [Square.layout]))).big

end DualColoring.Uniform.Bounded.Real
