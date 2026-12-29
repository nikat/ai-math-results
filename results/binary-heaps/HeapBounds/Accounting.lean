import HeapBounds.Pricing

namespace HeapBounds
open Filter Topology Pricing

/-- Normalized expectations for a single perfect size. The frontier includes
ordinary continuation through the remaining upper levels. The top four
fields are frontier prices before and after the three adaptive layers. -/
structure Ledger where
  f5 : ℝ
  f6 : ℝ
  f7 : ℝ
  f8 : ℝ
  base : ℝ
  a5 : ℝ
  g6 : ℝ
  g7 : ℝ
  g8 : ℝ
  a6 : ℝ
  a7 : ℝ
  a8 : ℝ

def Ledger.valid (L : Ledger) (k : ℕ) : Prop :=
  L.f5 = L.base + L.a5 ∧
  L.f6 = L.f5 + L.g6 + L.a6 ∧
  L.f7 = L.f6 + L.g7 + L.a7 ∧
  L.f8 = L.f7 + L.g8 + L.a8 ∧
  ∃ (s : Tree) (p : Prog), Perfect k s ∧ Fits s.keys.length s ∧
    Good s.keys.length s p ∧ mean s.keys.length p = L.f8 * (2:ℝ)^k

theorem Ledger.cancel {L : Ledger} {k : ℕ} (h : L.valid k) :
    L.f8 = L.base + L.a5 + (L.g6 + L.g7 + L.g8) + (L.a6 + L.a7 + L.a8) := by
  rw [h.2.2.2.1,h.2.2.1,h.2.1,h.1]
  ring

/-- A local certificate interface. These hypotheses express the unformalized
link to the comparison algorithm, the limiting inventories and the prices.
In particular there is no all-size bound among the hypotheses. -/
structure LocalLaws (L : ℕ → Ledger) (p : Prices) (b a : ℝ) : Prop where
  programs : ∀ᶠ k in atTop, (L k).valid k
  base : Tendsto (fun k => (L k).base) atTop (𝓝 b)
  atFive : Tendsto (fun k => (L k).a5) atTop (𝓝 a)
  g6 : Tendsto (fun k => (L k).g6) atTop (𝓝 (y/128*p.guard6))
  g7 : Tendsto (fun k => (L k).g7) atTop (𝓝 (q7/256*p.guard7))
  g8 : Tendsto (fun k => (L k).g8) atTop (𝓝 (q8/512*p.guard8))
  a6 : Tendsto (fun k => (L k).a6) atTop (𝓝 (v*(126/127)/63/2/128*p.first6))
  a7 : Tendsto (fun k => (L k).a7) atTop (𝓝 (w6*(254/255)/127/2/256*p.first7))
  a8 : Tendsto (fun k => (L k).a8) atTop (𝓝 (w7*(510/511)/255/2/512*p.first8))

theorem LocalLaws.limit {L p b a} (h : LocalLaws L p b a) :
    Tendsto (fun k => (L k).f8) atTop (𝓝 (b + a + guards p + firsts p)) := by
  apply (((h.base.add h.atFive).add ((h.g6.add h.g7).add h.g8)).add
    ((h.a6.add h.a7).add h.a8)).congr'
  exact h.programs.mono fun k hk => (Ledger.cancel hk).symm

/-- Select one finite perfect comparison tree. The overhead to be reserved
for the later joins goes to zero after normalization. -/
theorem rate_of_limit {L : ℕ → Ledger} {r c : ℝ}
    (hv : ∀ᶠ k in atTop, (L k).valid k)
    (hl : Tendsto (fun k => (L k).f8) atTop (𝓝 r)) (hr : r < c) :
    PerfectRate c := by
  obtain ⟨d,hd,he⟩ := exists_between hr
  obtain ⟨K,hK⟩ := eventually_atTop.1 (hv.and (hl.eventually (gt_mem_nhds hd)))
  obtain ⟨k,hk,delta⟩ := absorb_at_height 0 (sub_pos.mpr he) K
  obtain ⟨e,f⟩ := hK k hk
  obtain ⟨s,p,hs,fs,hp,cost⟩ := e.2.2.2.2
  refine ⟨k,s,p,hs,fs,hp,?_⟩
  rw [cost]
  change (L k).f8 < d at f
  linarith [mul_le_mul_of_nonneg_right f.le (show (0:ℝ) ≤ 2^k by positivity)]

theorem from_accounting {L p b a} (h : LocalLaws L p b a)
    (hb : b ≤ 1.519025219) (ha : a ≤ -0.0000077245) (hp : UpperPrices p) :
    Achievable 1.518977 := by
  apply PerfectRate.achievable
  apply rate_of_limit h.programs h.limit
  obtain ⟨g,f⟩ := price_bound p hp
  linarith

theorem eventual_bound {c d : ℝ} (h : Achievable c) (hcd : c < d) :
    ∀ᶠ n : ℕ in atTop, ∃ (j : ℕ) (s : Tree) (p : Prog),
      Complete j s ∧ Fits n s ∧ s.keys.length = n ∧ Good n s p ∧ mean n p < d * n := by
  obtain ⟨D,hh⟩ := h
  obtain ⟨N,hN⟩ := exists_nat_gt (D / (d-c))
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨j,s,p,w,x',y',z',cost⟩ := hh n
  have h' : D / (d-c) < n := hN.trans_le (by exact_mod_cast hn)
  refine ⟨j,s,p,w,x',y',z',?_⟩
  linarith [(div_lt_iff₀ (sub_pos.mpr hcd)).mp h']

theorem bound_151898 {L p b a} (h : LocalLaws L p b a)
    (hb : b ≤ 1.519025219) (ha : a ≤ -0.0000077245) (hp : UpperPrices p) :
    ∀ᶠ n : ℕ in atTop, ∃ (j : ℕ) (s : Tree) (q : Prog),
      Complete j s ∧ Fits n s ∧ s.keys.length = n ∧ Good n s q ∧ mean n q < 1.51898 * n :=
  eventual_bound (from_accounting h hb ha hp) (by norm_num)

end HeapBounds
