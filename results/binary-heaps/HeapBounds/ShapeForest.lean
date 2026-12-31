import HeapBounds.ShapeRouting

/-!
# Ordinary work and terminal charges on the entire incomplete path

The cost model uses the exact unequal split probabilities and the
original operator for equal siblings. Costs internal to a 511-key
terminal block are an arbitrary price with bounded one-letter increments.
-/
namespace HeapBounds.Forest
open Truncation.Routing Upper.Nav SideRouting Terminal Terminal.Distribution ShapeCost
noncomputable section
set_option maxHeartbeats 2200000
set_option Elab.async false

/-- Final-high coefficient and empty-word price above the terminal blocks. -/
def V : ℕ → ℝ
  | 0 => 0
  | d+1 => (1-ph (size d))*(1+V d)

def U : ℕ → ℝ
  | 0 => 0
  | d+1 => 2*U d + (d+1:ℕ) + ph (size d)*V d

/-- The local price includes a vacant fill and all visits to this node.
    The recursive call sums the two equal marginal child prices. -/
def ordinary : ℕ → Pay
  | 0 => fun _ => 0
  | d+1 => fun w => 1+len w+(1-ph (size d))*lastHigh w+
      2*route (size d) (ordinary d) w

theorem ordinary_eq (d : ℕ) : ordinary d = Upper.Nav.affine (U d) d (V d) := by
  induction d with
  | zero => funext w; simp [ordinary,U,V,Upper.Nav.affine]
  | succ d ih =>
    funext w
    rw [ordinary,ih]
    dsimp only
    rw [route_affine,U,V,Upper.Nav.affine,Nat.cast_succ]
    unfold len
    ring

theorem ordinary_mean (d : ℕ) (ν : Distribution) :
    ν.E (ordinary d) = U d + d*ν.E len + V d*ν.E lastHigh := by
  rw [ordinary_eq]
  change ν.E (fun w => U d + d*len w + V d*lastHigh w) = _
  rw [ν.add,ν.add,ν.const,ν.scale,ν.scale]

theorem V_bounds (d : ℕ) : 0 ≤ V d ∧ V d ≤ d := by
  induction d with
  | zero => simp [V]
  | succ d ih =>
    have p := ph_nonneg (size d)
    have q : ph (size d) ≤ 1 := by linarith only [ph_pl (size d),pl_nonneg (size d)]
    have z : 0 ≤ 1+V d := by linarith only [ih.1]
    rw [V,Nat.cast_succ]
    exact ⟨mul_nonneg (sub_nonneg.mpr q) z,by linarith only [mul_nonneg p z,ih.2]⟩

theorem rate_mono {d j : ℕ} (h : j ≤ d) : rate d ≤ rate j :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

def index (d : ℕ) := (U d+d+2)/2^d

theorem index_step (d : ℕ) : index (d+1)-index d = ph (size d)*V d/2^(d+1) := by
  rw [index,index,U,Nat.cast_succ,pow_succ]
  field_simp
  ring

theorem index_drift (d : ℕ) :
    |index (d+1)-index d| ≤ rate d/2^d - rate (d+1)/2^(d+1) := by
  have p := ph_nonneg (size d)
  have u := mul_le_mul (size_high d) (V_bounds d).2 (V_bounds d).1
    (show 0 ≤ half d/512 by have := half_pos d; positivity)
  rw [index_step, abs_of_nonneg (div_nonneg (mul_nonneg p (V_bounds d).1) (by positivity)),
    rate_step,pow_succ]
  field_simp
  linarith only [u,scale_bound d,half_pos d,rate_pos d]

theorem side_limit :
    ∃ l : ℝ, ∀ d : ℕ, |U d - 2^d*l + (d+2)| ≤ rate d := by
  obtain ⟨l,t⟩ := Terminal.nested index (fun d => rate d / 2^d)
    (fun d => div_nonneg (rate_pos d).le (by positivity)) index_drift
  refine ⟨l,fun d => ?_⟩
  have a := t d
  rw [index,div_sub' (by positivity : (2:ℝ)^d ≠ 0),abs_div,
    abs_of_pos (by positivity : (0:ℝ)<2^d)] at a
  rw [show U d-2^d*l+(d+2) = U d+d+2-2^d*l by ring]
  exact (div_le_div_iff_of_pos_right (by positivity : (0:ℝ)<2^d)).mp a

def sideLaw (m j : ℕ) (μ : Distribution) := (splitAt m j).child μ
def nextLaw (m j : ℕ) (μ : Distribution) := (splitAt m j).other.child μ

def toll (m j : ℕ) (μ : Distribution) :=
  1+μ.E len+(1-(splitAt m j).r)*μ.E lastHigh

def stage (m j : ℕ) (μ : Distribution) :=
  toll m j μ + (sideLaw m j μ).E (ordinary (depth m j))

def shiftCost (m j : ℕ) (μ : Distribution) :=
  1+μ.E len + (depth m j:ℝ)*(splitAt m j).s*(1+μ.E len) - ((depth m j:ℝ)+2)

theorem last_nonneg (μ : Distribution) : 0 ≤ μ.E lastHigh := by
  apply μ.positive
  intro w
  induction w using List.reverseRecOn with
  | nil => simp [lastHigh]
  | append_singleton w t _ =>
    cases t <;> simp [snoc]

theorem last_bound {j : ℕ} {μ : Distribution} (ok : Ready j μ) :
    μ.E lastHigh ≤ half j := by
  apply ok.last.trans
  rw [half,div_pow,one_pow,pow_succ]
  exact one_div_le_one_div_of_le (by positivity) (by linarith [show (0:ℝ)<2^j by positivity])

theorem exceptions (m j : ℕ) {μ : Distribution} (ok : Ready (j+1) μ) :
    |(1-(splitAt m j).r)*μ.E lastHigh +
      V (depth m j)*(sideLaw m j μ).E lastHigh| ≤ 2*rate j := by
  have n := last_nonneg μ
  have p := last_nonneg (sideLaw m j μ)
  have b := V_bounds (depth m j)
  have a := (splitAt m j).r0
  have c := (splitAt m j).r1
  have h : (depth m j:ℝ) ≤ j+1 := by exact_mod_cast (depth_range m j).2
  have t := mul_le_mul (b.2.trans h)
    (show (sideLaw m j μ).E lastHigh ≤ half j from last_bound (split_ready m j ok).1)
    p (by positivity)
  have k := last_bound ok
  rw [half_step] at k
  rw [abs_of_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr c) n) (mul_nonneg b.1 p))]
  linarith only [t,k,mul_nonneg a n,scale_bound j,half_pos j]

/-- Normalizing at height k fixes the price for every side of
    depth at most k. -/
theorem side_finite {d k : ℕ} (le : d ≤ k) :
    |U d - 2^d*index k + (d+2)| ≤ rate d := by
  have a := Terminal.finite_drift index (fun j => rate j / 2^j)
    (fun j => div_nonneg (rate_pos j).le (by positivity)) index_drift le
  rw [index,div_sub' (by positivity : (2:ℝ)^d ≠ 0),abs_div,
    abs_of_pos (by positivity : (0:ℝ)<2^d)] at a
  rw [show U d-2^d*index k+(d+2) = U d+d+2-2^d*index k by ring]
  exact (div_le_div_iff_of_pos_right (by positivity : (0:ℝ)<2^d)).mp a

theorem stage_bound (m j : ℕ) {k : ℕ} (le : j+1 ≤ k)
    {μ : Distribution} (ok : Ready (j+1) μ) :
    |stage m j μ - 2^depth m j*index k - shiftCost m j μ| ≤ 3*rate j := by
  have r := side_finite ((depth_range m j).2.trans le)
  have a := abs_le.mp (r.trans (rate_mono (depth_range m j).1))
  have b := abs_le.mp (exceptions m j ok)
  have h : (sideLaw m j μ).E len = (splitAt m j).s*(1+μ.E len) := Branch.mean _ _
  rw [stage,ordinary_mean,h,toll,shiftCost,abs_le]
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

def pathCost (m s : ℕ) (μ : Distribution) :=
  Path.charge s (residue m (s+9)) (μ.E len)

theorem path_step (m j : ℕ) (μ : Distribution) :
    pathCost m (j+1) μ = shiftCost m j μ + pathCost m j (nextLaw m j μ) := by
  rw [pathCost,pathCost,Path.charge,Nat.succ_add,halve,shiftCost,depth_digit,
    nextLaw,Branch.mean]
  unfold splitAt x
  rfl

def blocks (m s : ℕ) : ℕ := ∑ j ∈ Finset.range s, 2^depth m j

theorem blocks_step (m j : ℕ) :
    blocks m (j+1) = 2^depth m j + blocks m j := by
  rw [blocks,blocks,Finset.sum_range_succ,add_comm]

theorem volume (m s : ℕ) :
    Path.volume m s = 512 * blocks m s + Path.volume m 0 := by
  induction s with
  | zero => simp [blocks]
  | succ j ih =>
    rw [blocks_step,(Path.sizes m j).1,depth_volume,ih,mul_add,add_assoc]

def stages (m : ℕ) : ℕ → Distribution → ℝ
  | 0, _ => 0
  | j+1, μ => stage m j μ + stages m j (nextLaw m j μ)

/-- The complete path of ordinary prices, before using the formula for
    the binary digits. The residual term is deliberately omitted. -/
theorem stages_bound (m s : ℕ) {k : ℕ} (le : s ≤ k)
    {μ : Distribution} (ok : Ready s μ) :
    |stages m s μ - blocks m s*index k - pathCost m s μ| ≤ 12*(1-rate s) := by
  induction s generalizing μ with
  | zero => simp [stages,blocks,pathCost,Path.charge,rate]
  | succ j ih =>
    have a := abs_le.mp (stage_bound m j le ok)
    have b := abs_le.mp (ih (by omega) (μ:= nextLaw m j μ) (split_ready m j ok).2)
    rw [path_step,stages,blocks_step,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,
      rate_step,abs_le]
    constructor <;> linarith only [a.1,a.2,b.1,b.2]

theorem ordinary_path (m s : ℕ) {k : ℕ} (le : s ≤ k) :
    |stages m s (point []) - blocks m s*index k + correction m (s+9)| ≤ 24 := by
  have a := abs_le.mp (stages_bound m s le (Ready.start s))
  have b := abs_le.mp (Path.approximation m s)
  rw [pathCost,E_point,show len [] = 0 by simp [len]] at a
  rw [abs_le]
  constructor <;> linarith only [a.1,a.2,b.1,b.2,rate_pos s]

section Mixtures
variable {ι : Type} [Fintype ι]

def average (p f : ι → ℝ) : ℝ := ∑ z, p z*f z

structure Law (p : ι → ℝ) : Prop where
  pos : ∀ z, 0 ≤ p z
  mass : ∑ z, p z = 1

theorem average_bound {p f : ι → ℝ} (hp : Law p) {L : ℝ} (h : ∀ z, |f z| ≤ L) :
    |average p f| ≤ L := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ z, p z * L := Finset.sum_le_sum fun z _ => by
      rw [abs_mul,abs_of_nonneg (hp.pos z)]
      exact mul_le_mul_of_nonneg_left (h z) (hp.pos z)
    _ = L := by rw [←Finset.sum_mul,hp.mass,one_mul]

theorem average_change {p q f : ι → ℝ} {L A : ℝ} (hl : 0 ≤ L)
    (h : ∀ z, |f z| ≤ L) (diff : ∑ z, |q z-p z| ≤ A) :
    |average q f - average p f| ≤ A*L := by
  rw [average,average,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ z, |q z-p z| * L := Finset.sum_le_sum fun z _ => by
      rw [←sub_mul,abs_mul]
      exact mul_le_mul_of_nonneg_left (h z) (abs_nonneg _)
    _ ≤ A*L := by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right diff hl

/-- The same finite reference height is used on every side. -/
structure Prices (f : ι → Pay) (L : ℝ) (a c : ι → ℝ) (k : ℕ) : Prop where
  slope : ∀ z, |a z| ≤ L
  empty : ∀ z, 2^k*c z = total (f z) k [] + a z
  bound : ∀ z m j μ, j+1 ≤ k → Ready (j+1) μ →
    let ν := sideLaw m j μ
    let d := depth m j
    |ν.E (total (f z) d) - 2^d*c z - a z*(ν.E len-1)| ≤ 163*L*rate d

omit [Fintype ι] in
theorem prices {f : ι → Pay} {L : ℝ} (h : ∀ z, Lipschitz (f z) L) (k : ℕ) :
    Prices f L (fun z => unitSlope (f z) k) (fun z => centered (f z) k) k := by
  refine ⟨fun z => (fits_finite (h z) (Nat.le_refl k)).1,?_,?_⟩
  · intro z
    rw [centered]
    field_simp
  · intro z m j μ le ok
    let ν := sideLaw m j μ
    have r := (split_ready m j ok).1
    have p : ν.E high ≤ 1/2^depth m j :=
      r.chance.trans (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (depth_range m j).2))
    have b := ((depth_range m j).2.trans le)
    simpa only [ν,rate,show (162:ℝ)+1=163 by norm_num] using
      affine_finite (h z) b ν 1 (by norm_num) r.second p

/-- The common law p and the per-side laws q. Each side contains
    exactly 2^d slots. D is a bound for the total rounding discrepancy
    in *counts* on one side. -/
structure Placement (m s : ℕ) (D : ℝ) (p : ι → ℝ) (q : ℕ → ι → ℝ) : Prop where
  common : Law p
  nonneg : 0 ≤ D
  side : ∀ j < s, Law (q j)
  diff : ∀ j < s, ∑ z, |q j z-p z| ≤ D*half (depth m j)

def bill (f : ι → Pay) (m j : ℕ) (q : ℕ → ι → ℝ) (μ : Distribution) :=
  average (q j) fun z => (sideLaw m j μ).E (total (f z) (depth m j))

theorem bill_center {f : ι → Pay} {L : ℝ} {a c : ι → ℝ} {k : ℕ} (u : Prices f L a c k)
    {m j : ℕ} (le : j+1 ≤ k) {q : ℕ → ι → ℝ} (hq : Law (q j)) {μ : Distribution}
    (ok : Ready (j+1) μ) :
    |bill f m j q μ - 2^depth m j*average (q j) c -
      average (q j) a*((sideLaw m j μ).E len-1)| ≤ 163*L*rate (depth m j) := by
  have h := average_bound hq (fun z => u.bound z m j μ le ok)
  simp only [average,mul_sub,Finset.sum_sub_distrib,←mul_assoc,←Finset.sum_mul] at h
  rw [bill,average,average,average,Finset.mul_sum]
  simp only [←mul_assoc,mul_sub]
  simpa only [mul_comm (2^depth m j:ℝ)] using h

def sideError (L D : ℝ) : ℝ := (163+2*D)*L

theorem bill_bound {f : ι → Pay} {L : ℝ} {a c : ι → ℝ} {k : ℕ} (u : Prices f L a c k) (hl : 0 ≤ L)
    {m j : ℕ} (le : j+1 ≤ k) {D : ℝ} {p : ι → ℝ} {q : ℕ → ι → ℝ} (z : Placement m (j+1) D p q)
    {μ : Distribution} (ok : Ready (j+1) μ) :
    |bill f m j q μ - 2^depth m j*average (q j) c -
      average p a*((sideLaw m j μ).E len-1)| ≤ sideError L D*rate j := by
  have b := abs_le.mp (bill_center (m:=m) u le (z.side j (by omega)) ok)
  have v := average_change hl u.slope (z.diff j (by omega))
  have x : 0 ≤ (sideLaw m j μ).E len :=
    Distribution.positive _ (by intro w; unfold len; positivity)
  have y : (sideLaw m j μ).E len ≤ 3 := (split_ready m j ok).1.first
  have e : |(sideLaw m j μ).E len-1| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith
  have hd := z.nonneg
  have r := half_pos (depth m j)
  have k := mul_le_mul v e (abs_nonneg _) (by positivity)
  rw [←abs_mul,abs_le] at k
  have ds := rate_mono (depth_range m j).1
  have dh := (half_le _).trans ds
  rw [sideError,abs_le]
  constructor <;> linarith only [b.1,b.2,k.1,k.2,mul_le_mul_of_nonneg_left ds hl,
    mul_le_mul_of_nonneg_left dh (mul_nonneg hd hl)]

def terminal (f : ι → Pay) (m : ℕ) (q : ℕ → ι → ℝ) : ℕ → Distribution → ℝ
  | 0, _ => 0
  | j+1, μ => bill f m j q μ + terminal f m q j (nextLaw m j μ)

def base (c : ι → ℝ) (m s : ℕ) (q : ℕ → ι → ℝ) :=
  ∑ j ∈ Finset.range s, (2:ℝ)^depth m j * average (q j) c

theorem terminal_bound {f : ι → Pay} {L : ℝ} {a c : ι → ℝ} {k : ℕ} (u : Prices f L a c k)
    (hl : 0 ≤ L) {m s : ℕ} (le : s ≤ k) {D : ℝ} {p : ι → ℝ} {q : ℕ → ι → ℝ}
    (z : Placement m s D p q) {μ : Distribution} (ok : Ready s μ) :
    |terminal f m q s μ - base c m s q - average p a*μ.E len| ≤
      3*L + 4*sideError L D*(1-rate s) := by
  induction s generalizing μ with
  | zero =>
    have x : 0 ≤ μ.E len := μ.positive (by intro w; unfold len; positivity)
    have b := mul_le_mul (average_bound z.common u.slope) ok.first x hl
    rw [mul_comm L,←abs_of_nonneg x,←abs_mul] at b
    simpa [terminal,base,rate] using b
  | succ j ih =>
    have t : Placement m j D p q :=
      ⟨z.common,z.nonneg,fun i hi => z.side i (by omega),fun i hi => z.diff i (by omega)⟩
    have h := abs_le.mp (ih (by omega) t (μ:=nextLaw m j μ) (split_ready m j ok).2)
    have b := abs_le.mp (bill_bound u hl le z ok)
    have e : (sideLaw m j μ).E len + (nextLaw m j μ).E len = 1+μ.E len :=
      Branch.length_split _ _
    rw [terminal,base,Finset.sum_range_succ,←base,rate_step,abs_le]
    constructor <;> linarith only [h.1,h.2,b.1,b.2,congrArg (average p a * ·) e]

def budget (L D : ℝ) := 24 + 3*L + 4*sideError L D

/-- Conditional on the counts and placement. The only costs still
    outside this model are population formation and the residual tree. -/
def charge (f : ι → Pay) (m s : ℕ) (q : ℕ → ι → ℝ) :=
  stages m s (point []) + terminal f m q s (point [])

theorem total_bound {f : ι → Pay} {L : ℝ} {a c : ι → ℝ} {k : ℕ} (u : Prices f L a c k)
    (hl : 0 ≤ L) {m s : ℕ} (le : s ≤ k) {D : ℝ} {p : ι → ℝ} {q : ℕ → ι → ℝ} (z : Placement m s D p q) :
    |charge f m s q - (blocks m s*index k+base c m s q) + correction m (s+9)| ≤ budget L D := by
  have a := abs_le.mp (ordinary_path m s le)
  have b := abs_le.mp (terminal_bound u hl le z (Ready.start s))
  rw [E_point,show len [] = 0 by simp [len],mul_zero] at b
  have n : 0 ≤ sideError L D := by have := z.nonneg; unfold sideError; positivity
  rw [charge,budget,abs_le]
  constructor <;> linarith only [a.1,a.2,b.1,b.2,mul_nonneg n (rate_pos s).le]

end Mixtures

#print axioms ordinary_eq
#print axioms side_limit
#print axioms volume
#print axioms ordinary_path
#print axioms side_finite
#print axioms prices
#print axioms terminal_bound
#print axioms total_bound

end
end HeapBounds.Forest
