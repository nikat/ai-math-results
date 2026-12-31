import HeapBounds.Contraction

/-!
# Terminal prices after ordinary levels

For a price f on words with bounded one-letter increments, use the
published routing operator at height eight. The aggregate price is
the sum over all positions on one perfect side. False means low.
-/

namespace HeapBounds.Terminal
open Truncation.Routing
noncomputable section
set_option maxHeartbeats 1500000
set_option Elab.async false

/-- t low letters. -/
def low (t : ℕ) : Word := List.replicate t false

theorem low_snoc (t : ℕ) : low (t+1) = low t ++ [false] := by
  simp [low,List.replicate_add]

theorem low_cons (t : ℕ) : low (t+1) = false :: low t := by
  simp [low,List.replicate_succ]

/-- Apply n independent fair increments to i. -/
def walk (a : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, i => a i
  | n+1, i => (walk a n i + walk a n (i+1))/2

def Spread (a : ℕ → ℝ) (D : ℝ) := ∀ i : ℕ, |a i - a 0| ≤ D*i

theorem walk_bound {a : ℕ → ℝ} {L : ℝ} (h : ∀ i, |a i| ≤ L) (n i : ℕ) :
    |walk a n i| ≤ L := by
  induction n generalizing i with
  | zero => exact h i
  | succ n ih =>
    rw [walk, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [abs_add_le (walk a n i) (walk a n (i+1)), ih i, ih (i+1)]

def slope (f : Pay) (t : ℕ) := f (low (t+1))-f (low t)

theorem slope_bound {f : Pay} {L : ℝ} (h : Lipschitz f L) (t : ℕ) : |slope f t| ≤ L := by
  rw [slope, low_snoc]
  exact h _ _

/-! Compare a real increment with its all-low binomial approximation.
    This uses the two conditional directions in the original scanner. -/

def last (f : Pay) (m n : ℕ) (z : State) :=
  scan m (low n ++ [false]) (fun s => f s.2) z -
  scan m (low n) (fun s => f s.2) z

def gain (f : Pay) (m n : ℕ) (w : Word) :=
  last f m n (false,w)+last f m n (true,w)

theorem pair_bound {f : Pay} {L : ℝ} (h : Lipschitz f L) (m n : ℕ) (v w : Word) :
    |last f m n (false,v)+last f m n (true,w)| ≤ L := by
  apply (abs_add_le _ _).trans
  simp only [last, scan_append]
  exact (h.single m false).scan m (low n) v w

theorem gain_zero (f : Pay) (m : ℕ) (w : Word) :
    gain f m 0 w = ph m * (f (w++[true])-f w) + (1-ph m) * (f (w++[false])-f w) := by
  have b : pl m = (1-ph m)/2 := by linarith only [ph_pl m]
  simp [gain, last, low, scan, next, emit, b]
  ring

theorem gain_step (f : Pay) (m n : ℕ) (w : Word) :
    gain f m (n+1) w =
      ph m*(last f m n (false,w) + last f m n (true,w++[true])) +
      pl m*(gain f m n w+gain f m n (w++[false])) := by
  simp only [gain,last,low_cons n,List.cons_append,scan,next,emit,
    ite_true,Bool.false_eq_true,ite_false]
  ring

theorem gain_initial {f : Pay} {L : ℝ} (h : Lipschitz f L) (m i : ℕ) :
    |gain f m 0 (low i)-slope f i| ≤ 2*L*ph m := by
  rw [gain_zero, slope, low_snoc]
  have a := h (low i) true
  have b := h (low i) false
  rw [abs_le] at a b ⊢
  have p := ph_nonneg m
  constructor <;> nlinarith

private theorem mix_error (m : ℕ) {a b c u v L E : ℝ}
    (p : 0 ≤ E) (h : |c| ≤ L) (g : |(a+b)/2| ≤ L)
    (x : |u-a| ≤ E) (y : |v-b| ≤ E) :
    |ph m*c + pl m*(u+v) - (a+b)/2| ≤ 2*L*ph m+E := by
  have r := ph_nonneg m
  have s := pl_nonneg m
  have eq : ph m*c + pl m*(u+v) - (a+b)/2 =
      ph m*(c-(a+b)/2)+pl m*((u-a)+(v-b)) := by
    have e := congrArg (fun z => z*(a+b)/2) (ph_pl m)
    linarith only [e]
  rw [eq]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg r, abs_of_nonneg s]
  have u1 := mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h g)) r
  have u2 := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add x y)) s
  have u3 := mul_le_mul_of_nonneg_right (show 2*pl m ≤ 1 by linarith only [r,ph_pl m]) p
  linarith only [u1,u2,u3]

theorem gain_walk {f : Pay} {L : ℝ} (h : Lipschitz f L) (m n i : ℕ) :
    |gain f m n (low i)-walk (slope f) n i| ≤ 2*L*((n:ℝ)+1)*ph m := by
  induction n generalizing i with
  | zero => simpa [walk] using gain_initial h m i
  | succ n ih =>
    have p : 0 ≤ L := (abs_nonneg _).trans (h [] false)
    have q := ph_nonneg m
    rw [gain_step, walk, Nat.cast_succ]
    have z := ih (i+1)
    rw [low_snoc] at z
    apply (mix_error m (by positivity) (pair_bound h m n (low i) (low i++[true]))
      (walk_bound (slope_bound h) (n+1) i) (ih i) z).trans
    linarith

/-- Two symmetric children give the sum over both initial choices. -/
def grow (m : ℕ) (f : Pay) : Pay := fun w => 2*route m f w

theorem grow_low (f : Pay) (m t : ℕ) :
    slope (grow m f) t = gain f m (t+1) [] := by
  simp only [slope,grow,route]
  rw [← low_cons,← low_cons,low_snoc (t+1)]
  unfold gain last
  ring

theorem grow_nil (f : Pay) (m : ℕ) :
    grow m f [] = 2*f [] + gain f m 0 [] := by
  simp only [grow, route, gain, last, low, List.replicate_zero, List.nil_append, scan]
  ring

theorem grow_bound {f : Pay} {L : ℝ} (h : Lipschitz f L) (m : ℕ) :
    Lipschitz (grow m f) L := by
  intro w x
  unfold grow
  rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [h.route_half m w x]

theorem grow_approx {f : Pay} {L : ℝ} (h : Lipschitz f L) (m t : ℕ) :
    |slope (grow m f) t - walk (slope f) (t+1) 0| ≤
      2*L*((t:ℝ)+2)*ph m := by
  rw [grow_low]
  have a := gain_walk h m (t+1) 0
  rw [Nat.cast_succ] at a
  simpa [low,show (t:ℝ)+1+1=t+2 by ring] using a

/-- Total price at the 2^d terminal positions on a perfect side. -/
def total (f : Pay) (d : ℕ) : Pay := fun w => 2^d * iter 8 f d w

def size (d : ℕ) : ℕ := 2^(8+d+1)-1

theorem total_step (f : Pay) (d : ℕ) : total f (d+1) = grow (size d) (total f d) := by
  have line (m : ℕ) (v : Word) (b : Law) (s : State) :
      scan m v (fun z => 2^d * b z) s = 2^d * scan m v b s := by
    induction v generalizing s with
    | nil => rfl
    | cons t v ih =>
      cases t <;> simp only [scan, next, ite_true, Bool.false_eq_true, ite_false, ih]
      ring
  funext w
  simp only [grow,total,iter,size,route,line _ _ (fun z => iter 8 f d z.2)]
  ring

theorem total_bound {f : Pay} {L : ℝ} (h : Lipschitz f L) (d : ℕ) :
    Lipschitz (total f d) L := by
  induction d with
  | zero => simpa [Lipschitz,total,iter] using h
  | succ d ih => rw [total_step]; exact grow_bound ih _

def rate (d : ℕ) : ℝ := (3/4)^d
def half (d : ℕ) : ℝ := (1/2)^d

theorem size_high (d : ℕ) : ph (size d) ≤ half d / 512 := by
  have val : (512:ℕ)*2^d = 2^(8+d+1) := by rw [pow_succ,pow_add]; ring
  have b : (512:ℕ)*2^d ≤ 2*size d+1 := by
    unfold size
    rw [val]
    have p : (0:ℕ) < 2^(8+d+1) := by positivity
    omega
  have h : (512:ℝ)*2^d ≤ ((2*size d+1:ℕ):ℝ) := by exact_mod_cast b
  rw [ph,half,one_div_pow,div_div, mul_comm ((2:ℝ)^d)]
  exact one_div_le_one_div_of_le (by positivity) h

theorem half_le (d : ℕ) : half d ≤ rate d :=
  pow_le_pow_left₀ (by norm_num) (by norm_num) d

theorem rate_pos (d : ℕ) : 0 < rate d := by unfold rate; positivity
theorem half_pos (d : ℕ) : 0 < half d := by unfold half; positivity

theorem rate_step (d : ℕ) : rate (d+1) = rate d*(3/4) := by rw [rate,pow_succ,rate]
theorem half_step (d : ℕ) : half (d+1) = half d*(1/2) := by rw [half,pow_succ,half]

def unitSlope (f : Pay) (d : ℕ) := slope (total f d) 0

/-- An affine majorant for adjacent differences passes through the
    binomial average by replacing the argument by its mean. -/
theorem adjacent {a : ℕ → ℝ} {p q : ℝ}
    (h : ∀ i : ℕ, |a (i+1)-a i| ≤ p + q*i) (n i : ℕ) :
    |walk a n (i+1)-walk a n i| ≤ p + q*(i+n/2) := by
  induction n generalizing i with
  | zero => simpa [walk] using h i
  | succ n ih =>
    have b := abs_le.mp (ih i)
    have c := abs_le.mp (ih (i+1))
    rw [walk,walk,abs_le]
    push_cast at c ⊢
    constructor <;> linarith only [b.1,b.2,c.1,c.2]

/-- Adding a fair increment uses the adjacent difference half the time. -/
theorem fair {a : ℕ → ℝ} {p q : ℝ}
    (h : ∀ i : ℕ, |a (i+1)-a i| ≤ p + q*i) (t : ℕ) :
    |walk a (t+1+1) 0-walk a (t+1) 0| ≤ (p+q*((t+1)/2))/2 := by
  have b := abs_le.mp (adjacent h (t+1) 0)
  rw [walk,abs_le]
  push_cast at b
  constructor <;> linarith only [b.1,b.2]

/-- Carry the constant and linear coefficients separately. -/
def slopeBase (L : ℝ) (d : ℕ) := L*half d*(2+14*(d:ℝ)/256)
def slopeFactor (L : ℝ) (d : ℕ) := L*half d*8/256

theorem adjacent_slope {f : Pay} {L : ℝ} (h : Lipschitz f L) (d t : ℕ) :
    |slope (Terminal.total f d) (t+1) - slope (Terminal.total f d) t| ≤
      slopeBase L d + slopeFactor L d*t := by
  have p := (abs_nonneg _).trans (h [] false)
  induction d generalizing t with
  | zero =>
    have g := Terminal.total_bound h 0
    have u := abs_le.mp (slope_bound g t)
    have v := abs_le.mp (slope_bound g (t+1))
    norm_num [abs_le,slopeBase,slopeFactor,half]
    constructor <;> linarith only [u.1,u.2,v.1,v.2,mul_nonneg p (Nat.cast_nonneg (α:=ℝ) t)]
  | succ d ih =>
    have a := abs_le.mp (fair ih t)
    have u := abs_le.mp (grow_approx (Terminal.total_bound h d) (size d) t)
    have v := abs_le.mp (grow_approx (Terminal.total_bound h d) (size d) (t+1))
    have low := mul_le_mul_of_nonneg_left (size_high d) p
    have small := mul_le_mul_of_nonneg_right low (Nat.cast_nonneg (α:=ℝ) t)
    rw [total_step,abs_le]
    unfold slopeBase slopeFactor at a ⊢
    rw [half_step]
    push_cast at v ⊢
    constructor <;> linarith only [a.1,a.2,u.1,u.2,v.1,v.2,low,small]

theorem slope_step {f : Pay} {L : ℝ} (h : Lipschitz f L) (d : ℕ) :
    |unitSlope f (d+1)-unitSlope f d| ≤ L*half d*(1+(7*(d:ℝ)+2)/256) := by
  have p := (abs_nonneg _).trans (h [] false)
  have u := abs_le.mp (adjacent_slope h d 0)
  have v := abs_le.mp (grow_approx (Terminal.total_bound h d) (size d) 0)
  norm_num [walk,slopeBase,slopeFactor] at u v
  rw [unitSlope,unitSlope,total_step,abs_le]
  constructor <;> linarith only [u.1,u.2,v.1,v.2,mul_le_mul_of_nonneg_left (size_high d) p]

theorem scale_bound (d : ℕ) : (d+2:ℝ)*half d ≤ 2*rate d := by
  induction d with
  | zero => norm_num [rate,half]
  | succ d ih =>
    rw [half_step,rate_step,Nat.cast_succ]
    linarith only [ih,mul_nonneg (show (0:ℝ) ≤ d by positivity) (half_pos d).le]

theorem half_square (d : ℕ) : half d ≤ rate d*rate d := by
  rw [rate,←mul_pow,half]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) d

/-- Sum adjacent differences while t is small. When t is large,
    use the bound on a single increment twice. -/
theorem total_spread {f : Pay} {L : ℝ} (h : Lipschitz f L) (d : ℕ) :
    Spread (slope (total f d)) (2*L*rate d) := by
  have p := (abs_nonneg _).trans (h [] false)
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.cast_succ]
    by_cases big : 1 ≤ (t+1:ℝ)*rate d
    · have u := abs_le.mp (slope_bound (total_bound h d) (t+1))
      have v := abs_le.mp (slope_bound (total_bound h d) 0)
      rw [abs_le]
      constructor <;> linarith only [u.1,u.2,v.1,v.2,mul_le_mul_of_nonneg_left big p]
    · have small : (t+1:ℝ)*half d ≤ rate d := by
        apply (mul_le_mul_of_nonneg_left (half_square d) (by positivity : (0:ℝ) ≤ t+1)).trans
        rw [←mul_assoc]
        exact mul_le_of_le_one_left (rate_pos d).le (le_of_not_ge big)
      have cap : slopeBase L d + slopeFactor L d*t ≤ 2*L*rate d := by
        unfold slopeBase slopeFactor
        linarith only [mul_le_mul_of_nonneg_left (scale_bound d) p,
          mul_le_mul_of_nonneg_left small p,mul_le_mul_of_nonneg_left (half_le d) p]
      apply (abs_sub_le _ (slope (total f d) t) _).trans
      exact (add_le_add ((adjacent_slope h d t).trans cap) ih).trans_eq (by ring)

theorem unit_step {f : Pay} {L : ℝ} (h : Lipschitz f L) (d : ℕ) :
    |unitSlope f (d+1)-unitSlope f d| ≤ 2*L*rate d := by
  have p := (abs_nonneg _).trans (h [] false)
  apply (slope_step h d).trans
  linarith only [mul_le_mul_of_nonneg_left (scale_bound d) p,
    mul_le_mul_of_nonneg_left (half_le d) p,mul_nonneg p (rate_pos d).le]

/-! Two nested families of intervals select the affine coefficients. -/

/-- Two finite indices are enough for the incomplete tree. -/
theorem finite_drift (x r : ℕ → ℝ) (p : ∀ d, 0 ≤ r d)
    (h : ∀ d, |x (d+1)-x d| ≤ r d-r (d+1)) {d k : ℕ} (le : d ≤ k) :
    |x d-x k| ≤ r d := by
  have b : |x d-x k| ≤ r d-r k := by
    induction le with
    | refl => simp
    | @step j _ ih =>
      have a := abs_le.mp (h j)
      have c := abs_le.mp ih
      rw [abs_le]
      constructor <;> linarith only [a.1,a.2,c.1,c.2]
  exact b.trans (sub_le_self _ (p _))

theorem nested (x r : ℕ → ℝ) (p : ∀ d, 0 ≤ r d)
    (h : ∀ d, |x (d+1)-x d| ≤ r d-r (d+1)) :
    ∃ a, ∀ d, |x d-a| ≤ r d := by
  let lo := fun d => x d - r d
  let hi := fun d => x d + r d
  have up : Monotone lo := monotone_nat_of_le_succ fun d => by
    unfold lo
    linarith only [(abs_le.mp (h d)).1]
  have down : Antitone hi := antitone_nat_of_succ_le fun d => by
    unfold hi
    linarith only [(abs_le.mp (h d)).2]
  have ord (n : ℕ) : lo n ≤ hi n := by unfold lo hi; linarith only [p n]
  have both (i j : ℕ) : lo i ≤ hi j := by
    rcases le_total i j with u|u
    · exact (up u).trans (ord j)
    · exact (ord i).trans (down u)
  have bdd : BddAbove (Set.range lo) :=
    ⟨hi 0,by rintro _ ⟨i,rfl⟩; exact both i 0⟩
  refine ⟨sSup (Set.range lo),?_⟩
  intro d
  have a : lo d ≤ sSup (Set.range lo) := le_csSup bdd (Set.mem_range_self d)
  have b : sSup (Set.range lo) ≤ hi d := csSup_le (Set.range_nonempty lo)
    (by rintro _ ⟨i,rfl⟩; exact both i d)
  unfold lo at a b
  unfold hi at b
  exact abs_le.mpr ⟨by linarith only [b],by linarith only [a]⟩

theorem slope_limit {f : Pay} {L : ℝ} (h : Lipschitz f L) :
    ∃ a, |a| ≤ L ∧ ∀ d, |unitSlope f d-a| ≤ 8*L*rate d := by
  have p := (abs_nonneg _).trans (h [] false)
  have k := nested (unitSlope f) (fun d => 8*L*rate d)
    (fun d => mul_nonneg (by positivity) (rate_pos d).le)
    (fun d => by rw [rate_step]; linarith only [unit_step h d])
  obtain ⟨a,ha⟩ := k
  by_cases low : a < -L
  · refine ⟨-L,by rw [abs_neg,abs_of_nonneg p],?_⟩
    intro d
    have g : |unitSlope f d| ≤ L := slope_bound (total_bound h d) 0
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp g).1,low,(abs_le.mp (ha d)).2],
      by linarith only [low,(abs_le.mp (ha d)).2]⟩
  by_cases high : L < a
  · refine ⟨L,by rw [abs_of_nonneg p],?_⟩
    intro d
    have g : |unitSlope f d| ≤ L := slope_bound (total_bound h d) 0
    exact abs_le.mpr ⟨by linarith only [high,(abs_le.mp (ha d)).1],
      by linarith only [high,(abs_le.mp g).2,(abs_le.mp (ha d)).1]⟩
  exact ⟨a,abs_le.mpr ⟨le_of_not_gt low,le_of_not_gt high⟩,ha⟩

/-- Normalizing by 2^d after one low centers the constant term. -/
def centered (f : Pay) (d : ℕ) := (total f d [] + unitSlope f d)/2^d

theorem center_step {f : Pay} {L : ℝ} (h : Lipschitz f L) (d : ℕ) :
    |centered f (d+1)-centered f d| ≤ 3*L*rate d/2^(d+1) := by
  have p := (abs_nonneg _).trans (h [] false)
  have r := gain_initial (total_bound h d) (size d) 0
  change |gain (total f d) (size d) 0 []-unitSlope f d| ≤ _ at r
  have u := mul_le_mul_of_nonneg_left (size_high d) p
  have v := mul_le_mul_of_nonneg_left (half_le d) p
  have w := mul_nonneg p (rate_pos d).le
  have step := abs_le.mp (unit_step h d)
  rw [centered,centered,total_step,grow_nil,abs_le]
  constructor
  · rw [pow_succ]
    field_simp
    linarith only [step.1,(abs_le.mp r).1,u,v,w]
  · rw [pow_succ]
    field_simp
    linarith only [step.2,(abs_le.mp r).2,u,v,w]

theorem center_limit {f : Pay} {L : ℝ} (h : Lipschitz f L) :
    ∃ c, ∀ d, |total f d [] + unitSlope f d - 2^d*c| ≤ 3*L*rate d := by
  have p := (abs_nonneg _).trans (h [] false)
  have k := nested (centered f) (fun d => 3*L*rate d/2^d)
    (fun d => by have := rate_pos d; positivity)
    (fun d => by
      apply (center_step h d).trans
      rw [pow_succ,rate_step]
      field_simp
      linarith only [mul_nonneg p (rate_pos d).le])
  obtain ⟨c,hc⟩ := k
  refine ⟨c,fun d => ?_⟩
  have a := hc d
  rw [centered,div_sub' (by positivity : (2:ℝ)^d ≠ 0),abs_div,
    abs_of_pos (by positivity : (0:ℝ) < 2^d)] at a
  exact (div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < 2^d)).mp a

private theorem low_error {f : Pay} {L a : ℝ} (h : Lipschitz f L)
    (d t : ℕ) (ha : |unitSlope f d-a| ≤ 8*L*rate d) :
    |total f d (low t)-total f d []-a*t| ≤ (8*t+2*(t:ℝ)^2)*(L*rate d) := by
  have p : 0 ≤ L := (abs_nonneg _).trans (h [] false)
  induction t with
  | zero => simp [low]
  | succ t ih =>
    have h₁ := abs_le.mp (total_spread h d t)
    change -(2*L*rate d*t) ≤ total f d (low (t+1))-total f d (low t)-unitSlope f d ∧
      total f d (low (t+1))-total f d (low t)-unitSlope f d ≤ 2*L*rate d*t at h₁
    have h₂ := abs_le.mp ha
    have h₃ := abs_le.mp ih
    have q := rate_pos d
    have r := half_pos d
    have u : 0 ≤ L*half d*t := by positivity
    have v : 0 ≤ L*rate d*t := by positivity
    have w : 0 ≤ L*rate d := by positivity
    rw [Nat.cast_succ,abs_le]
    constructor <;> linarith only [u,v,w,h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]

private theorem distance {f : Pay} {L : ℝ} (h : Lipschitz f L) (w : Word) :
    |f w-f []| ≤ L*w.length := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
    rw [List.length_append, List.length_singleton,Nat.cast_add,Nat.cast_one,abs_le]
    have a := abs_le.mp (h w b)
    have c := abs_le.mp ih
    constructor <;> linarith only [a.1,a.2,c.1,c.2]

private theorem without_high {w : Word} (h : true ∉ w) : w = low w.length := by
  induction w with
  | nil => rfl
  | cons b u ih =>
    cases b with
    | true => simp at h
    | false =>
      rw [List.length_cons,low_cons]
      exact congrArg (List.cons false) (ih (by simpa using h))

def high (w : Word) : ℝ := if true ∈ w then 1 else 0
def len (w : Word) : ℝ := w.length

/-- The same estimate works at a finite reference height or in the limit. -/
def FitsPrice (f : Pay) (L a c : ℝ) (d : ℕ) : Prop :=
  |a| ≤ L ∧ |unitSlope f d-a| ≤ 8*L*rate d ∧
  |total f d [] + unitSlope f d - 2^d*c| ≤ 3*L*rate d

theorem fits_finite {f : Pay} {L : ℝ} (h : Lipschitz f L) {d k : ℕ} (le : d ≤ k) :
    FitsPrice f L (unitSlope f k) (centered f k) d := by
  have p := (abs_nonneg _).trans (h [] false)
  refine ⟨slope_bound (total_bound h k) 0,?_,?_⟩
  · exact finite_drift (unitSlope f) (fun j => 8*L*rate j)
      (fun j => mul_nonneg (by positivity) (rate_pos j).le)
      (fun j => by rw [rate_step]; linarith only [unit_step h j]) le
  · have r := finite_drift (centered f) (fun j => 3*L*rate j/2^j)
      (fun j => by have := rate_pos j; positivity)
      (fun j => by
        apply (center_step h j).trans
        rw [pow_succ,rate_step]
        field_simp
        linarith only [mul_nonneg p (rate_pos j).le]) le
    rw [centered,div_sub' (by positivity : (2:ℝ)^d ≠ 0),abs_div,
      abs_of_pos (by positivity : (0:ℝ)<2^d)] at r
    exact (div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < 2^d)).mp r

theorem pointwise_at {f : Pay} {L a c : ℝ} (h : Lipschitz f L) {d : ℕ}
    (fit : FitsPrice f L a c d) (w : Word) :
    |total f d w-2^d*c-a*(len w-1)| ≤
      (15+6*(len w)^2)*(L*rate d) + 2*L*len w*high w := by
  have p : 0 ≤ L := (abs_nonneg _).trans (h [] false)
  obtain ⟨pa,ha,hc⟩ := fit
  have u := abs_le.mp ha
  have v := abs_le.mp hc
  have q := rate_pos d
  have z : 0 ≤ L*rate d := by positivity
  unfold len high
  rw [abs_le]
  by_cases b : true ∈ w
  · rw [ite_eq_left b]
    have d₁ := abs_le.mp (distance (total_bound h d) w)
    have d₂ : |a*w.length| ≤ L*w.length := by
      rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ w.length by positivity)]
      exact mul_le_mul_of_nonneg_right pa (by positivity)
    have z₂ : 0 ≤ (w.length:ℝ)^2*(L*rate d) := by positivity
    constructor <;> linarith only [z,z₂,d₁.1,d₁.2,(abs_le.mp d₂).1,(abs_le.mp d₂).2,
      u.1,u.2,v.1,v.2]
  · rw [ite_eq_right b]
    have s := abs_le.mp (low_error h d w.length ha)
    rw [← without_high b] at s
    have pen := mul_nonneg (sq_nonneg ((w.length:ℝ)-1)) z
    constructor <;> linarith only [pen,s.1,s.2,u.1,u.2,v.1,v.2]

/-- Simultaneously for every height. -/
theorem pointwise {f : Pay} {L : ℝ} (h : Lipschitz f L) :
    ∃ a c : ℝ, |a| ≤ L ∧ ∀ d w,
      |total f d w-2^d*c-a*(len w-1)| ≤
        (15+6*(len w)^2)*(L*rate d) + 2*L*len w*high w := by
  obtain ⟨a,pa,ha⟩ := slope_limit h
  obtain ⟨c,hc⟩ := center_limit h
  exact ⟨a,c,pa,fun d => pointwise_at h ⟨pa,ha d,hc d⟩⟩

/-- A finite word distribution. Its support need not be minimal. -/
structure Distribution where
  words : Finset Word
  p : Pay
  nonneg : ∀ w ∈ words, 0 ≤ p w
  mass : ∑ w ∈ words, p w = 1

namespace Distribution

def E (μ : Distribution) (f : Pay) := ∑ w ∈ μ.words, μ.p w * f w

theorem const (μ : Distribution) (b : ℝ) : μ.E (fun _ => b) = b := by
  rw [E, ← Finset.sum_mul,μ.mass,one_mul]

theorem add (μ : Distribution) (f g : Pay) :
    μ.E (fun w => f w+g w) = μ.E f + μ.E g := by
  simp only [E,mul_add,Finset.sum_add_distrib]

theorem sub (μ : Distribution) (f g : Pay) :
    μ.E (fun w => f w-g w) = μ.E f - μ.E g := by
  simp only [E,mul_sub,Finset.sum_sub_distrib]

theorem scale (μ : Distribution) (b : ℝ) (f : Pay) :
    μ.E (fun w => b*f w) = b*μ.E f := by
  simp only [E,mul_left_comm (μ.p _) b,Finset.mul_sum]

theorem bound (μ : Distribution) {f g : Pay} (h : ∀ w, |f w| ≤ g w) :
    |μ.E f| ≤ μ.E g := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro w hw
  have p := μ.nonneg w hw
  rw [abs_mul, abs_of_nonneg p]
  exact mul_le_mul_of_nonneg_left (h w) p

end Distribution

theorem exceptional {L : ℝ} (p : 0 ≤ L) (d : ℕ) (w : Word) :
    2*L*len w*high w ≤ L*rate d*(len w)^2 + (L/rate d)*high w := by
  have q := rate_pos d
  unfold high
  split
  · field_simp
    linarith only [mul_nonneg p (sq_nonneg (rate d * len w - 1))]
  · simp
    positivity

theorem affine_at {f : Pay} {L a c : ℝ} (h : Lipschitz f L) {d : ℕ}
    (fit : FitsPrice f L a c d) (μ : Distribution) (C : ℝ) (hc : 0 ≤ C)
    (h2 : μ.E (fun w => (len w)^2) ≤ 21) (hH : μ.E high ≤ C/2^d) :
    |μ.E (total f d) - 2^d*c - a*(μ.E len-1)| ≤ (162+C)*L*(3/4)^d := by
  have p : 0 ≤ L := (abs_nonneg _).trans fit.1
  have q := rate_pos d
  have base : |μ.E (total f d) - 2^d*c - a*(μ.E len-1)| ≤
      15*L*rate d + (7*L*rate d)*μ.E (fun w => (len w)^2) + (L/rate d)*μ.E high := by
    have aux : ∀ w, |total f d w-2^d*c-a*(len w-1)| ≤
        15*L*rate d + (7*L*rate d)*(len w)^2 + (L/rate d)*high w := by
      intro w
      linarith only [pointwise_at h fit w,exceptional p d w]
    have r := μ.bound aux
    rw [μ.sub,μ.sub,μ.const,μ.scale,μ.sub,μ.const,μ.add,μ.add,μ.const,μ.scale,μ.scale] at r
    exact r
  have rare : (L/rate d)*μ.E high ≤ C*L*rate d := by
    have hq := half_square d
    have s : μ.E high ≤ C*(rate d*rate d) := by
      apply hH.trans
      rw [div_eq_mul_one_div, ← one_div_pow]
      exact mul_le_mul_of_nonneg_left hq hc
    rw [div_mul_eq_mul_div,div_le_iff₀ q]
    linarith only [mul_le_mul_of_nonneg_left s p]
  change _ ≤ (162+C)*L*rate d
  linarith only [base,rare,mul_le_mul_of_nonneg_left h2 (show 0 ≤ 7*L*rate d by positivity)]

/-- Finite coefficients. Only this version is used for arbitrary sizes. -/
theorem affine_finite {f : Pay} {L : ℝ} (h : Lipschitz f L) {d k : ℕ} (le : d ≤ k)
    (μ : Distribution) (C : ℝ) (hc : 0 ≤ C) (h2 : μ.E (fun w => (len w)^2) ≤ 21)
    (hH : μ.E high ≤ C/2^d) :
    |μ.E (total f d) - 2^d*centered f k - unitSlope f k*(μ.E len-1)| ≤
      (162+C)*L*(3/4)^d :=
  affine_at h (fits_finite h le) μ C hc h2 hH

/-- One choice of coefficients for all heights. -/
theorem affine {f : Pay} {L : ℝ} (h : Lipschitz f L) :
    ∃ a c : ℝ, |a| ≤ L ∧
    ∀ (d : ℕ) (μ : Distribution) (C : ℝ), 0 ≤ C →
      μ.E (fun w => (len w)^2) ≤ 21 → μ.E high ≤ C/2^d →
      |μ.E (total f d) - 2^d*c - a*(μ.E len-1)| ≤ (162+C)*L*(3/4)^d := by
  obtain ⟨a,pa,ha⟩ := slope_limit h
  obtain ⟨c,hc⟩ := center_limit h
  exact ⟨a,c,pa,fun d => affine_at h ⟨pa,ha d,hc d⟩⟩

#print axioms finite_drift
#print axioms fits_finite
#print axioms affine_finite
#print axioms adjacent_slope
#print axioms grow_approx
#print axioms slope_step
#print axioms total_spread
#print axioms slope_limit
#print axioms center_limit
#print axioms pointwise
#print axioms affine

end
end HeapBounds.Terminal
