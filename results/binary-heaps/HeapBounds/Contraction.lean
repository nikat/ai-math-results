import HeapBounds.Raw

/-!
# A one-letter contraction for ordinary routing

The two directions must be paired even when they have emitted different
prefixes. A successful high comparison keeps both directions, while a
low comparison redraws them fairly. This proves the drift bound without
any independence hypothesis on successive visits to the selected block.
-/

namespace HeapBounds.Truncation.Routing
noncomputable section

abbrev Pay := Word → ℝ
abbrev Law := State → ℝ

def ph (m : ℕ) : ℝ := 1 / ((2*m+1 : ℕ) : ℝ)
def pl (m : ℕ) : ℝ := (m:ℝ) / ((2*m+1 : ℕ) : ℝ)

def next (m : ℕ) (a : Bool) (f : Law) (z : State) : ℝ :=
  if a then f (z.1, emit z true)
  else ph m * f (z.1, emit z true) +
    pl m * (f (false, emit z false) + f (true, emit z false))

def scan (m : ℕ) : Word → Law → Law
  | [], f => f
  | a :: w, f => next m a (scan m w f)

def route (m : ℕ) (p : Pay) (w : Word) : ℝ :=
  let f := scan m (false :: w) (fun z => p z.2)
  (f (false,[]) + f (true,[])) / 2

def Lipschitz (p : Pay) (B : ℝ) : Prop :=
  ∀ w a, |p (w ++ [a]) - p w| ≤ B

def iter (k : ℕ) (p : Pay) : ℕ → Pay
  | 0 => p
  | d+1 => route (2^(k+d+1)-1) (iter k p d)

def Paired (f g : Law) (B : ℝ) : Prop :=
  ∀ u v, |f (false,u) - g (false,u)| + |f (true,v) - g (true,v)| ≤ B

theorem ph_nonneg (m : ℕ) : 0 ≤ ph m := by
  unfold ph
  positivity

theorem pl_nonneg (m : ℕ) : 0 ≤ pl m := by
  unfold pl
  positivity

theorem ph_pl (m : ℕ) : ph m + 2 * pl m = 1 := by
  unfold ph pl
  push_cast
  field_simp
  ring

private theorem low_bound (m : ℕ) (x y z u v w : ℝ) :
    |ph m * x + pl m * (y + z) - (ph m * u + pl m * (v + w))| ≤
      ph m * |x-u| + pl m * (|y-v| + |z-w|) := by
  rw [show ph m * x + pl m * (y + z) - (ph m * u + pl m * (v + w)) =
      ph m * (x-u) + pl m * ((y-v)+(z-w)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (ph_nonneg m), abs_of_nonneg (pl_nonneg m)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (abs_add_le _ _) (pl_nonneg m))

theorem Paired.low {f g : Law} {B : ℝ} (h : Paired f g B) (m : ℕ) (z : State) :
    |next m false f z - next m false g z| ≤
      ph m * |f (z.1,emit z true) - g (z.1,emit z true)| + pl m * B := by
  simp only [next, Bool.false_eq_true, ite_false]
  exact (low_bound m _ _ _ _ _ _).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (h _ _) (pl_nonneg m)))

theorem Paired.step {f g : Law} {B : ℝ} (h : Paired f g B) (m : ℕ) (a : Bool) :
    Paired (next m a f) (next m a g) B := by
  intro u v
  cases a with
  | true => exact h (emit (false,u) true) (emit (true,v) true)
  | false =>
    refine (add_le_add (h.low m (false,u)) (h.low m (true,v))).trans ?_
    have b := mul_le_mul_of_nonneg_left
      (h (emit (false,u) true) (emit (true,v) true)) (ph_nonneg m)
    have t := congrArg (fun x : ℝ => x * B) (ph_pl m)
    simp only
    linarith only [b,t]

theorem Paired.scan {f g : Law} {B : ℝ} (h : Paired f g B) (m : ℕ) (w : Word) :
    Paired (scan m w f) (scan m w g) B := by
  induction w with
  | nil => exact h
  | cons a w ih => exact ih.step m a

theorem scan_append (m : ℕ) (w v : Word) (f : Law) :
    scan m (w ++ v) f = scan m w (scan m v f) := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [List.cons_append, scan, scan, ih]

/-- For a single extra letter the unselected direction emits nothing,
and only the selected direction can change the payoff. -/
theorem Lipschitz.single {p : Pay} {B : ℝ} (h : Lipschitz p B) (m : ℕ) (a : Bool) :
    Paired (scan m [a] (fun z => p z.2)) (fun z => p z.2) B := by
  intro u v
  cases a with
  | true =>
    simpa only [scan,next,emit,ite_true,Bool.false_eq_true,ite_false,sub_self,abs_zero,
      zero_add] using h v true
  | false =>
    have fixed (w : Word) : ph m * p w + pl m * (p w + p w) = p w := by
      have b := congrArg (fun x : ℝ => x * p w) (ph_pl m)
      linarith only [b]
    simp only [scan,next,emit,ite_true,Bool.false_eq_true,ite_false, fixed,
      sub_self,abs_zero,zero_add]
    calc
      _ = |ph m * p (v ++ [true]) + pl m * (p (v ++ [false]) + p (v ++ [false])) -
          (ph m * p v + pl m * (p v + p v))| := by rw [fixed]
      _ ≤ _ := (low_bound m _ _ _ _ _ _).trans (by
        have p₁ := mul_le_mul_of_nonneg_left (h v true) (ph_nonneg m)
        have p₂ := mul_le_mul_of_nonneg_left (h v false) (pl_nonneg m)
        have t := congrArg (fun x : ℝ => x * B) (ph_pl m)
        linarith only [p₁,p₂,t])

theorem Paired.average {f g : Law} {B : ℝ} (h : Paired f g B) :
    |(f (false,[]) + f (true,[])) / 2 - (g (false,[]) + g (true,[])) / 2| ≤ B / 2 := by
  rw [show (f (false,[]) + f (true,[])) / 2 - (g (false,[]) + g (true,[])) / 2 =
      ((f (false,[]) - g (false,[])) + (f (true,[]) - g (true,[]))) / 2 by ring,
    abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (h [] [])) (by norm_num)

/-- Routing an arbitrary prefix halves the one-letter bound. -/
theorem Lipschitz.route_half {p : Pay} {B : ℝ} (h : Lipschitz p B) (m : ℕ) :
    Lipschitz (route m p) (B/2) := by
  intro w a
  have z := ((h.single m a).scan m (false::w)).average
  rw [← scan_append, List.cons_append] at z
  exact z

theorem Lipschitz.empty {p : Pay} {B : ℝ} (h : Lipschitz p B) (m : ℕ) :
    |route m p [] - p []| ≤ B/2 := by
  have z := (h.single m false).average
  change |route m p [] - (p [] + p []) / 2| ≤ _ at z
  rwa [show (p [] + p []) / 2 = p [] by ring] at z

theorem Lipschitz.iter_bound {p : Pay} {B : ℝ} (h : Lipschitz p B) (k d : ℕ) :
    Lipschitz (iter k p d) (B / 2^d) := by
  induction d with
  | zero => simpa [iter] using h
  | succ d ih =>
    rw [pow_succ, ← div_div, iter]
    exact ih.route_half _

/-- Contribution of one additional ordinary ancestor. -/
theorem drift {p : Pay} {B : ℝ} (h : Lipschitz p B) (k d : ℕ) :
    |iter k p (d+1) [] - iter k p d []| ≤ B / 2^(d+1) := by
  rw [pow_succ, ← div_div, iter]
  exact (h.iter_bound k d).empty _

end
end HeapBounds.Truncation.Routing

