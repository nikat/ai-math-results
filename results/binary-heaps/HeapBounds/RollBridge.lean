import HeapBounds.RollProfile

/-! Reuse the same direct table for ordinary visits, adaptive visits and
the formation of a 31-key state. -/
namespace HeapBounds.Truncation.Concrete.Count.Roll
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option Elab.async false


theorem law15 : Erase.Law fifteen :=
  Erase.liftLaw (Erase.liftLaw Erase.base (by decide)) (by decide)

theorem sealed (x : S31) (f : S31 → ℝ) :
    (Serial.P x).eval f = (move thirtyOne true x).eval f := by
  change (thirtyOne.low true x).out.eval (fun z => (thirtyOne.resolve z).out.eval f) =
    (thirtyOne.low true x).out.eval (fun z => (settle thirtyOne true z).eval f)
  apply congrArg (thirtyOne.low true x).out.eval
  funext z
  cases z <;> rfl

def direct31 := direct (a := fifteen) (by decide)
def gate31 := gate (a := fifteen) (by decide)

theorem advance_eq (f : S31 → ℝ) (m : ℕ) :
    Serial.advance f m = sweep (a := fifteen) (by decide) f m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext x
    change (Serial.P x).eval (Serial.advance f m) = _
    exact (sealed x _).trans (congrArg (move thirtyOne true x).eval ih)

theorem advance_fill (f : S31 → ℝ) (m : ℕ) (t : K31) :
    (fill31 t).eval (Serial.advance f m) = Serial.advance f (m+1) (.inl t) := rfl

theorem advance_d (f : S31 → ℝ) (m : ℕ) (x y : X) :
    Serial.advance f (m+1) (d x y) = direct31 f m x y := by
  rw [advance_eq]
  rfl

theorem advance_e (f : S31 → ℝ) (m : ℕ) (b : Bool) (x : fifteen.Known) (y : X) :
    Serial.advance f (m+1) (.inl (.e b x y)) = gate31 f m b x y := by
  rw [advance_eq]
  rfl

def panels (f : S31 → ℝ) (a b : Dist X) := table (low fifteen) a b (direct31 f 0)

def project (f : S31 → ℝ) (a b : Dist X) (m : ℕ) :=
  (iter (Prob.reciprocal 31) (panels f a b) m).1 0 0

theorem projected (f : S31 → ℝ) {a b : Dist X} (ha : Exact a) (hb : Exact b)
    (m : ℕ) : pairs a b (direct31 f m) = project f a b m :=
  congrArg (fun g : Board => g.1 0 0)
    (transfer (a := fifteen) (by decide) f law15 level15 ha hb m)

theorem direct_point (f : S31 → ℝ) (x y : X) (m : ℕ) :
    direct31 f m x y = project f (Dist.point x) (Dist.point y) m :=
  projected f (Exact.point x) (Exact.point y) m

def oriented (f : S31 → ℝ) (b : Bool) (x : fifteen.Known) (y : X) (m : ℕ) :=
  let r := release fifteen b x
  if b then project f (Dist.point y) r m else project f r (Dist.point y) m

theorem oriented_eq (f : S31 → ℝ) (b : Bool) (x : fifteen.Known) (y : X) (m : ℕ) :
    (release fifteen b x).eval (fun z => orient b (direct31 f m) z y) =
      oriented f b x y m := by
  cases b
  · exact projected f (release_exact level15 false x) (Exact.point y) m
  · exact projected f (Exact.point y) (release_exact level15 true x) m

def guarded (f : S31 → ℝ) (b : Bool) (x : fifteen.Known) (y : X) : ℕ → ℝ
  | 0 => (fill31 (.e b x y)).eval f
  | m+1 => stay 15 (guarded f b x y m) (oriented f b x y m)

theorem guarded_eq (f : S31 → ℝ) (b : Bool) (x : fifteen.Known) (y : X) (m : ℕ) :
    gate31 f m b x y = guarded f b x y m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [guarded,← ih,← oriented_eq]
    exact gate_step (a := fifteen) (by decide) f law15 m b x y

def quote (f : S31 → ℝ) (m : ℕ) : K31 → ℝ
  | .d x y => project f (Dist.point x) (Dist.point y) m
  | .e b x y => guarded f b x y m

theorem quote_eq (f : S31 → ℝ) (m : ℕ) (t : K31) :
    (fill31 t).eval (Serial.advance f m) = quote f m t := by
  rw [advance_fill]
  cases t with
  | d x y => exact (advance_d f m x y).trans (direct_point f x y m)
  | e b x y => exact (advance_e f m b x y).trans (guarded_eq f b x y m)

theorem factor_eq (z : Serial.Tag) (m : ℕ) (t : K31) :
    Serial.factor (m+1) z t = quote (Serial.value z) m t :=
  (advance_fill _ _ _).symm.trans (quote_eq _ _ _)

end
end HeapBounds.Truncation.Concrete.Count.Roll

