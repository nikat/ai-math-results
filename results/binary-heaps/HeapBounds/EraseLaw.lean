import HeapBounds.HighSteady

/-! A high call immediately before a low call can be removed.
Its cost increment is the expected fee of a repeated high call,
independently of the continuation after the low call. -/
namespace HeapBounds.Truncation.Concrete.Count.Erase
open High High.Steady
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000
set_option Elab.async false

def FixedMean {S : Type} (d : S → Dist S) (f : S → ℝ) := ∀ x, (d x).eval f = f x

namespace FixedMean
variable {S : Type} {d : S → Dist S} {f g : S → ℝ}
theorem sub (a : FixedMean d f) (b : FixedMean d g) :
    FixedMean d (fun x => f x-g x) := by
  intro x
  rw [Dist.sub,a x,b x]

theorem add (a : FixedMean d f) (b : FixedMean d g) :
    FixedMean d (fun x => f x+g x) := by
  intro x
  rw [Dist.add,a x,b x]

theorem const (c : ℝ) : FixedMean d (fun _ => c) := fun x => (d x).const c

theorem mix (p : Prob) (a : FixedMean d f) (b : FixedMean d g) :
    FixedMean d (fun x => p.combine (f x) (g x)) := by
  intro x
  simp only [Prob.combine,Dist.add,Dist.mul,a x,b x]

theorem blend (p : Prob) {v : S → ℝ}
    (a : FixedMean d f) (b : FixedMean d (fun x => g x-v x)) :
    FixedMean d (fun x => p.combine (v x+f x) (g x)-v x) := by
  have e (x : S) : p.combine (v x+f x) (g x)-v x =
      p.combine (f x) (g x-v x) := by unfold Prob.combine; ring
  rw [funext e]
  exact mix p a b

theorem twice (a : Settles d) (f : S → ℝ) :
    FixedMean d (fun x => (d x).eval f) := fun x =>
  a x _ _ fun _ hy => hy f

end FixedMean

structure Law {n v c p : ℕ} (a : Level n v c p) : Prop extends Stable a where
  openFee : ∀ b f, FixedMean (fun x => (a.J b x).out)
    (fun x => (a.K b x).price f - (a.J b x).fee)
  fullFee : ∀ b f, FixedMean (fun x => (a.high b x).out)
    (fun x => (a.low b x).price f - (a.high b x).fee)
  dueFee : ∀ b f, FixedMean (fun x => (a.pendingH b x).out)
    (fun x => (a.clear b x).price f - (a.pendingH b x).fee)

theorem base : Law triple where
  toStable := start
  openFee _ _ _ := rfl
  dueFee _ _ _ := rfl
  fullFee b f := by
    intro x
    rcases x with x|x
    · rfl
    · cases b
      · change (Prob.reciprocal 3).combine (0+(1:ℕ)+(1:ℕ)) (0+(1:ℕ)) +
          (Prob.reciprocal 3).combine (f (.inl (.inl ()))) (f (.inl (.inr ()))) -
          (0+(1:ℕ)+(1:ℕ)) =
          (Prob.reciprocal 3).combine (0+(3:ℕ)) (0+(2:ℕ)) +
          (Prob.reciprocal 3).combine (f (.inl (.inl ()))) (f (.inl (.inr ()))) - (0+(3:ℕ))
        norm_num [Prob.reciprocal,Prob.combine]
        ring
      · rfl

namespace FixedMean
variable {S : Type} {d : S → Dist S} {v l r a b : S → ℝ}

theorem combine (p : Prob)
    (x : FixedMean d (fun t => l t + a t - v t))
    (y : FixedMean d (fun t => r t + b t - v t)) (c : ℝ) :
    FixedMean d (fun t => p.combine (l t) (r t)+p.combine (a t) (b t)-(v t+c)) := by
  have e (t : S) : p.combine (l t) (r t)+p.combine (a t) (b t)-(v t+c) =
      p.combine (l t+a t-v t) (r t+b t-v t)-c := by unfold Prob.combine; ring
  rw [funext e]
  exact (mix p x y).sub (const _)

theorem repeat_fee (h : Settles d) (v : S → ℝ) (c : ℝ) (f : S → ℝ) :
    FixedMean d (fun t => v t + c + (d t).eval f - v t) := by
  have e (t : S) : v t + c + (d t).eval f - v t = c + (d t).eval f := by ring
  rw [funext e]
  exact (const _).add (twice h f)

theorem twice_fee (h : Settles d) (v : S → ℝ) (f : S → ℝ) :
    FixedMean d (fun t => v t + (d t).eval f - v t) := by
  simpa using repeat_fee h v 0 f

theorem no_extra (p : Prob)
    (x : FixedMean d (fun t => l t + a t - v t))
    (y : FixedMean d (fun t => r t + b t - v t)) :
    FixedMean d (fun t => p.combine (l t) (r t)+p.combine (a t) (b t)-v t) := by
  simpa using combine p x y 0
end FixedMean

variable {n v c p : ℕ} {a : Level n v c p}

theorem openNext (h : Law a) (b : Bool) (f : a.Next → ℝ) :
    FixedMean (fun x => (a.j b x).out)
      (fun x => (a.k b x).price f - (a.j b x).fee) := by
  intro t
  cases t with
  | d x y => exact h.fullFee b (fun z => f (a.returned y z)) x
  | e i x y =>
    let v' := fun r => (a.J b r).fee
    have up := FixedMean.repeat_fee (h.known b) v' (↑(Level.bit i+1) : ℝ)
      (fun z => f (.inl (.e i z y)))
    have lo := h.openFee b (fun z => f (a.guardOut i y z))
    have mid := FixedMean.repeat_fee (h.known b) v' (↑(1:ℕ) : ℝ)
      (fun z => f (a.dir y (.inl z)))
    unfold Step.price at lo
    cases i
    · exact FixedMean.combine (Prob.reciprocal (2*n)) up lo
        (↑(Level.bit false+1) : ℝ) x
    · exact FixedMean.combine (Prob.reciprocal (2*n)) up
        (FixedMean.no_extra (Prob.reciprocal n) mid lo)
        (↑(Level.bit true+1) : ℝ) x

theorem dueNext (h : Law a) (b : Bool) (f : a.Next → ℝ) :
    FixedMean (fun x => (a.pendingHigh b x).out)
      (fun x => (a.refill b x).price f - (a.pendingHigh b x).fee) := by
  rintro ⟨x,y⟩
  have u := FixedMean.twice_fee (h.whole b) (fun r => (a.high b r).fee)
    (fun z => f (a.dir z y))
  have w := h.fullFee b (fun z => f (a.returned y z))
  unfold Step.price at w
  exact FixedMean.combine (Prob.reciprocal (2*n+1)) u w (↑(1:ℕ) : ℝ) x

theorem known (b : Bool) (h : Settles (fun x => (a.J b x).out))
    (e : ∀ f, FixedMean (fun x => (a.J b x).out)
        (fun x => (a.K b x).price f - (a.J b x).fee)) (f : a.S → ℝ) :
    FixedMean (fun x => (a.J b x).out)
       (fun x => (a.knownL b x).price f - (a.knownH b x).fee) := by
  have u := FixedMean.repeat_fee h (fun r => (a.J b r).fee)
    (↑(1:ℕ) : ℝ) (fun z => f (.inl z))
  have w := e f
  unfold Step.price at w
  exact FixedMean.combine (Prob.reciprocal n) u w (↑(1:ℕ) : ℝ)

theorem fullNext (h : Law a) (hp : p ≤ v+1) (b : Bool)
    (f : (a.Next ⊕ (a.S × a.S)) → ℝ) :
    FixedMean (fun x => ((a.next hp).high b x).out)
      (fun x => ((a.next hp).low b x).price f - ((a.next hp).high b x).fee) := by
  have known' := known (a := a.next hp) b (liftKnown h.toStable b)
    (openNext h b) (fun z => f (.inl z))
  intro t
  rcases t with x|(⟨x,y⟩|⟨x,y⟩)
  · exact known' x
  · let g := fun z => f (.inl z)
    let term := fun z => ((a.next hp).knownL b z).price g - ((a.next hp).knownH b z).fee
    change Prob.half.combine ((a.j b (.d x y)).out.eval term)
      ((a.j b (.d y x)).out.eval term) =
      (Prob.half.combine (a.orderedL b x y).fee (a.orderedL b y x).fee + (↑(1:ℕ) : ℝ)) +
      Prob.half.combine ((a.orderedL b x y).out.eval g) ((a.orderedL b y x).out.eval g) -
      Prob.half.combine ((a.high b x).fee + (↑(2:ℕ) : ℝ)) ((a.high b y).fee + ↑(2:ℕ))
    refine (congrArg₂ Prob.half.combine (known' (.d x y)) (known' (.d y x))).trans ?_
    change Prob.half.combine
      ((a.orderedL b x y).price g - ((a.high b x).fee + (↑(1:ℕ) : ℝ)))
      ((a.orderedL b y x).price g - ((a.high b y).fee + ↑(1:ℕ))) = _
    simp only [Step.price,Prob.combine,Nat.cast_one,Nat.cast_ofNat]
    ring
  · let d := Level.delayAtQ n
    let g := fun z : a.S => f (.inr (z,y))
    let k := fun z : a.S => f (.inr (y,z))
    have w := h.dueFee d g
    have z := h.dueFee d k
    unfold Step.price at w z
    let m := fun r => (a.clear d r).fee
    let P := fun r => (a.pendingH d r).fee
    let A := fun r => (a.clear d r).out.eval g
    let B := fun r => (a.clear d r).out.eval k
    have t := FixedMean.no_extra Prob.half w z
    have t' := (t.add (FixedMean.const (1 + (Prob.reciprocal (2*n)).val - (↑(1:ℕ) : ℝ))))
    have ee (r : a.Pending) : Prob.half.combine (m r) (m r) +
        Prob.half.combine (A r) (B r) - P r +
        (1+(Prob.reciprocal (2*n)).val - ↑(1:ℕ)) =
        (Prob.half.combine (m r) (m r) + (1+(Prob.reciprocal (2*n)).val)) +
          Prob.half.combine (A r) (B r) - (P r + ↑(1:ℕ)) := by ring
    rw [funext ee] at t'
    exact t' x

theorem liftLaw (h : Law a) (hp : p ≤ v+1) : Law (a.next hp) where
  toStable := advance h.toStable hp
  openFee := openNext h
  dueFee := dueNext h
  fullFee := fullNext h hp

theorem finalLaw : Law unsealed :=
  liftLaw (liftLaw (liftLaw (liftLaw base (by decide)) (by decide)) (by decide)) (by decide)

open Boundary

theorem sealPrice (x : layer5.S) (f : layer5.S → ℝ) :
    (run5.run false x).price f =
      (unsealed.low true x).price (fun z => (unsealed.resolve z).price f) := by
  cases x with
  | inl x =>
    change (unsealed.knownL true x).price f =
      (unsealed.knownL true x).price (fun z => (0:ℝ)+f z)
    simp
  | inr x => exact Step.bind_price (unsealed.L true x) unsealed.resolve f

theorem sealHigh (x : layer5.S) (f : layer5.S → ℝ) :
    (run5.run true x).price f = (unsealed.high true x).price f := by
  cases x <;> rfl

def surcharge (x : unsealed.S) :=
  (unsealed.high true x).out.eval (fun y => (unsealed.high true y).fee)

theorem priceL (tail : Guard.Word) (x : layer5.S) :
    run5.quote x (.H :: .L :: tail) = run5.quote x (.L :: tail) + surcharge x := by
  let f : unsealed.S → ℝ := fun z => run5.quote z tail
  have e := finalLaw.fullFee true (fun z => (unsealed.resolve z).price f) x
  simp only [Dist.sub] at e
  simp only [Machine.price,letter,sealPrice,sealHigh]
  change (unsealed.high true x).fee + (unsealed.high true x).out.eval
      (fun y => (unsealed.low true y).price (fun z => (unsealed.resolve z).price f)) =
    (unsealed.low true x).price (fun z => (unsealed.resolve z).price f) + surcharge x
  unfold surcharge
  linarith only [e]

theorem priceH (tail : Guard.Word) (x : layer5.S) :
    run5.quote x (.H :: .H :: tail) = run5.quote x (.H :: tail) + surcharge x := by
  let f : unsealed.S → ℝ := fun z => run5.quote z tail
  have e := FixedMean.twice (finalLaw.whole true) f x
  let fee := fun z => (unsealed.high true z).fee
  let out := fun z => (unsealed.high true z).out
  simp only [Machine.price,letter,sealHigh]
  change fee x + (out x).eval (fun y => fee y + (out y).eval f) =
    fee x + (out x).eval f + (out x).eval fee
  rw [Dist.add]
  change (out x).eval (fun y => (out y).eval f) = (out x).eval f at e
  rw [e]
  ring

theorem one (d : Dist layer5.S) (front tail : Guard.Word) :
    plainCost d (front ++ .H :: .L :: tail) = plainCost d (front ++ .L :: tail) +
      (plainCost d (front ++ [.H,.H]) - plainCost d (front ++ [.H])) := by
  have e (x : layer5.S) :
      run5.quote x (front ++ .H :: .L :: tail) = run5.quote x (front ++ .L :: tail) +
        (run5.quote x (front ++ [.H,.H]) - run5.quote x (front ++ [.H])) := by
    induction front generalizing x with
    | nil =>
      simp only [List.nil_append,priceL,priceH]
      ring
    | cons b front ih =>
      simp only [List.cons_append,Machine.price,Step.price,ih,Dist.add,Dist.sub]
      ring
  unfold plainCost
  rw [funext e,Dist.add,Dist.sub]

theorem remove (d : Dist layer5.S) (front tail : Guard.Word) (k : ℕ) :
    plainCost d (front ++ (word k ++ .L :: tail)) =
      plainCost d (front ++ .L :: tail) +
      k * (plainCost d (front ++ [.H,.H]) - plainCost d (front ++ [.H])) := by
  cases k with
  | zero => simp [word]
  | succ k =>
    rw [substring d front (.L :: tail) k]
    have e := one d (front ++ [.H]) tail
    simp only [List.append_assoc,List.cons_append,List.nil_append] at e
    have t := substring d front [] 2
    change plainCost d (front ++ [.H,.H,.H]) = _ at t
    rw [e,one d front tail,t]
    push_cast
    ring

end
end HeapBounds.Truncation.Concrete.Count.Erase

#print axioms HeapBounds.Truncation.Concrete.Count.Erase.remove
