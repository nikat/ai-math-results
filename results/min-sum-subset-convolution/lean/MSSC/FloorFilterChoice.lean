import MSSC.FloorFilter

/-! Choosing the numerical coordinate by a finite minimum. The proof
allows repeated events and arbitrary nonnegative integer weights. -/

namespace MSSC.FloorFilter
open Filter Select

def trials (B p : Nat) : List Choice :=
  (moduli B p).flatMap fun q => (List.range q).map (Prod.mk q)

theorem mem_trials {B p : Nat} {c : Choice} :
    c ∈ trials B p ↔ c.1 ∈ moduli B p ∧ c.2 < c.1 := by
  rcases c with ⟨q,a⟩
  simp [trials]

theorem trialCount (B p : Nat) : (trials B p).length ≤ B*p*upper B p := by
  have bound (qs : List Nat) (h : ∀ q ∈ qs, q ≤ upper B p) :
      (qs.flatMap fun q => (List.range q).map (Prod.mk q)).length ≤ qs.length*upper B p := by
    induction qs with
    | nil => simp
    | cons q qs ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_range,
        List.length_cons,Nat.succ_mul,Nat.add_comm _ (upper B p)]
      exact Nat.add_le_add (h q List.mem_cons_self) (ih (fun r hr => h r (by simp [hr])))
  simpa only [trials,(supply B p).1] using bound (moduli B p)
    (fun q hq => ((supply B p).2.2 q hq).2.2)

def weight (D : Nat) (c : Choice) := D/c.1

def weighted (D : Nat) (cs : List Choice) (f : Choice → Nat) :=
  (cs.map fun c => weight D c * f c).sum

theorem weight_total (B p : Nat) :
    let qs := moduli B p
    weighted qs.prod (trials B p) (fun _ => 1) = qs.prod * qs.length := by
  let D := (moduli B p).prod
  have eq (l : List Nat) (h : ∀ q ∈ l, q ∣ D) :
      weighted D (l.flatMap fun q => (List.range q).map (Prod.mk q)) (fun _ => 1) =
      D*l.length := by
    induction l with
    | nil => simp [weighted]
    | cons q l ih =>
      have a := ih (fun r hr => h r (by simp [hr]))
      have step : weighted D ((List.range q).map (Prod.mk q)) (fun _ => 1) = D := by
        have sum (xs : List Nat) :
            (xs.map fun _ => D/q).sum = (D/q)*xs.length := by
          induction xs <;> simp_all [Nat.mul_succ,Nat.add_comm]
        simp only [weighted,weight,List.map_map,Function.comp_def,Nat.mul_one,sum,
          List.length_range,Nat.div_mul_cancel (h q List.mem_cons_self)]
      rw [List.flatMap_cons,List.length_cons,Nat.mul_succ,Nat.add_comm]
      unfold weighted at *
      rw [List.map_append,List.sum_append,step,a]
  apply eq
  intro q hq
  obtain ⟨l,r,e⟩ := List.append_of_mem hq
  unfold D
  rw [e,List.prod_append,List.prod_cons]
  exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right ..) _

theorem weight_one (B p : Nat) (u : Event) :
    let qs := moduli B p
    weighted qs.prod (trials B p) (fun c => if hit p c u then u.weight else 0) =
      passMass p qs.prod u.x u.y u.z qs * u.weight := by
  let D := (moduli B p).prod
  have eq (q : Nat) (l : List Nat) :
      weighted D (l.map (Prod.mk q)) (fun c => if hit p c u then u.weight else 0) =
      (D/q)*(l.filter (fun a => hit p (q,a) u)).length*u.weight := by
    induction l with
    | nil => simp [weighted]
    | cons a l ih =>
      simp only [List.map_cons, weighted,List.sum_cons,weight] at ih ⊢
      rw [List.filter_cons,ih]
      split <;> simp [*,Nat.mul_add,Nat.add_mul,Nat.add_comm]
  have step (l : List Nat) :
      weighted D (l.flatMap fun q => (List.range q).map (Prod.mk q))
        (fun c => if hit p c u then u.weight else 0) =
      passMass p D u.x u.y u.z l * u.weight := by
    induction l with
    | nil => simp [weighted,passMass]
    | cons q qs ih =>
      have t := eq q (List.range q)
      unfold weighted at *
      rw [List.flatMap_cons,List.map_append,List.sum_append,t,ih]
      simp only [passMass,List.map_cons,List.sum_cons,passingMultipliers,Int.toNat_natCast,
        Nat.add_mul,hit]
  exact step _

private theorem weighted_add (D : Nat) (cs : List Choice) (f g : Choice → Nat) :
    weighted D cs (fun c => f c + g c) = weighted D cs f + weighted D cs g := by
  induction cs with
  | nil => simp [weighted]
  | cons a cs ih =>
    simp only [weighted,List.map_cons,List.sum_cons,Nat.mul_add] at *
    rw [ih]
    omega

theorem weighted_bound {B : Nat} (l : Nat) (xs : List Event)
    (valid : ∀ u ∈ xs, Small B u) :
    let p := radix l
    let qs := moduli B p
    p * weighted qs.prod (trials B p) (score p xs) ≤ 6 * (qs.prod * qs.length) * total xs := by
  let p := radix l
  induction xs with
  | nil =>
    have zero (D : Nat) (l : List Choice) : weighted D l (fun _ => 0) = 0 := by
      induction l <;> simp_all [weighted]
    have e : score (radix l) [] = fun _ => 0 := rfl
    simp [e,total,zero]
  | cons u xs ih =>
    obtain ⟨nz,small⟩ := valid u List.mem_cons_self
    have a := (average l nz small).2
    rw [← Nat.mul_assoc] at a
    have b := ih (fun v hv => valid v (by simp [hv]))
    have eq : score p (u::xs) =
        fun c => (if hit p c u then u.weight else 0) + score p xs c := by
      funext c
      simp only [score,total,List.filter_cons]
      split <;> simp
    have eh : total (u::xs) = u.weight + total xs := rfl
    change p * weighted _ _ (score p (u::xs)) ≤ _
    rw [eq,weighted_add,weight_one,Nat.mul_add,← Nat.mul_assoc p,eh,Nat.mul_add _ u.weight]
    exact Nat.add_le_add (Nat.mul_le_mul_right u.weight a) b

private theorem weighted_lower (D : Nat) (l : List Choice) (f : Choice → Nat) (k : Nat)
    (low : ∀ c ∈ l, k ≤ f c) :
    weighted D l (fun _ => 1) * k ≤ weighted D l f := by
  induction l with
  | nil => simp [weighted]
  | cons a l ih =>
    simp only [weighted,List.map_cons,List.sum_cons,Nat.mul_one,Nat.add_mul] at ih ⊢
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (low a (by simp)))
      (ih fun b hb => low b (by simp [hb]))

def choose (B l : Nat) (xs : List Event) :=
  best (score (radix l) xs) (trials B (radix l))

/-- The actual deterministic minimum attains the two-step average bound.
The denominator D never enters the minimization. -/
theorem choose_spec (B l : Nat) (hb : 0 < B) (xs : List Event)
    (valid : ∀ u ∈ xs, Small B u) :
    let p := radix l
    let c := choose B l xs
    c ∈ trials B p ∧ p * score p xs c ≤ 6 * total xs := by
  let p := radix l
  let qs := moduli B p
  let c := choose B l xs
  have hp := positive l
  obtain ⟨len,_,pr⟩ := supply B p
  have pos : ∀ q ∈ qs, 0 < q := fun q h => Nat.lt_of_lt_of_le hp (pr q h).2.1
  have hq : 0 < qs.length := len.symm ▸ Nat.mul_pos hb hp
  have ne : trials B p ≠ [] := by
    have mem := List.getElem_mem hq
    have t : (qs[0],0) ∈ trials B p := mem_trials.mpr ⟨mem,pos _ mem⟩
    intro e
    rw [e] at t
    contradiction
  obtain ⟨mem,opt⟩ := best_spec (score p xs) _ ne
  refine ⟨mem,?_⟩
  have prod (l : List Nat) (h : ∀ q ∈ l, 0 < q) : 0 < l.prod := by
    induction l with
    | nil => simp
    | cons q l ih =>
      exact Nat.mul_pos (h q (by simp)) (ih (fun a ha => h a (by simp [ha])))
  have low := weighted_lower qs.prod _ (score p xs) (score p xs c) opt
  rw [weight_total] at low
  have lim := Nat.le_trans (Nat.mul_le_mul_left p low) (weighted_bound l xs valid)
  change p * (qs.prod * qs.length * score p xs c) ≤ 6 * (qs.prod*qs.length) * total xs at lim
  rw [Nat.mul_left_comm p,Nat.mul_comm 6,Nat.mul_assoc (qs.prod*qs.length)] at lim
  exact Nat.le_of_mul_le_mul_left lim (Nat.mul_pos (prod qs pos) hq)

abbrev Triple := Int × Int × Int

def unit (u : Triple) : Event := ⟨u.1,u.2.1,u.2.2,1⟩

theorem unit_total (xs : List Triple) : total (xs.map unit) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change 1 + total (xs.map unit) = _
    rw [ih,List.length_cons,Nat.add_comm]

/-- A list can repeat a triple any number of times. The conclusion counts
occurrences, so no distinctness assumption is needed. -/
theorem candidate (n β l : Nat) (xs : List Triple)
    (valid : ∀ u ∈ xs, u.1+u.2.1-u.2.2 ≠ 0 ∧ (u.1+u.2.1-u.2.2).natAbs < 2^(n+β+7)) :
    ∃ q ∈ moduli (n+β+7) (radix l), ∃ a : Nat, a < q ∧
      2^l * (xs.filter (fun u => decide (Pass (radix l) q a u.1 u.2.1 u.2.2))).length
        ≤ xs.length := by
  have ok : ∀ u ∈ xs.map unit, Small (n+β+7) u := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    exact valid v hv
  obtain ⟨mem,b⟩ := choose_spec (n+β+7) l (by omega) _ ok
  obtain ⟨hq,ha⟩ := mem_trials.mp mem
  refine ⟨_,hq,_,ha,?_⟩
  rw [unit_total,score,List.filter_map,unit_total,radix,Nat.mul_assoc] at b
  exact (show ∀ x y : Nat, 8*x ≤ 6*y → x ≤ y by intros; omega) _ _ b

end MSSC.FloorFilter
