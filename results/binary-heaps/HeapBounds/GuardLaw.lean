import HeapBounds.Guard
import HeapBounds.Shuffle

/-!
# Local shuffle calculation for ordinary and guarded visits

Words list the old keys from greatest to least. The incoming low key is
inserted in one of the gaps, including the gaps at the two ends. It is
enough to count how many keys on the open side precede the insertion.
We first count this statistic on every pair of fixed internal orders.
The resulting laws apply to arbitrary families of internal orders.

The local continuation may depend on the output mark and on the full
insertion rank within the open group. In particular the calculation does
not treat two physical children as independent after a comparison.
-/

namespace HeapBounds.Guard.Local
open HeapBounds.Shuffle Finset Mark Letter Law
open scoped Classical
noncomputable section

abbrev Order := Shuffle.Word

/-- Sum over all insertion positions, scoring a gap by the number of
keys of the selected side preceding it. -/
def gaps (s : Side) (f : ℕ → ℝ) : Order → ℝ
  | [] => f 0
  | a :: t => f 0 + gaps s (if s a then fun r => f (r+1) else f) t

private theorem gaps_left {s : Side} {u : Order} (hu : Pure s true u) (f : ℕ → ℝ) :
    gaps s f u = ∑ i ∈ range (u.length+1), f i := by
  induction u generalizing f with
  | nil => simp [gaps]
  | cons a t ih =>
    rw [gaps,ite_eq_left (hu a (by simp)),ih (fun i hi => hu i (by simp [hi])),
      List.length_cons,sum_range_succ' f (t.length+1)]
    exact add_comm _ _

private theorem gaps_right {s : Side} {v : Order} (hv : Pure s false v) (f : ℕ → ℝ) :
    gaps s f v = (v.length+1 : ℝ) * f 0 := by
  induction v with
  | nil => simp [gaps]
  | cons b t ih =>
    rw [gaps,ite_eq_right (by simp [hv b (by simp)]),ih (fun i hi => hv i (by simp [hi])),
      List.length_cons]
    push_cast
    ring

/-- Every internal gap occurs with identical multiplicity. This counts
actual interleavings, including those with very unequal external gaps. -/
theorem gaps_weaves {s : Side} {u v : Order} (hu : Pure s true u)
    (hv : Pure s false v) (f : ℕ → ℝ) :
    ∑ w ∈ weaves u v, gaps s f w =
      (((u.length+v.length+1).choose (u.length+1) : ℕ) : ℝ) *
      ∑ i ∈ range (u.length+1), f i := by
  induction u,v using weaves.induct generalizing f with
  | case1 v => simp [weaves,gaps_right hv]
  | case2 a t => simp [weaves,gaps_left hu]
  | case3 a t b r ihl ihr =>
    have ha := hu a (by simp)
    have hb := hv b (by simp)
    have ht : Pure s true t := fun i hi => hu i (by simp [hi])
    have hr : Pure s false r := fun i hi => hv i (by simp [hi])
    have ne : a ≠ b := by intro h; rw [h,hb] at ha; contradiction
    have dis : Disjoint ((weaves t (b::r)).image (a::·))
        ((weaves (a::t) r).image (b::·)) := by
      rw [disjoint_left]
      intro w hw hv'
      obtain ⟨_,_,rfl⟩ := mem_image.mp hw
      obtain ⟨_,_,eq⟩ := mem_image.mp hv'
      exact ne (List.cons.inj eq.symm).1
    rw [weaves,sum_union dis,sum_image (cons_injective _).injOn,
      sum_image (cons_injective _).injOn]
    simp only [gaps,ha,hb,ite_true,Bool.false_eq_true,ite_false,sum_add_distrib,
      sum_const,nsmul_eq_mul,ihl ht hv,ihr hu hr,card_weaves ht hv,card_weaves hu hr,
      List.length_cons,Nat.succ_add,Nat.add_succ]
    rw [sum_range_succ' f (t.length+1),
      Nat.choose_succ_succ (t.length+r.length+2) (t.length+1),
      Nat.choose_succ_succ (t.length+r.length+1) t.length]
    push_cast
    ring

def average (T : Finset Order) (f : Order → ℝ) : ℝ :=
  (∑ w ∈ T, f w) / T.card

private theorem pool_ne {s : Side} {a b : ℕ} {A B : Finset Order}
    (ha : Family s true a A) (hb : Family s false b B)
    (na : A.Nonempty) (nb : B.Nonempty) : (pool A B).Nonempty := by
  rw [← card_pos,card_pool ha hb]
  exact Nat.mul_pos (Nat.mul_pos (card_pos.mpr na) (card_pos.mpr nb))
    (Nat.choose_pos (Nat.le_add_right _ _))

theorem average_add {T : Finset Order} (nt : T.Nonempty) (c : ℝ) (g : Order → ℝ) :
    average T (fun w => c + g w) = c + average T g := by
  have hn : (T.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr nt).ne'
  rw [average,sum_add_distrib,sum_const,nsmul_eq_mul,add_div,mul_div_cancel_left₀ _ hn]
  rfl

/-- Restriction of insertion into a uniform shuffle to the chosen
component is itself uniform. The left side sums prices over all gaps
and averages over the old orders only. -/
theorem average_gaps {s : Side} {a b : ℕ} {A B : Finset Order}
    (ha : Family s true a A) (hb : Family s false b B)
    (na : A.Nonempty) (nb : B.Nonempty) (f : ℕ → ℝ) :
    average (pool A B) (gaps s f) =
      ((a : ℝ)+b+1) * ((∑ i ∈ range (a+1), f i) / ((a:ℝ)+1)) := by
  have hn : ((pool A B).card : ℝ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr (pool_ne ha hb na nb)).ne'
  rw [average,div_eq_iff hn,sum_pool ha hb,card_pool ha hb]
  let y := (((a+b+1).choose (a+1) : ℕ) : ℝ) * ∑ i ∈ range (a+1), f i
  have h : (∑ u ∈ A, ∑ v ∈ B, ∑ w ∈ weaves u v, gaps s f w) =
      ∑ _ ∈ A, ∑ _ ∈ B, y := by
    refine sum_congr rfl (fun u hu => sum_congr rfl (fun v hv => ?_))
    rw [gaps_weaves (ha _ hu).1 (hb _ hv).1,(ha _ hu).2,(hb _ hv).2]
  rw [h, sum_const, sum_const, nsmul_eq_mul,nsmul_eq_mul]
  have e : ((a:ℝ)+b+1) * (a+b).choose a =
      (((a+b+1).choose (a+1) : ℕ) : ℝ) * ((a:ℝ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (a+b) a
  simp only [y,Nat.cast_mul]
  field_simp
  rw [mul_assoc _ ((a:ℝ)+b+1),e]
  ring

/-- After an observed left win, comparing the exposed second key to
the other root gives the actual guard split. Both probabilities refer
to the rank permutations of the original comparison program. -/
theorem guard_choice {N : ℕ} {p : Prog} {H : List Obs} {s : Side}
    {A B : Finset Order} {k a b c : ℕ}
    (h : Split N p H s A B (k+1) (k+1) a b)
    (hc : Top (residual A a) c) :
    ((wins N p H a b).card : ℝ) / (paths N p H).card = 1/2 ∧
    ((∑ σ ∈ wins N p H a b,
       if (word σ).tail.idxOf c ≤ (word σ).tail.idxOf b then (1:ℝ) else 0) /
      (wins N p H a b).card = (k:ℝ)/(2*k+1)) := by
  constructor
  · rw [h.win_probability (by omega)]
    push_cast
    field_simp
    ring
  · rw [h.win_residual_mean (fun w => if w.idxOf c ≤ w.idxOf b then 1 else 0)]
    have hr := family_residual h.sideA a
    have nr : (residual A a).Nonempty := by
      obtain ⟨w,hw⟩ := h.nonempty.1
      have e := h.topA _ hw
      cases w with
      | nil => simp at e
      | cons i t =>
        simp at e
        subst i
        exact ⟨t,(mem_residual A a t).mpr hw⟩
    have eq := filter_congr (s := pool (residual A a) B)
      (fun w hw => (head_iff hr h.sideB hc h.topB w hw).1)
    rw [sum_boole,eq,pool_probability hr h.sideB nr h.nonempty.2 (by omega)]
    push_cast
    ring

/-- f r is a complete continuation price after a *vacant* child fill
with r open keys above the incoming one. At rank zero an occupied
child must also compare its root. The high input makes that comparison
as well and has the same outgoing state as the uppermost low slot. -/
def occupied (f : ℕ → ℝ) (r : ℕ) : ℝ :=
  if r = 0 then f r + 1 else f r

def low (m : ℕ) (f : ℕ → ℝ) : ℝ := (∑ r ∈ range m, occupied f r) / m
def high (f : ℕ → ℝ) : ℝ := f 0 + 1
def below (k : ℕ) (f : ℕ → ℝ) : ℝ := (∑ r ∈ range k, f (r+1)) / k

theorem signed_fill (k : ℕ) (f : ℕ → ℝ) :
    below k f = (((k:ℝ)+1) * low (k+1) f - high f) / (((k:ℝ)+1)-1) := by
  rw [low,high,below,sum_range_succ',Nat.cast_add,Nat.cast_one,
    mul_div_cancel₀ _ (by positivity),add_sub_cancel_right]
  simp [occupied]

/-- A step's charge is added to the ordinary price of the selected child.
F can in particular include an arbitrary continuation for each new mark. -/
def pay (m : ℕ) (F : Mark → ℕ → ℝ) (t : Step) : ℝ :=
  t.charge + match t.letter with
    | .L => low m (F t.next)
    | .H => high (F t.next)

section Ordinary

/-- The child with the old maximum has already been identified. One
gap above that maximum produces a high descent, all the other gaps
are interleaved with the two groups remaining after its deletion. -/
def ordinaryLow (m : ℕ) (s : Side) (T : Finset Order) (i : Bool)
    (F : Mark → ℕ → ℝ) : ℝ :=
  average T (fun w => (high (F (D i)) + 1) + gaps s (occupied (F U)) w) /
    (2*(m:ℝ)+1)

theorem ordinary_visit {s : Side} {k : ℕ} {A B : Finset Order}
    (ha : Family s true k A) (hb : Family s false (k+1) B)
    (na : A.Nonempty) (nb : B.Nonempty) (i : Bool) (F : Mark → ℕ → ℝ) :
    ordinaryLow (k+1) s (pool A B) i F =
      eval (transitions (k+1) (D i) L) (pay (k+1) F) := by
  rw [ordinaryLow,average_add (pool_ne ha hb na nb),average_gaps ha hb na nb]
  simp only [transitions,ordinary,highProb,eval_cons,eval_nil,pay,low]
  push_cast
  field_simp
  ring

theorem ordinary_high (m : ℕ) (i : Bool) (F : Mark → ℕ → ℝ) :
    high (F (D i)) + 1 = eval (transitions m (D i) H) (pay m F) := by
  simp [transitions,ordinary,highProb,pay,add_comm]

/-- The orientation is fresh when the two groups have the same size
and there has been no comparison between them. -/
theorem fair {s : Side} {m : ℕ} {A B : Finset Order}
    (ha : Family s true m A) (hb : Family s false m B)
    (na : A.Nonempty) (nb : B.Nonempty) (hm : 0 < m) :
    (((pool A B).filter (takes s)).card : ℝ) / (pool A B).card = 1/2 := by
  rw [pool_probability ha hb na nb (by omega)]
  field_simp
  ring

end Ordinary

/-- In E₀ the deleted larger maximum p was in the open group.
In E₁ it was q in the sibling. After deletion there are respectively
m-2 and m-1 open keys left. -/
def remaining (m : ℕ) (i : Bool) := if i then m-1 else m-2

/-- Scores for all insertion positions below the larger maximum. In
E₁ a win inside the open group also requires a comparison to q. -/
def under (i : Bool) (f : ℕ → ℝ) (r : ℕ) :=
  if i then occupied f r else f (r+1)

/-- All insertion positions in descending order, first the two slots
above both old maxima, then the gaps in their residual shuffle. -/
def guardedLow (m : ℕ) (s : Side) (T : Finset Order) (i : Bool)
    (F : Mark → ℕ → ℝ) : ℝ :=
  average T (fun w =>
    ((F (E i) 0 + 2 + bit i) + (F (E i) 0 + 1 + bit i)) +
     gaps s (under i (F (D false))) w) / (2*(m:ℝ)+1)

theorem guarded_high (m : ℕ) (i : Bool) (F : Mark → ℕ → ℝ) :
    F (E i) 0 + 2 + bit i = eval (transitions m (E i) H) (pay m F) := by
  simp [transitions,pay,high]
  ring

section Guarded

variable {s : Side} {k : ℕ} {A B : Finset Order} (hk : 0 < k) (i : Bool)
    (ha : Family s true (remaining (k+1) i) A)
    (hb : Family s false (if i then k else k+1) B)
    (na : A.Nonempty) (nb : B.Nonempty)

include hk ha hb na nb

theorem average_under (f : ℕ → ℝ) :
    average (pool A B) (gaps s (under i f)) =
    (2*(k:ℝ)+1) * (if i then low (k+1) f else below k f) := by
  rw [average_gaps ha hb na nb]
  cases i with
  | false =>
    have he : remaining (k+1) false + 1 = k := by
      simp [remaining]; omega
    have he' : (remaining (k+1) false : ℝ) + 1 = k := by exact_mod_cast he
    simp only [he,Bool.false_eq_true,ite_false,under,below,Nat.cast_add,Nat.cast_one,he']
    rw [show (remaining (k+1) false : ℝ) + ((k:ℝ)+1) + 1 = 2*k+1 by linarith]
  | true =>
    simp only [remaining,ite_true,Nat.add_sub_cancel,under,low,Nat.cast_add,Nat.cast_one]
    ring

/-- The non-signed probabilities of the three events in the guard
table. The test values a, b and c may be arbitrary. The middle event
is impossible in E₀. -/
theorem guard_events (a b c : ℝ) :
    average (pool A B) (fun w => (c+c) +
      gaps s (fun r => if i && (r == 0) then b else a) w) / (2*((k:ℝ)+1)+1) =
      lower (k+1) i * a + (q (k+1) - lower (k+1) i) * b + (1 - q (k+1)) * c := by
  rw [average_add (pool_ne ha hb na nb),average_gaps ha hb na nb]
  cases i with
  | false =>
    have he : remaining (k+1) false + 1 = k := by
      simp [remaining]; omega
    have he' : (remaining (k+1) false : ℝ) + 1 = k := by exact_mod_cast he
    simp only [he,Bool.false_eq_true,Bool.false_and,ite_false,
      sum_const,nsmul_eq_mul,card_range,he',lower,bit,q]
    push_cast
    field_simp
    rw [show (remaining (k+1) false : ℝ) = k-1 by linarith]
    ring
  | true =>
    simp only [remaining,ite_true,Nat.add_sub_cancel,Bool.true_and,beq_iff_eq,lower,bit,q]
    rw [sum_range_succ']
    simp only [Nat.succ_ne_zero,ite_false,ite_true,sum_const,nsmul_eq_mul,card_range]
    push_cast
    field_simp
    ring

/-- The signed transition used in Guard.cost is the expectation of
the actual slot prices. This includes the two different final-test
costs and the charge replacing the missing comparison on a middle win. -/
theorem guarded_visit (F : Mark → ℕ → ℝ) :
    guardedLow (k+1) s (pool A B) i F =
      eval (transitions (k+1) (E i) L) (pay (k+1) F) := by
  rw [guardedLow, average_add (pool_ne ha hb na nb), average_under hk i ha hb na nb,
    open_expansion]
  simp only [pay,zero_add,Nat.cast_add,Nat.cast_one]
  rw [← signed_fill]
  cases i
  · simp only [lower,bit,q,high,Bool.false_eq_true,ite_false]
    push_cast
    field_simp
    ring
  · simp only [lower,bit,q,ite_true]
    rw [signed_fill]
    simp only [high,add_sub_cancel_right]
    push_cast
    field_simp
    ring

end Guarded

/-! Restore the original rank sample. The two residual pools of
interleavings have different selected sides. -/

section Partition

variable {s : Side} {a b : ℕ} {A B : Finset Order} {p q' : ℕ}

def flipSide (s : Side) : Side := fun j => !s j

theorem flip_true (h : Family s false a A) : Family (flipSide s) true a A := by
  intro w hw
  exact ⟨fun i hi => by simp [flipSide,(h _ hw).1 i hi],(h _ hw).2⟩

theorem flip_false (h : Family s true a A) : Family (flipSide s) false a A := by
  intro w hw
  exact ⟨fun i hi => by simp [flipSide,(h _ hw).1 i hi],(h _ hw).2⟩

theorem flip_pool (ha : Family s true a A) (hb : Family s false b B) :
    pool B A = pool A B := by
  ext w
  rw [mem_pool (flip_true hb) (flip_false ha),mem_pool ha hb]
  unfold flipSide
  simp [left,right,and_comm]

theorem residual_ne (t : Top A p) (h : A.Nonempty) :
    (residual A p).Nonempty := by
  obtain ⟨w,hw⟩ := h
  have eq := t _ hw
  cases w with
  | nil => simp at eq
  | cons x xs =>
    simp at eq
    subst x
    exact ⟨xs,(mem_residual A p xs).mpr hw⟩

private theorem left_part (ha : Family s true (a+1) A) (hb : Family s false (b+1) B)
    (na : A.Nonempty) (ta : Top A p) (tb : Top B q') :
    (pool A B).filter (takes s) = (pool (residual A p) B).image (p :: ·) := by
  rw [← residual_left ha hb _ (head_of_pure_top ha ta na), ← residual_image]
  exact filter_congr fun w hw => (head_iff ha hb ta tb w hw).2

private theorem right_part (ha : Family s true (a+1) A) (hb : Family s false (b+1) B)
    (nb : B.Nonempty) (ta : Top A p) (tb : Top B q') :
    (pool A B).filter (fun w => ¬ takes s w) = (pool (residual B q') A).image (q' :: ·) := by
  rw [← left_part (flip_true hb) (flip_false ha) nb tb ta,flip_pool ha hb]
  apply filter_congr
  intro w hw
  cases w with
  | nil =>
    have h := ta _ ((mem_pool ha hb []).mp hw).1
    simp [left] at h
  | cons i w => simp [takes,flipSide]

private theorem avg_piece {T : Finset Order} (a : ℕ) (f : Order → ℝ) :
    (∑ w ∈ T.image (a :: ·), f w.tail) =
      ((T.image (a :: ·)).card : ℝ) * average T f := by
  rw [card_image_of_injective _ (cons_injective _),sum_image (cons_injective _).injOn]
  by_cases h : T = ∅
  · simp [h]
  · have e : (T.card:ℝ) ≠ 0 := by exact_mod_cast
      (card_pos.mpr (ne_empty_iff_nonempty.mp h)).ne'
    rw [average,mul_div_cancel₀ _ e]
    rfl

/-- Split at a root comparison. Each continuation sees the exact
residual shuffle after deletion of the winning root. -/
theorem average_heads (ha : Family s true (a+1) A) (hb : Family s false (b+1) B)
    (na : A.Nonempty) (nb : B.Nonempty) (ta : Top A p) (tb : Top B q')
    (f g : Order → ℝ) :
    average (pool A B) (fun w => if w.idxOf p ≤ w.idxOf q' then f w.tail else g w.tail) =
    (((a:ℝ)+1)/(a+b+2)) * average (pool (residual A p) B) f +
    (((b:ℝ)+1)/(a+b+2)) * average (pool (residual B q') A) g := by
  let T := pool A B
  have eq :
      (∑ w ∈ T, if w.idxOf p ≤ w.idxOf q' then f w.tail else g w.tail) =
      (∑ w ∈ T.filter (takes s), f w.tail) +
        (∑ w ∈ T.filter (fun w => ¬ takes s w), g w.tail) := by
    rw [sum_filter,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro w hw
    simp only [(head_iff ha hb ta tb _ hw).1]
    by_cases h : takes s w <;> simp [h]
  have l : ((T.filter (takes s)).card : ℝ)/T.card = ((a:ℝ)+1)/(a+b+2) := by
    rw [pool_probability ha hb na nb (by omega)]
    push_cast
    ring
  have r : ((T.filter (fun w => ¬ takes s w)).card : ℝ)/T.card =
      ((b:ℝ)+1)/(a+b+2) := by
    have h := pool_probability (flip_true hb) (flip_false ha) nb na (by omega)
    rw [left_part (flip_true hb) (flip_false ha) nb tb ta,flip_pool ha hb,
      ← right_part ha hb nb ta tb] at h
    refine h.trans ?_
    push_cast
    ring
  rw [average,eq,← l,← r]
  unfold T
  rw [left_part ha hb na ta tb,right_part ha hb nb ta tb,avg_piece,avg_piece]
  ring

end Partition

/-- Prices averaged over insertion positions for a fixed old order. -/
def onGuard (m : ℕ) (s : Side) (i : Bool) (F : Mark → ℕ → ℝ) (w : Order) : ℝ :=
  (((F (E i) 0 + 2 + bit i) + (F (E i) 0 + 1 + bit i)) +
     gaps s (under i (F (D false))) w) / (2*(m:ℝ)+1)

def onOrdinary (m : ℕ) (s : Side) (i : Bool) (F : Mark → ℕ → ℝ) (w : Order) : ℝ :=
  (high (F (D i)) + 1 + gaps s (occupied (F U)) w) / (2*(m:ℝ)+1)

private theorem average_guard (m : ℕ) (s : Side) (i : Bool) (F : Mark → ℕ → ℝ)
    (T : Finset Order) : average T (onGuard m s i F) = guardedLow m s T i F := by
  simp only [average,onGuard,guardedLow,div_eq_mul_inv,← sum_mul]
  ring

private theorem average_ordinary (m : ℕ) (s : Side) (i : Bool) (F : Mark → ℕ → ℝ)
    (T : Finset Order) : average T (onOrdinary m s i F) = ordinaryLow m s T i F := by
  simp only [average,onOrdinary,ordinaryLow,div_eq_mul_inv,← sum_mul]
  ring

/-- Low visit to an undirected node with arbitrary admissible child
orders. The one new comparison exposes the old winning child. -/
theorem undirected_visit {s : Side} {k a b : ℕ} {A B : Finset Order}
    (ha : Family s true (k+1) A) (hb : Family s false (k+1) B)
    (na : A.Nonempty) (nb : B.Nonempty) (ta : Top A a) (tb : Top B b)
    (F : Bool → Mark → ℕ → ℝ) :
    1 + average (pool A B) (fun w => if w.idxOf a ≤ w.idxOf b then
      onOrdinary (k+1) s false (F false) w.tail else
      onOrdinary (k+1) (flipSide s) true (F true) w.tail) =
    eval (transitions (k+1) U L) (fun t => pay (k+1) (F t.side) t) := by
  rw [average_heads ha hb na nb ta tb, average_ordinary,average_ordinary,
      ordinary_visit (family_residual ha a) hb (residual_ne ta na) nb,
      ordinary_visit (family_residual (flip_true hb) b) (flip_false ha) (residual_ne tb nb) na]
  have eq : ((k:ℝ)+1)/(k+k+2) = 1/2 := by field_simp; ring
  rw [eq]
  simp only [transitions,eval_append,eval_scale,ordinary,eval_cons,eval_nil,pay]
  ring

section Original

variable {N : ℕ} {p : Prog} {H : List Obs} {s : Side}
    {A B : Finset Order} {k a b c : ℕ}
    (h : Split N p H s A B (k+1) (k+1) a b)
    (hc : Top (residual A a) c)

include h in
theorem control_conditional (F : Mark → ℕ → ℝ) :
    (∑ σ ∈ wins N p H a b, onOrdinary (k+1) s false F (word σ).tail) /
      (wins N p H a b).card = eval (transitions (k+1) (D false) L) (pay (k+1) F) := by
  rw [h.win_residual_mean (onOrdinary (k+1) s false F)]
  exact (average_ordinary _ _ _ _ _).trans (ordinary_visit (family_residual h.sideA a)
    h.sideB (residual_ne h.topA h.nonempty.1) h.nonempty.2 _ _)

/-- On each actual order after the left win compare p and b, switch
the open side in the second branch, and remove the greater maximum.
The shared guard has already been removed from the word. -/
def onSelected (m : ℕ) (s : Side) (c b : ℕ) (F : Bool → Mark → ℕ → ℝ)
    (w : Order) : ℝ :=
  if w.idxOf c ≤ w.idxOf b then onGuard m s false (F false) w.tail
  else onGuard m (flipSide s) true (F true) w.tail

include h hc in
theorem guarded_conditional (hk : 0 < k) (F : Bool → Mark → ℕ → ℝ) :
    (∑ σ ∈ wins N p H a b, onSelected (k+1) s c b F (word σ).tail) /
      (wins N p H a b).card =
    (k:ℝ)/(2*k+1) * eval (transitions (k+1) (E false) L) (pay (k+1) (F false)) +
    ((k:ℝ)+1)/(2*k+1) * eval (transitions (k+1) (E true) L) (pay (k+1) (F true)) := by
  rw [h.win_residual_mean (onSelected (k+1) s c b F)]
  change average (pool (residual A a) B) _ = _
  unfold onSelected
  cases k with
  | zero => omega
  | succ j =>
    have ht := family_residual h.sideA a
    have nt := residual_ne h.topA h.nonempty.1
    have nr := residual_ne hc nt
    rw [average_heads ht h.sideB nt h.nonempty.2 hc h.topB,
        average_guard,average_guard]
    have left : Family s true (remaining (j+1+1) false) (residual (residual A a) c) :=
      family_residual ht c
    have right : Family (flipSide s) true (remaining (j+1+1) true) (residual B b) :=
      family_residual (flip_true h.sideB) b
    rw [guarded_visit hk false left h.sideB nr h.nonempty.2,
        guarded_visit hk true right (flip_false ht) (residual_ne h.topB h.nonempty.2) nt]
    push_cast
    ring

end Original

/-! Rank-indexed open prices and the induction through a guarded
or a directed node. In these definitions the argument w of a Price is
a future word of visits, whereas z : Order is a descending label order. -/

def gapRank (s : Side) (z : Order) (r : ℕ) := (left s (z.take r)).length

theorem gaps_eq (s : Side) (z : Order) (f : ℕ → ℝ) :
    gaps s f z = ∑ r ∈ range (z.length+1), f (gapRank s z r) := by
  induction z generalizing f with
  | nil => simp [gaps,gapRank,left]
  | cons x z ih =>
    rw [gaps,ih,List.length_cons,sum_range_succ' (fun r => f (gapRank s (x::z) r))
      (z.length+1),add_comm]
    cases hx : s x <;> simp [hx,gapRank,left]

private theorem length_pool {s : Side} {a b : ℕ} {A B : Finset Order}
    (ha : Family s true a A) (hb : Family s false b B) (z : Order) (hz : z ∈ pool A B) :
    z.length = a+b := by
  obtain ⟨hl,hr⟩ := (mem_pool ha hb _).mp hz
  rw [← (ha _ hl).2,← (hb _ hr).2]
  clear hl hr hz
  induction z with
  | nil => rfl
  | cons x z ih =>
    unfold left right at *
    cases hx : s x <;> simp [hx] <;> omega

private theorem sum_gap_average (s : Side) (T : Finset Order) (n : ℕ)
    (len : ∀ z ∈ T, z.length+1 = n) (f : ℕ → ℝ) :
    (∑ r ∈ range n, average T (fun z => f (gapRank s z r))) = average T (gaps s f) := by
  simp only [average,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro z hz
  rw [gaps_eq,len z hz]

def openD (s : Side) (T : Finset Order) (i : Bool) (F : Mark → ℕ → ℝ) : ℕ → ℝ
  | 0 => high (F (D i))
  | r+1 => average T (fun z => occupied (F U) (gapRank s z r))

def openE (s : Side) (T : Finset Order) (i : Bool) (F : Mark → ℕ → ℝ) : ℕ → ℝ
  | 0 | 1 => F (E i) 0 + 1 + bit i
  | r+2 => average T (fun z => under i (F (D false)) (gapRank s z r))

theorem openD_low {s : Side} {k : ℕ} {A B : Finset Order}
    (ha : Family s true k A) (hb : Family s false (k+1) B)
    (na : A.Nonempty) (nb : B.Nonempty) (i : Bool) (F : Mark → ℕ → ℝ) :
    low (2*(k+1)+1) (openD s (pool A B) i F) =
      eval (transitions (k+1) (D i) L) (pay (k+1) F) := by
  have len (z : Order) (hz : z ∈ pool A B) : z.length + 1 = 2*(k+1) := by
    rw [length_pool ha hb z hz]; omega
  rw [← ordinary_visit ha hb na nb, ordinaryLow,average_add (pool_ne ha hb na nb),low,
    sum_range_succ']
  simp only [occupied,Nat.succ_ne_zero,ite_false,ite_true]
  simp only [openD]
  rw [sum_gap_average s _ _ len (occupied (F U))]
  push_cast
  ring

theorem openE_low {s : Side} {k : ℕ} {A B : Finset Order} (hk : 0 < k) (i : Bool)
    (ha : Family s true (remaining (k+1) i) A)
    (hb : Family s false (if i then k else k+1) B)
    (na : A.Nonempty) (nb : B.Nonempty) (F : Mark → ℕ → ℝ) :
    low (2*(k+1)+1) (openE s (pool A B) i F) =
      eval (transitions (k+1) (E i) L) (pay (k+1) F) := by
  have len (z : Order) (hz : z ∈ pool A B) : z.length + 1 = 2*k+1 := by
    rw [length_pool ha hb z hz]; unfold remaining; split <;> omega
  rw [← guarded_visit hk i ha hb na nb,guardedLow,average_add (pool_ne ha hb na nb),low,
    show 2*(k+1)+1 = (2*k+1)+1+1 by omega,sum_range_succ',sum_range_succ']
  simp only [occupied,Nat.succ_ne_zero,ite_false,ite_true,openE]
  rw [sum_gap_average s _ _ len (under i (F (D false)))]
  push_cast
  ring

/-- The index r counts open keys above the insertion. The price V r w
omits the old root and includes the entire future suffix w. Only the
uppermost gap requires a correction when the root is present. -/
def Realizes (m : ℕ) (p : Price) (V : ℕ → Price) : Prop :=
  ∀ w, p (L::w) = low m (fun r => V r w) ∧ p (H::w) = high (fun r => V r w)

theorem Realizes.conditional {k : ℕ} {p : Price} {V : ℕ → Price}
    (h : Realizes (k+1) p V) (w : Guard.Word) :
    (∑ r ∈ range k, V (r+1) w) / k = (((k:ℝ)+1) * p (L::w) - p (H::w)) / k := by
  rw [(h w).1,(h w).2]
  simpa only [below,add_sub_cancel_right] using signed_fill k (fun r => V r w)

theorem Realizes.vacancy {k : ℕ} {p : Price} {V : ℕ → Price}
    (h : Realizes (k+1) p V) (w : Guard.Word) :
    (∑ r ∈ range (k+1), V r w) / ((k:ℝ)+1) = p (L::w) - 1 / ((k:ℝ)+1) := by
  rw [(h w).1,low,← show ((k+1:ℕ) : ℝ) = (k:ℝ)+1 by push_cast; rfl]
  rw [sum_range_succ',sum_range_succ',← sub_div]
  simp [occupied]
  ring

/-- Evaluate the continuation after passing a price on one fixed side. -/
def carry (m : ℕ) (i : Bool) (other : Price) (w : Guard.Word) (t : Mark)
    (p : Price) : ℝ :=
  if i then cost m w t other p else cost m w t p other

private theorem carry_form {m : ℕ} (hm : 1 < m) (i : Bool) (other : Price)
    (w : Guard.Word) (t : Mark) :
    ∃ (c : ℝ) (d : Law Guard.Word), mass d = 1 ∧
      ∀ p, carry m i other w t p = c + eval d p := by
  cases i with
  | false =>
    refine ⟨top m w t + eval (marginal m true w t) other, marginal m false w t,
      marginal_mass hm _ _ _, fun p => ?_⟩
    simp only [carry,Bool.false_eq_true,ite_false,separate]
    ring
  | true =>
    exact ⟨top m w t + eval (marginal m false w t) other, marginal m true w t,
      marginal_mass hm _ _ _, fun p => separate _ _ _ _ _⟩

def carried (m : ℕ) (i : Bool) (other : Price) (V : ℕ → Price)
    (w : Guard.Word) (t : Mark) (r : ℕ) := carry m i other w t (V r)

private theorem eval_rank_sum (d : Law Guard.Word) (n : ℕ) (V : ℕ → Price) :
    eval d (fun v => ∑ r ∈ range n, V r v) = ∑ r ∈ range n, eval d (V r) := by
  induction n with
  | zero => simp [eval_const]
  | succ n ih =>
    simp only [sum_range_succ,eval_add,ih]

private theorem eval_div (d : Law Guard.Word) (c : ℝ) (p : Price) :
    eval d (fun v => p v / c) = eval d p / c := by
  induction d with
  | nil => simp
  | cons a d ih =>
    rcases a with ⟨r,v⟩
    rw [eval_cons,eval_cons,ih]
    ring

theorem Realizes.carry {m : ℕ} {p : Price} {V : ℕ → Price} (h : Realizes m p V)
    (hm : 1 < m) (i : Bool) (other : Price) (w : Guard.Word) (t : Mark) :
    Local.carry m i other w t (fun u => p (L::u)) = low m (carried m i other V w t) ∧
    Local.carry m i other w t (fun u => p (H::u)) = high (carried m i other V w t) := by
  obtain ⟨c,d,hd,e⟩ := carry_form hm i other w t
  constructor
  · have eq (r : ℕ) :
        occupied (carried m i other V w t) r =
          c + eval d (fun v => occupied (fun r => V r v) r) := by
      by_cases hr : r = 0
      · simp only [occupied,hr,ite_true,carried,e,eval_add,eval_const,hd]
        ring
      · simp only [occupied,ite_eq_right hr,carried,e]
    simp only [e,(fun u => (h u).1),low,eq,eval_div,eval_rank_sum,sum_add_distrib,
      sum_const,nsmul_eq_mul,card_range]
    have h₀ : (m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    rw [add_div,mul_div_cancel_left₀ _ h₀]
  · simp only [e,(fun u => (h u).2),high,eval_add,eval_const,hd,carried]
    ring

/-- These two one-letter identities transport the arbitrary suffix
through the selected child. They use only that child's open law. -/
theorem Realizes.directed_price {m : ℕ} {p : Price} {V : ℕ → Price} (h : Realizes m p V)
    (hm : 1 < m) (i : Bool) (other : Price) (w : Guard.Word) (a : Letter) :
    Local.carry m i other (a::w) (D i) p =
      eval (transitions m (D i) a) (pay m (carried m i other V w)) := by
  have e := fun t => h.carry hm i other w t
  cases i <;> simp only [Local.carry,ite_true,Bool.false_eq_true,ite_false] at e ⊢
  all_goals rw [cost]
  all_goals simp only [transitions,ordinary,eval_cons,eval_nil,Step.emit,pay,
    ite_true,Bool.false_eq_true,ite_false,show (true = false) = False by decide,
    (fun t => (e t).1),(fun t => (e t).2)]

theorem Realizes.guarded_price {m : ℕ} {p : Price} {V : ℕ → Price} (h : Realizes m p V)
    (hm : 1 < m) (i : Bool) (other : Price) (w : Guard.Word) (a : Letter) :
    Local.carry m i other (a::w) (E i) p =
      eval (transitions m (E i) a) (pay m (carried m i other V w)) := by
  have e := fun t => h.carry hm i other w t
  cases i <;> simp only [Local.carry,ite_true,Bool.false_eq_true,ite_false] at e ⊢
  all_goals rw [cost]
  all_goals cases a <;> simp only [transitions,eval_cons,eval_nil,Step.emit,pay,
    ite_true,Bool.false_eq_true,ite_false,show (true = false) = False by decide,(fun t => (e t).1),(fun t => (e t).2)]

/-- A directed parent again has an open law. The other child is arbitrary. -/
theorem Realizes.directed {s : Side} {k : ℕ} {A B : Finset Order}
    {p : Price} {V : ℕ → Price} (h : Realizes (k+1) p V) (hk : 0 < k)
    (ha : Family s true k A) (hb : Family s false (k+1) B)
    (na : A.Nonempty) (nb : B.Nonempty) (i : Bool) (other : Price) :
    Realizes (2*(k+1)+1) (fun w => Local.carry (k+1) i other w (D i) p)
      (fun r w => openD s (pool A B) i (carried (k+1) i other V w) r) := by
  intro w
  dsimp only
  rw [h.directed_price (by omega) i other w L,h.directed_price (by omega) i other w H]
  refine ⟨(openD_low ha hb na nb i _).symm,?_⟩
  rw [← ordinary_high]
  rfl

/-- A guarded parent also has an open law, with both uppermost vacancy
slots using exactly the same continuation. -/
theorem Realizes.guarded {s : Side} {k : ℕ} {A B : Finset Order}
    {p : Price} {V : ℕ → Price} (h : Realizes (k+1) p V) (hk : 0 < k) (i : Bool)
    (ha : Family s true (remaining (k+1) i) A)
    (hb : Family s false (if i then k else k+1) B)
    (na : A.Nonempty) (nb : B.Nonempty) (other : Price) :
    Realizes (2*(k+1)+1) (fun w => Local.carry (k+1) i other w (E i) p)
      (fun r w => openE s (pool A B) i (carried (k+1) i other V w) r) := by
  intro w
  dsimp only
  rw [h.guarded_price (by omega) i other w L,h.guarded_price (by omega) i other w H]
  refine ⟨(openE_low hk i ha hb na nb _).symm,?_⟩
  rw [← guarded_high, high,openE]
  ring

/-! The change of price on the actual conditional sample. -/

section Change

variable {N : ℕ} {p : Prog} {H : List Obs} {s : Side}
    {A B : Finset Order} {k a b c : ℕ}
    (h : Split N p H s A B (k+1) (k+1) a b)
    (hc : Top (residual A a) c)
    (hk : 0 < k)
    {f g : Price} {V W : ℕ → Price} (hf : Realizes (k+1) f V) (hg : Realizes (k+1) g W)

include h hc hk hf hg

/-- Direct pricing of the low case, or formation with the common
vacancy discount cancelled. The conditional average is over the
original rank assignments reaching the observed left win. -/
theorem change_low (w : Guard.Word) :
    let left := carried (k+1) false g V w
    let right := carried (k+1) true f W w
    1 - (∑ σ ∈ wins N p H a b, onOrdinary (k+1) s false left (word σ).tail) /
          (wins N p H a b).card +
        (∑ σ ∈ wins N p H a b, onSelected (k+1) s c b
          (fun i => if i then right else left) (word σ).tail) /
          (wins N p H a b).card =
    change (k+1) (L::w) f g := by
  dsimp only
  rw [control_conditional h,guarded_conditional h hc hk]
  simp only [Bool.false_eq_true,ite_false,ite_true]
  rw [← hf.directed_price (by omega) false g w L,
      ← hf.guarded_price (by omega) false g w L,
      ← hg.guarded_price (by omega) true f w L]
  simp only [carry,ite_true,Bool.false_eq_true,ite_false,change,Regroup.guardDelta]
  push_cast
  ring

/-- On a high first visit the incoming key beats the whole block.
Only the guard orientation is random at this layer. -/
theorem change_high (w : Guard.Word) :
    let left := carried (k+1) false g V w
    let right := carried (k+1) true f W w
    1 - (high (left (D false)) + 1) +
        (∑ σ ∈ wins N p H a b,
          if (word σ).tail.idxOf c ≤ (word σ).tail.idxOf b then
            left (E false) 0 + 2 + bit false else right (E true) 0 + 2 + bit true) /
          (wins N p H a b).card =
    change (k+1) (Letter.H::w) f g := by
  dsimp only
  have hm : 1 < k+1 := by omega
  let X := carried (k+1) false g V w (E false) 0 + 2 + bit false
  let Y := carried (k+1) true f W w (E true) 0 + 2 + bit true
  have e : (∑ σ ∈ wins N p H a b,
        if (word σ).tail.idxOf c ≤ (word σ).tail.idxOf b then X else Y) /
        (wins N p H a b).card = (k:ℝ)/(2*k+1)*X + ((k:ℝ)+1)/(2*k+1)*Y := by
    have step (σ : Ranks N) :
        (if (word σ).tail.idxOf c ≤ (word σ).tail.idxOf b then X else Y) =
        (if (word σ).tail.idxOf c ≤ (word σ).tail.idxOf b then (1:ℝ) else 0) * (X-Y) + Y := by
      split <;> ring
    have hn : ((wins N p H a b).card:ℝ) ≠ 0 := by
      exact_mod_cast (card_pos.mpr h.winning_nonempty).ne'
    simp only [step,sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul]
    rw [add_div,mul_div_cancel_left₀ _ hn,mul_div_right_comm,(guard_choice h hc).2]
    field_simp
    ring
  unfold X Y at e
  rw [e,ordinary_high (k+1) false (carried (k+1) false g V w),
      guarded_high (k+1) false (carried (k+1) false g V w),
      guarded_high (k+1) true (carried (k+1) true f W w),
      ← hf.directed_price hm false g w Letter.H,
      ← hf.guarded_price hm false g w Letter.H,
      ← hg.guarded_price hm true f w Letter.H]
  simp only [carry,ite_true,Bool.false_eq_true,ite_false,change,Regroup.guardDelta]
  push_cast
  ring

end Change

/-! At the base of the open-law induction, a directed block needs no
open law for its own child. Once the incoming key loses to the known
second key, its projection into that child has the ordinary low law.
The positive indices of this coarser table all use this conditional
mean. Only the split between zero and positive indices is needed. -/

def directedBase (m : ℕ) (i : Bool) (p other : Price) (r : ℕ) (w : Guard.Word) : ℝ :=
  if r = 0 then carry m i other w (D i) (fun v => p (H::v))
  else carry m i other w U (fun v => p (L::v))

theorem directed_base (m : ℕ) (i : Bool) (p other : Price) :
    Realizes (2*m+1) (fun w => carry m i other w (D i) p)
      (directedBase m i p other) := by
  intro w
  dsimp only
  rw [low,sum_range_succ']
  cases i <;> simp only [directedBase,carry,occupied,high,ite_true,ite_false,
    Bool.false_eq_true,Nat.succ_ne_zero,sum_const,nsmul_eq_mul,card_range]
  all_goals
    simp only [cost,transitions,ordinary,highProb,eval_cons,eval_nil,Step.emit,ite_true,
      Bool.false_eq_true,show (true = false) = False by decide,ite_false]
    push_cast
    constructor <;> field_simp <;> ring

/-- The fresh key really does realize each insertion position exactly
once among interleavings with a singleton. This version scores the
actual number of open-side elements preceding x in the extended order. -/
theorem singleton_gaps (x : ℕ) (s : Side) (z : Order) (hx : x ∉ z) (f : ℕ → ℝ) :
    ∑ w ∈ weaves [x] z, f (gapRank s w (w.idxOf x)) = gaps s f z := by
  induction z generalizing f with
  | nil => simp [weaves,gapRank,gaps,left]
  | cons y z ih =>
    rw [List.mem_cons,not_or] at hx
    obtain ⟨hne,hn⟩ := hx
    have dis : Disjoint ((weaves [] (y::z)).image (x::·))
        ((weaves [x] z).image (y::·)) := by
      rw [disjoint_left]
      intro w hw hv
      obtain ⟨_,_,rfl⟩ := mem_image.mp hw
      obtain ⟨_,_,e⟩ := mem_image.mp hv
      exact hne (List.cons.inj e.symm).1
    rw [weaves,sum_union dis,sum_image (cons_injective _).injOn,
      sum_image (cons_injective _).injOn,weaves,sum_singleton,gaps,← ih hn]
    simp only [List.idxOf_cons_self,List.idxOf_cons_ne _ (Ne.symm hne)]
    cases hy : s y <;> simp [gapRank,left,hy]

/-- Read the largest label. When the incoming key is not first, the
caller continues with the remaining word. -/
def firstSlot (x : ℕ) (win : ℝ) (rest : Order → ℝ) : Order → ℝ
  | [] => 0
  | y::w => if y = x then win else rest w

private theorem insert_head (x y : ℕ) (z : Order) (h : x ≠ y) (win : ℝ) (rest : Order → ℝ) :
    ∑ w ∈ weaves [x] (y::z), firstSlot x win rest w =
      win + ∑ w ∈ weaves [x] z, rest w := by
  have dis : Disjoint ((weaves [] (y::z)).image (x::·))
      ((weaves [x] z).image (y::·)) := by
    rw [disjoint_left]
    intro w hw hv
    obtain ⟨_,_,rfl⟩ := mem_image.mp hw
    obtain ⟨_,_,e⟩ := mem_image.mp hv
    exact h (List.cons.inj e.symm).1
  rw [weaves,sum_union dis,sum_image (cons_injective _).injOn,
      sum_image (cons_injective _).injOn,weaves,sum_singleton]
  simp [firstSlot,h.symm]

private theorem singleton_card (x : ℕ) (z : Order) (h : x ∉ z) :
    (weaves [x] z).card = z.length + 1 := by
  let pick := fun i : ℕ => decide (i = x)
  have ha : Pure pick true [x] := by simp [Shuffle.Pure,pick]
  have hb : Pure pick false z := by
    intro i hi
    simp only [pick,decide_eq_false_iff_not]
    exact fun e => h (e ▸ hi)
  rw [card_weaves ha hb]
  simp [add_comm]

/-- Input order before insertion is guard, larger old maximum, residual
shuffle. A gain at each of the first two tests has a different price.
After two losses the remaining rank is its rank in the open projection. -/
def guardScore (x : ℕ) (s : Side) (i : Bool) (F : Mark → ℕ → ℝ) : Order → ℝ :=
  firstSlot x (F (E i) 0 + 2 + bit i)
    (firstSlot x (F (E i) 0 + 1 + bit i)
      (fun w => under i (F (D false)) (gapRank s w (w.idxOf x))))

theorem guard_shuffle (m x guard larger : ℕ) (z : Order)
    (hx : x ∉ guard :: larger :: z) (len : z.length+2 = 2*m)
    (s : Side) (i : Bool) (F : Mark → ℕ → ℝ) :
    average (weaves [x] (guard :: larger :: z)) (guardScore x s i F) =
    onGuard m s i F z := by
  rw [average,singleton_card x _ hx]
  simp only [List.mem_cons,not_or] at hx
  rw [guardScore,insert_head x guard _ hx.1,insert_head x larger _ hx.2.1,
      singleton_gaps x s z hx.2.2,List.length_cons,List.length_cons,len,onGuard]
  push_cast
  ring

/-- At a directed node there is only one old maximum before the
residual shuffle. -/
def ordinaryScore (x : ℕ) (s : Side) (i : Bool) (F : Mark → ℕ → ℝ) : Order → ℝ :=
  firstSlot x (high (F (D i)) + 1)
    (fun w => occupied (F U) (gapRank s w (w.idxOf x)))

theorem ordinary_shuffle (m x larger : ℕ) (z : Order)
    (hx : x ∉ larger :: z) (len : z.length+1 = 2*m)
    (s : Side) (i : Bool) (F : Mark → ℕ → ℝ) :
    average (weaves [x] (larger :: z)) (ordinaryScore x s i F) =
    onOrdinary m s i F z := by
  rw [average,singleton_card x _ hx]
  simp only [List.mem_cons,not_or] at hx
  rw [ordinaryScore,insert_head x larger _ hx.1,singleton_gaps x s z hx.2,
    List.length_cons,len,onOrdinary]
  push_cast
  rfl

/-- Closure of the open law at the actual residual pools. Starting
with directed children via directed_base, this form iterates without
additional probability parameters. Both guard orientations are covered. -/
theorem parent_open {N : ℕ} {p : Prog} {H : List Obs} {s : Side}
    {A B : Finset Order} {k a b c : ℕ}
    (h : Split N p H s A B (k+1) (k+1) a b)
    (hc : Top (residual A a) c) (hk : 0 < k)
    {f g : Price} {V W : ℕ → Price} (hf : Realizes (k+1) f V) (hg : Realizes (k+1) g W)
    (t : Mark) (ht : t = D false ∨ t = E false ∨ t = E true) :
    ∃ Z : ℕ → Price, Realizes (2*(k+1)+1) (fun w => cost (k+1) w t f g) Z := by
  have ha := family_residual h.sideA a
  have na := residual_ne h.topA h.nonempty.1
  rcases ht with rfl | rfl | rfl
  · exact ⟨_,hf.directed hk ha h.sideB na h.nonempty.2 false g⟩
  · cases k with
    | zero => omega
    | succ j =>
      have hr : Family s true (remaining (j+1+1) false) (residual (residual A a) c) :=
        family_residual ha c
      exact ⟨_,hf.guarded hk false hr h.sideB (residual_ne hc na) h.nonempty.2 g⟩
  · have hr : Family (flipSide s) true (remaining (k+1) true) (residual B b) :=
      family_residual (flip_true h.sideB) b
    exact ⟨_,hg.guarded hk true hr (flip_false ha) (residual_ne h.topB h.nonempty.2) na f⟩

/-- Select which physical group is open using the comparison of c and b
in the old order. The fresh label x has not been inserted at that point. -/
def chosenScore (x : ℕ) (s : Side) (c b : ℕ) (F G : Mark → ℕ → ℝ)
    (z : Order) : Order → ℝ :=
  if z.tail.idxOf c ≤ z.tail.idxOf b then guardScore x s false F
  else guardScore x (flipSide s) true G

/-- Direct shuffle version of the comparison formula. The extra label N
is inserted into the original descending order in every possible way.
The conditional sample includes the observed left win and any allowed
internal transcript. Both prices are evaluated on the very same orders. -/
theorem change_by_insertion {N : ℕ} {p : Prog} {H : List Obs} {s : Side}
    {A B : Finset Order} {k a b c : ℕ}
    (h : Split N p H s A B (k+1) (k+1) a b)
    (hc : Top (residual A a) c) (hk : 0 < k)
    {f g : Price} {V W : ℕ → Price} (hf : Realizes (k+1) f V) (hg : Realizes (k+1) g W)
    (w : Guard.Word) :
    let F := carried (k+1) false g V w
    let G := carried (k+1) true f W w
    1 + (∑ σ ∈ wins N p H a b,
      average (weaves [N] (word σ)) (fun t =>
        chosenScore N s c b F G (word σ) t - ordinaryScore N s false F t)) /
        (wins N p H a b).card = change (k+1) (L::w) f g := by
  let F := carried (k+1) false g V w
  let G := carried (k+1) true f W w
  have point (σ : Ranks N) (hσ : σ ∈ wins N p H a b) :
      average (weaves [N] (word σ)) (fun t =>
        chosenScore N s c b F G (word σ) t - ordinaryScore N s false F t) =
      onSelected (k+1) s c b (fun i => if i then G else F) (word σ).tail -
      onOrdinary (k+1) s false F (word σ).tail := by
    have hx : N ∉ word σ := by rw [(word_perm σ).mem_iff]; simp
    have hw := mem_image_of_mem word hσ
    rw [h.orders] at hw
    have len := length_pool h.sideA h.sideB _ (mem_filter.mp hw).1
    cases hz : word σ with
    | nil => simp [hz] at len
    | cons d z =>
      cases z with
      | nil => simp [hz] at len; omega
      | cons e z =>
        rw [hz] at hx len
        simp only [List.length_cons] at len
        have sub (T : Finset Order) (q r : Order → ℝ) :
            average T (fun t => q t - r t) = average T q - average T r := by
          rw [average,average,average,sum_sub_distrib,sub_div]
        rw [sub,ordinary_shuffle (k+1) N d _ hx (by rw [List.length_cons]; omega)]
        by_cases he : (d::e::z).tail.idxOf c ≤ (d::e::z).tail.idxOf b <;>
          simp only [chosenScore,onSelected,he,ite_true,Bool.false_eq_true,ite_false] <;>
          rw [guard_shuffle (k+1) N d e _ hx (by omega)] <;> rfl
  have total := sum_congr rfl point
  rw [sum_sub_distrib] at total
  dsimp only
  rw [total,sub_div,← change_low h hc hk hf hg w]
  dsimp only [F,G]
  ring

end
end HeapBounds.Guard.Local
#print axioms HeapBounds.Guard.Local.gaps_weaves
#print axioms HeapBounds.Guard.Local.guard_choice
#print axioms HeapBounds.Guard.Local.undirected_visit
#print axioms HeapBounds.Guard.Local.guard_events
#print axioms HeapBounds.Guard.Local.directed_base
#print axioms HeapBounds.Guard.Local.Realizes.conditional
#print axioms HeapBounds.Guard.Local.Realizes.vacancy
#print axioms HeapBounds.Guard.Local.change_low
#print axioms HeapBounds.Guard.Local.change_high
#print axioms HeapBounds.Guard.Local.guard_shuffle
#print axioms HeapBounds.Guard.Local.ordinary_shuffle
#print axioms HeapBounds.Guard.Local.parent_open
#print axioms HeapBounds.Guard.Local.change_by_insertion
