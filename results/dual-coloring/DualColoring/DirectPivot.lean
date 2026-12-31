import DualColoring.DirectChange

/-!
# The pivot polynomial

After i inverse steps the i-th coefficient of the transformed label is
monic of degree i. The earlier i labels are its roots. Horner elimination
proves the pivot formula without determinant identities.
-/
namespace DualColoring.Direct
open Lean.Grind Lean.Grind.Semiring Lean.Grind.CommSemiring
open Square Projection Substitution Convolution Circuit

variable {F : Type} [Field F] (ct : ∀ x : F, x + x = 0)
    (t : Nat)

include ct in
theorem sum_ne {a b : F} (h : a ≠ b) : a+b ≠ 0 :=
  fun e => h ((field_laws ct).add_cancel a b b (e.trans (ct b).symm))

def factors : List F → F → F
  | [], _ => 1
  | a :: p, x => (a+x) * factors p x

include ct in
theorem factors_ne {p : List F} {x : F} (hx : x ∉ p) :
    factors p x ≠ 0 := by
  induction p with
  | nil => exact Ne.symm Field.zero_ne_one
  | cons a p ih =>
    have ne : a ≠ x := fun h => hx (by simp [h])
    have hn : x ∉ p := fun h => hx (by simp [h])
    exact fun h => (Field.of_mul_eq_zero h).elim (sum_ne ct ne) (ih hn)

theorem tri_last (a c : F) (l : List F) :
    ∃ q : List F, q.length = l.length ∧ tri a (l ++ [c]) = q ++ [c] := by
  induction l with
  | nil => exact ⟨[], rfl, by simp [tri, form, mul_zero, add_zero]⟩
  | cons x l ih =>
    obtain ⟨q,hq,e⟩ := ih
    exact ⟨form (x :: (l ++ [c])) a :: q, by simp [hq], by rw [List.cons_append, tri, e]; rfl⟩

include ct in
theorem monic_factors {p l : List F} (nd : p.Nodup) (len : l.length = p.length)
    (roots : ∀ a ∈ p, form (l ++ [1]) a = 0) (x : F) :
    form (l ++ [1]) x = factors p x := by
  induction p generalizing l with
  | nil =>
    have he : l = [] := List.eq_nil_of_length_eq_zero len
    simp [he, form, factors, mul_zero, add_zero]
  | cons a p ih =>
    obtain ⟨ne,hd⟩ := List.nodup_cons.mp nd
    cases l with
    | nil => simp at len
    | cons u l =>
      have ha := roots a (by simp)
      rw [List.cons_append] at ha ⊢
      obtain ⟨q,hq,he⟩ := tri_last a 1 l
      have step (y : F) : form (u :: (l ++ [1])) y = (a+y) * form (q ++ [1]) y := by
        rw [eliminate ct u a y, ha, he, add_comm, add_zero]
      have rest (y : F) (hy : y ∈ p) : form (q ++ [1]) y = 0 := by
        have h := roots y (by simp [hy])
        rw [List.cons_append, step] at h
        exact (Field.of_mul_eq_zero h).resolve_left (sum_ne ct (fun e => ne (e ▸ hy)))
      rw [step, ih hd (hq.trans (Nat.succ.inj len)) rest, factors]

theorem form_append_zero (l tail : List F) (a : F)
    (hz : ∀ x ∈ tail, x = 0) :
    form (l ++ tail) a = form l a := by
  induction l with
  | nil =>
    rw [List.nil_append, form]
    induction tail with
    | nil => rfl
    | cons x xs ih => rw [form, hz x (by simp), ih (fun y h => hz y (by simp [h])),
                            mul_zero, add_zero]
  | cons x l ih => rw [List.cons_append, form, form, ih]

theorem truncate {l : List F} (i : Nat) (hi : i < l.length) (unit : l[i] = 1)
    (hz : ∀ j, ∀ h : j < l.length, i < j → l[j] = 0) (a : F) :
    form l a = form (l.take i ++ [1]) a := by
  have e : l = (l.take i ++ [1]) ++ l.drop (i+1) := by
    have h := List.take_append_drop (i+1) l
    rw [List.take_add_one, List.getElem?_eq_getElem hi, unit] at h
    exact h.symm
  conv => lhs; rw [e]
  apply form_append_zero
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
  rw [List.getElem_drop]
  exact hz _ _ (by omega)


abbrev L (a : F) := form (model ct t).e ((model ct t).emb a)
abbrev Target (a : F) (h : Algebra ct t) := L ct t a * h

theorem target_square (a : F) (h : Algebra ct t) :
    Target ct t a h * Target ct t a h = 0 := by
  have he : L ct t a * L ct t a = 0 :=
    form_square (model ct t).ct (model ct t).sq _
  calc
    _ = L ct t a * L ct t a * (h*h) := by unfold Target; grind
    _ = 0 := by rw [he, zero_mul]

variable {R : Algebra ct t → Algebra ct t}
    (hR : IsEndo (scalars (model ct t)) R)

include hR in
theorem linear_form {i : Nat} (hi : i < t) (a : F) (xs : List (Algebra ct t)) :
    linear ct t i (R (form xs ((model ct t).emb a))) =
      form (xs.map (fun e => linear ct t i (R e))) a := by
  induction xs with
  | nil => rw [form, hR.zero, linear, coeff_zero]; rfl
  | cons x xs ih =>
    rw [form, hR.add, hR.mul, hR.fixed _ ⟨a,rfl⟩, List.map_cons, form]
    rw [linear, coeff_add]
    change linear ct t i (R x) +
      linear ct t i ((model ct t).emb a * R (form xs ((model ct t).emb a))) = _
    have he : linear ct t i ((model ct t).emb a) = 0 :=
      coeff_scalar ct t _ _ (single_mask t hi)
    rw [linear_mul ct t hi, he, constant_scalar, zero_mul, add_zero, ih]

include hR in
theorem linear_target {i : Nat} (hi : i < t) (a : F) {h : Algebra ct t} (hh : h*h=1) :
    linear ct t i (R (Target ct t a h)) =
      form ((model ct t).e.map (fun e => linear ct t i (R e))) a := by
  have hz : R (L ct t a) * R (L ct t a) = 0 := by
    rw [← hR.mul, L, form_square (model ct t).ct (model ct t).sq _, hR.zero]
  rw [Target, hR.mul, linear_mul ct t hi, constant_one ct t (hR.square_one hh),
    constant_zero ct t hz, zero_mul, mul_one, add_comm, add_zero]
  exact linear_form ct t hR hi a _

/-- The earlier targets already occupy their own generators, and the
remaining generators are fixed. No hypothesis on any edge weights enters. -/
structure Prefix (p : List F) (R : Algebra ct t → Algebra ct t) : Prop where
  hom : IsEndo (scalars (model ct t)) R
  future : ∀ j, p.length ≤ j → R (variableAt ct t j) = variableAt ct t j
  past : ∀ a ∈ p, ∃ j < p.length, ∃ h : Algebra ct t,
    h*h=1 ∧ R (Target ct t a h) = variableAt ct t j

theorem pivot {p : List F} (hp : Prefix ct t p R) (nd : p.Nodup)
    (hi : p.length < t) (a : F) {h : Algebra ct t} (hh : h*h=1) :
    linear ct t p.length (R (Target ct t a h)) = factors p a := by
  let i := p.length
  let q := (model ct t).e.map (fun e => linear ct t i (R e))
  have hq : q.length = t := by rw [List.length_map, (tower ct t).rank]
  have bit (j : Nat) (hj : j < q.length) (lo : i ≤ j) :
      q[j] = if i=j then 1 else 0 := by
    have hj' : j < (model ct t).e.length := by simpa [q] using hj
    have eg : variableAt ct t j = (model ct t).e[j] := by
      rw [variableAt, gen, List.getElem?_eq_getElem hj']; rfl
    unfold q
    rw [List.getElem_map, ← eg, hp.future _ lo, linear_var ct t hi (by omega)]
  have il : i < q.length := by omega
  have used (b : F) :
      form q b = form (q.take i ++ [1]) b :=
    truncate i il (by rw [bit _ il (Nat.le_refl _), ite_eq_left rfl])
      (fun j hj h => by rw [bit _ hj (by omega), ite_eq_right (Nat.ne_of_lt h)]) b
  rw [linear_target ct t hp.hom hi a hh, used]
  apply monic_factors ct nd (by rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt il)])
  intro b hb
  obtain ⟨j,hj,h',hs,he⟩ := hp.past b hb
  rw [← used, ← linear_target ct t hp.hom hi b hs, he,
    linear_var ct t hi (by omega), ite_eq_right (Nat.ne_of_gt hj)]

end DualColoring.Direct
