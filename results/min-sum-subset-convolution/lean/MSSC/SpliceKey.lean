import MSSC.SpliceRetry

/-! Numeric names for splits, stable under closing cells. The short name
is just the field mask. The longer name records the order, both quota
layers and the checked parts, including the order of their positions. -/
namespace MSSC.RAM.Flow.SpliceK
open Covering Covering.Bundle Mixed Cells

variable {n : Nat} {R : Cut n → Int}

def fieldTag (p : Part n) := (mask p.field).val

theorem fieldTag_eq (p q : Part n) : fieldTag p = fieldTag q ↔ p.field = q.field := by
  unfold fieldTag
  constructor
  · intro eq
    funext i
    rw [← mask_bit p.field i, ← mask_bit q.field i, eq]
  · intro eq
    rw [eq]

theorem fieldTag_lt (p : Part n) : fieldTag p < 2^n := (mask p.field).isLt

def observable (p : Part n) := (p.plan.order, p.plan.tp, p.plan.jp, p.plan.checks)

namespace Tag

/-- Store a natural in the number of trailing zeros before an odd word. -/
private def digit (a b : Nat) := 2^a*(2*b+1)

private theorem digit_eq {a b c d : Nat} (eq : digit a b = digit c d) : a = c ∧ b = d := by
  unfold digit at eq
  induction a generalizing c with
  | zero =>
    cases c with
    | zero => simp at eq; omega
    | succ c => rw [Nat.pow_zero,Nat.one_mul,Nat.pow_succ',Nat.mul_assoc] at eq; omega
  | succ a ih =>
    cases c with
    | zero => rw [Nat.pow_zero,Nat.one_mul,Nat.pow_succ',Nat.mul_assoc] at eq; omega
    | succ c =>
      rw [Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc 2 (2^c)] at eq
      obtain ⟨rfl,rfl⟩ := ih (Nat.mul_left_cancel (by decide : 0 < 2) eq)
      exact ⟨rfl,rfl⟩

/-- Every list carries its end marker, so the next list starts unambiguously. -/
private def words : List Nat → Nat → Nat
  | [], tail => 2*tail
  | a::as, tail => 2*digit a (words as tail)+1

private theorem words_eq {xs ys : List Nat} {u v : Nat} (eq : words xs u = words ys v) :
    xs = ys ∧ u = v := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp only [words] at eq <;> constructor <;> first | rfl | omega
  | cons x xs ih =>
    cases ys with
    | nil => simp only [words] at eq; omega
    | cons y ys =>
      simp only [words] at eq
      obtain ⟨rfl,h⟩ := digit_eq
        (show digit x (words xs u) = digit y (words ys v) by omega)
      obtain ⟨rfl,rfl⟩ := ih h
      exact ⟨rfl,rfl⟩

private def parts : List (Quota.Part n) → Nat → Nat
  | [], tail => 2*tail
  | p::ps, tail => 2*digit p.quota (words (p.positions.map Fin.val) (parts ps tail))+1

private theorem parts_eq {xs ys : List (Quota.Part n)} {u v : Nat}
    (eq : parts xs u = parts ys v) : xs = ys ∧ u = v := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp only [parts] at eq <;> constructor <;> first | rfl | omega
  | cons x xs ih =>
    cases ys with
    | nil => simp only [parts] at eq; omega
    | cons y ys =>
      simp only [parts] at eq
      obtain ⟨quota,h⟩ := digit_eq
        (show digit x.quota (words (x.positions.map Fin.val) (parts xs u)) =
          digit y.quota (words (y.positions.map Fin.val) (parts ys v)) by omega)
      obtain ⟨pos,h⟩ := words_eq h
      have positions := (List.map_inj_right (fun _ _ h => Fin.ext h)).mp pos
      have xy : x = y := by cases x; cases y; simp_all
      exact ⟨by rw [xy,(ih h).1],(ih h).2⟩

def layout (p : Part n) :=
  words p.plan.order (parts p.plan.tp (parts p.plan.jp (parts p.plan.checks 0)))

theorem layout_eq (p q : Part n) : layout p = layout q ↔ observable p = observable q := by
  simp only [observable,Prod.mk.injEq]
  constructor
  · intro eq
    obtain ⟨order,h⟩ := words_eq eq
    obtain ⟨tp,h⟩ := parts_eq h
    obtain ⟨jp,h⟩ := parts_eq h
    exact ⟨order,tp,jp,(parts_eq h).1⟩
  · rintro ⟨order,tp,jp,checks⟩
    rw [layout,layout,order,tp,jp,checks]

end Tag

def tag (p : Part n) := fieldTag p + 2^n*Tag.layout p

theorem tag_eq (p q : Part n) :
    tag p = tag q ↔ p.field = q.field ∧ observable p = observable q := by
  rw [← fieldTag_eq, ← Tag.layout_eq,tag,tag]
  constructor
  · intro eq
    have m := congrArg (fun t => t % 2^n) eq
    have d := congrArg (fun t => t / 2^n) eq
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (fieldTag_lt _)] at m
    simp only [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt (fieldTag_lt _),Nat.zero_add] at d
    exact ⟨m,d⟩
  · rintro ⟨a,b⟩
    rw [a,b]

theorem fieldTag_nodup_iff (ps : List (Part n)) :
    (ps.map fieldTag).Nodup ↔ ps.Pairwise (fun p q => p.field ≠ q.field) := by
  simp only [List.Nodup,List.pairwise_map,Ne,fieldTag_eq]

theorem tag_nodup_iff (ps : List (Part n)) :
    (ps.map tag).Nodup ↔
      ps.Pairwise (fun p q => p.field ≠ q.field ∨ observable p ≠ observable q) := by
  rw [List.Nodup,List.pairwise_map]
  constructor
  · intro h
    apply h.imp
    intro p q ne
    by_cases eq : fieldTag p = fieldTag q
    · exact Or.inr fun obs => ne ((tag_eq p q).mpr ⟨(fieldTag_eq p q).mp eq,obs⟩)
    · exact Or.inl fun same => eq ((fieldTag_eq p q).mpr same)
  · intro h
    apply h.imp
    intro p q diff eq
    obtain ⟨fields,obs⟩ := (tag_eq p q).mp eq
    exact diff.elim (fun ne => ne fields) (fun ne => ne obs)

theorem tag_of_fieldTag {ps : List (Part n)} (h : (ps.map fieldTag).Nodup) :
    (ps.map tag).Nodup :=
  (tag_nodup_iff ps).mpr (((fieldTag_nodup_iff ps).mp h).imp fun ne => Or.inl ne)

theorem separated_of_tag {ps : List (Part n)} (h : (ps.map tag).Nodup) : Separated ps := by
  rw [Separated,List.Nodup,List.pairwise_map]
  apply (List.pairwise_map.mp h).imp
  intro p q ne eq
  simp only [staticPart,Prod.mk.injEq] at eq
  apply ne
  apply (tag_eq p q).mpr
  exact ⟨eq.2.1, by unfold observable; rw [eq.1]⟩

theorem fieldTag_updated (t : Trial R) (p : Part n) :
    fieldTag (updatedPart t p) = fieldTag p := rfl

theorem tag_updated (t : Trial R) (p : Part n) :
    tag (updatedPart t p) = tag p := rfl

theorem fieldTag_remaining (ps : List (Part n)) (ts : List (Trial R)) :
    (Bundle.remaining ps ts).map fieldTag = ps.map fieldTag := by
  induction ts generalizing ps with
  | nil => rfl
  | cons t ts ih => rw [Bundle.remaining,List.foldl_cons,← Bundle.remaining,ih,List.map_map]; rfl

theorem tag_remaining (ps : List (Part n)) (ts : List (Trial R)) :
    (Bundle.remaining ps ts).map tag = ps.map tag := by
  induction ts generalizing ps with
  | nil => rfl
  | cons t ts ih => rw [Bundle.remaining,List.foldl_cons,← Bundle.remaining,ih,List.map_map]; rfl


open LetterK PanelK PanelK.Design

/-- Distinct split words give distinct global fields whenever the local
alphabet uses a different field for each letter. -/
theorem series_fieldTag {s r m K w i quota : Nat} {L : Spec s r}
    {U : Design n m (m/K+1) w L} {p : Part n} {S : U.Split p i} (Y : Series S quota)
    (letters : ∀ a b, L.field a = L.field b → a = b)
    (distinct : (Y.parts.map Y.pick).Nodup) : (Y.parts.map fieldTag).Nodup := by
  rw [fieldTag_nodup_iff]
  apply (List.pairwise_map.mp distinct).imp_of_mem
  intro p q hp hq ne eq
  obtain ⟨P,_,pickP,_,_⟩ := Y.shared p hp
  obtain ⟨Q,_,pickQ,_,_⟩ := Y.shared q hq
  apply ne
  rw [← pickP,← pickQ]
  funext j
  apply letters
  funext k
  rw [P.localField,Q.localField,eq]

end MSSC.RAM.Flow.SpliceK
