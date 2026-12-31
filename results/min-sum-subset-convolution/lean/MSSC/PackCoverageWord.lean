import MSSC.PackTrueCell
import MSSC.PackProfileSheet

/-! Low-first masks of colour words. The permutation used by the menu
reads positions in precisely the order inverted by the physical mask
writer. The third colour denotes an unused position. -/
namespace MSSC.Edition2.Dense.Pattern.Coverage
open Masks Covering MSSC.Edition2.Suffix

def mask (c : Tint) : Rows.Word → Nat
  | [] => 0
  | a :: w => (if a = c then 1 else 0) + 2 * mask c w

theorem mask_lt (c : Tint) (w : Rows.Word) : mask c w < 2^w.length := by
  induction w with
  | nil => exact Nat.zero_lt_one
  | cons a w ih =>
    rw [mask,List.length_cons,Nat.pow_succ']
    split <;> omega

theorem mask_bit (c : Tint) (w : Rows.Word) (i : Nat) (h : i < w.length) :
    cell (mask c w) i = if w[i] = c then 1 else 0 := by
  induction w generalizing i with
  | nil => contradiction
  | cons a w ih =>
    cases i with
    | zero =>
      rw [mask,cell,Nat.pow_zero,Nat.div_one,Nat.add_mul_mod_self_left]
      split <;> simp_all
    | succ i =>
      have b : (if a = c then 1 else 0 : Nat) < 2 := by split <;> decide
      rw [mask,cell,Nat.pow_succ',← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt b,Nat.zero_add,
        List.getElem_cons_succ]
      exact ih i (Nat.lt_of_succ_lt_succ h)

theorem mask_count (c : Tint) (w : Rows.Word) : ones w.length (mask c w) = w.count c := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have b : (if a = c then 1 else 0 : Nat) < 2^1 := by split <;> decide
    rw [List.length_cons,Nat.add_comm,mask,combine_count b w.length,ih,List.count_cons]
    by_cases e : a = c <;> simp [e,ones,nsum,Nat.add_comm]

theorem mask_append (c : Tint) (u v : Rows.Word) :
    mask c (u ++ v) = mask c u + 2^u.length * mask c v := by
  induction u with
  | nil => simp [mask]
  | cons a u ih =>
    rw [List.cons_append,mask,ih,mask,List.length_cons,Nat.pow_succ',
      Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

theorem mask_apart (w : Rows.Word) : Apart w.length (mask 0 w) (mask 1 w) := by
  intro i hi
  rw [mask_bit _ w i hi,mask_bit _ w i hi]
  split_ifs <;> simp_all

theorem mask_read {n : Nat} (p : Order n) {w : Rows.Word} (h : w.length = n) (c : Tint) :
    mask c (readOrder p.slots w) = p.pull (mask c w) := by
  have len : (readOrder p.slots w).length = n := by rw [readOrder,List.length_map,p.length]
  apply Masks.ext (by simpa only [len] using mask_lt c (readOrder p.slots w)) (p.pull_lt _)
  intro i hi
  have hw : p.get i < w.length := h ▸ p.bound hi
  rw [p.pull_bit _ hi,mask_bit c (readOrder p.slots w) i (by rwa [len]),mask_bit _ _ _ hw]
  simp only [readOrder,List.getElem_map,← p.val hi,List.getElem?_eq_getElem hw,Option.getD_some]

theorem push_read {n : Nat} (p : Order n) {w : Rows.Word} (h : w.length = n) (c : Tint) :
    p.push (mask c (readOrder p.slots w)) = mask c w := by
  rw [mask_read p h,p.push_pull (h ▸ mask_lt c w)]

theorem mask_complement {w : Rows.Word} (full : w.count 2 = 0) :
    flip w.length (mask 0 w) = mask 1 w := by
  apply Masks.ext (flip_lt (mask_lt ..)) (mask_lt ..)
  intro i hi
  have no : w[i] ≠ 2 := fun h => List.not_mem_of_count_eq_zero full
    (h ▸ List.getElem_mem hi)
  have t : w[i] = 0 ∨ w[i] = 1 ∨ w[i] = 2 :=
    (by decide : ∀ a : Tint, a = 0 ∨ a = 1 ∨ a = 2) _
  have e := flip_bit (mask 0 w) hi
  rw [mask_bit _ w i hi] at e ⊢
  rcases t with a|a|a <;> simp_all

theorem mask_frozen (n : Nat) :
    mask 0 (List.replicate n 0) = 2^n-1 ∧ mask 1 (List.replicate n 0) = 0 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    simp only [List.replicate_succ,mask,ih.1,ih.2,Nat.pow_succ']
    have := Nat.two_pow_pos n
    simp only [↓reduceIte,show (0 : Tint) ≠ 1 by decide]
    exact ⟨by omega,trivial⟩

def colours (n A B : Nat) : Rows.Word :=
  (List.range n).map fun i =>
    if cell A i = 1 then 0 else if cell B i = 1 then 1 else 2

theorem colours_length (n A B : Nat) : (colours n A B).length = n := by
  rw [colours,List.length_map,List.length_range]

theorem masks_of_colours {n A B : Nat} (ha : A < 2^n) (hb : B < 2^n) (h : Apart n A B) :
    mask 0 (colours n A B) = A ∧ mask 1 (colours n A B) = B := by
  have len := colours_length n A B
  constructor
  · apply Masks.ext (by simpa only [len] using mask_lt 0 (colours n A B)) ha
    intro i hi
    have a := binary A i
    rw [mask_bit _ (colours n A B) i (by rwa [len])]
    simp only [colours,List.getElem_map,List.getElem_range]
    split_ifs <;> simp_all
  · apply Masks.ext (by simpa only [len] using mask_lt 1 (colours n A B)) hb
    intro i hi
    have a := h i hi
    have b := binary B i
    rw [mask_bit _ (colours n A B) i (by rwa [len])]
    simp only [colours,List.getElem_map,List.getElem_range]
    split_ifs <;> simp_all

theorem colours_type {D : Design} (s : Profile.Sample D) {A B : Nat}
    (a : mask 0 (colours s.n A B) = A) (b : mask 1 (colours s.n A B) = B)
    (ia : ones s.n A = s.i) (jb : ones s.n B = s.j) :
    (colours s.n A B).Perm (Rows.form s.i s.j s.l) := by
  have p := Rows.form_perm (v:=colours s.n A B) rfl rfl rfl
  rw [← mask_count,← mask_count 1,colours_length,a,b,ia,jb] at p
  have e := p.length_eq
  rw [colours_length,Rows.form_length] at e
  have len : s.n = s.i + s.l + s.j := rfl
  rwa [show (colours s.n A B).count 2 = s.l by omega] at p

end MSSC.Edition2.Dense.Pattern.Coverage
