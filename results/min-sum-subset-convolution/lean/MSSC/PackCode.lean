import MSSC.PackPieces

/-! Short codes for the four independent choices. A digit selection
lemma supplies the integer code even when the available choices
depend on the position. -/
namespace MSSC.Edition2.Rows
open Covering

def digit (b x j : Nat) := x / b^j % b

theorem digit_lt {b : Nat} (pos : 0 < b) (x j : Nat) : digit b x j < b :=
  Nat.mod_lt _ pos

theorem digits {b m : Nat} (P : Nat → Nat → Prop) (h : ∀ j < m, ∃ v < b, P j v) :
    ∃ x < b^m, ∀ j < m, P j (digit b x j) := by
  induction m generalizing P with
  | zero => exact ⟨0,by simp,by omega⟩
  | succ m ih =>
    obtain ⟨v,lt,hv⟩ := h 0 (Nat.zero_lt_succ _)
    have pos : 0 < b := by omega
    obtain ⟨x,bound,ok⟩ := ih (fun j => P (j+1)) (fun j hj => h _ (Nat.succ_lt_succ hj))
    refine ⟨v+b*x,?_,?_⟩
    · have le := Nat.mul_le_mul_left b (show x+1 ≤ b^m by omega)
      rw [Nat.mul_succ] at le
      rw [Nat.pow_succ']
      omega
    intro j hj
    cases j with
    | zero => simpa only [digit,Nat.pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt lt] using hv
    | succ j =>
      rw [digit,Nat.pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ pos,
        Nat.div_eq_of_lt lt,Nat.zero_add]
      exact ok j (by omega)

def flag (x j : Nat) := digit 2 x j == 1

theorem flag_encode (q : Nat) (cut : Nat → Bool) :
    ∃ z < 2^q, front q (flag z) = front q cut := by
  obtain ⟨x,b,h⟩ := digits (b:=2) (m:=q) (fun j v => v = (cut j).toNat)
    (fun j _ => ⟨_,by cases cut j <;> decide,rfl⟩)
  have eq : ∀ j ∈ List.range q, flag x j = cut j := by
    intro j hj
    rw [flag,h j (List.mem_range.mp hj)]
    cases cut j <;> rfl
  exact ⟨x,b,by rw [front,front,List.filter_congr (fun j hj => congrArg (!·) (eq j hj)),
    List.filter_congr eq]⟩

def ternary (x j : Nat) : Tint := ⟨digit 3 x j,digit_lt (by decide) _ _⟩

theorem ternary_encode (w : Word) :
    ∃ z < 3^w.length, (List.range w.length).map (ternary z) = w := by
  obtain ⟨x,b,h⟩ := digits (b:=3) (m:=w.length)
    (fun j v => v = (w[j]?.getD default).val)
    (fun j _ => ⟨_,(w[j]?.getD default).isLt,rfl⟩)
  refine ⟨x,b,?_⟩
  apply List.ext_getElem (by simp)
  intro j _ hj
  rw [List.getElem_map,List.getElem_range]
  apply Fin.ext
  simpa only [ternary,List.getElem?_eq_getElem hj,Option.getD_some] using h j hj

theorem column_eq {q r : Nat} {p v : Nat → Nat} (eq : ∀ j<r, p j=v j) (i : Nat) :
    column q r p i = column q r v i := by
  apply List.map_congr_left
  intro j hj
  rw [addr,addr,eq j (List.mem_range.mp hj)]

theorem get_mem {α : Type} [Inhabited α] {xs : List α} {i : Nat} (lt : i < xs.length) :
    xs[i]?.getD default ∈ xs :=
  List.mem_iff_getElem?.mpr ⟨i,by simp [List.getElem?_eq_getElem lt]⟩

theorem range_get {α : Type} [Inhabited α] (xs : List α) {m : Nat} (len : xs.length = m) :
    (List.range m).map (fun j => xs[j]?.getD default) = xs := by
  rw [← len]
  exact readOrder_range xs

end MSSC.Edition2.Rows
