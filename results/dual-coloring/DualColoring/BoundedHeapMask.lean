import DualColoring.BoundedHeap
import DualColoring.MachineMask

/-!
# Dense mask decoding with fixed-size registers

The reference mask lists the selected indices in descending order.
We scan from the least significant bit upwards, prepending exactly
the selected indices. No list, recursion stack or growing register
is part of the decoder state.
-/
namespace DualColoring.Uniform.Bounded.Heap
open Machine (Val put decodeMask)

structure Decoder (w : Nat) where
  t : Word w
  i : Word w
  j : Word w
  buf : Handle w

variable {w : Nat} {S T U : Store w}

def beginDecode (S : Store w) (t i : Word w) : Store w × Decoder w :=
  let z := reserve S t
  (z.1, ⟨t,i,0,z.2⟩)

def decodeStep (S : Store w) (x : Decoder w) :
    (Store w × Decoder w) ⊕ (Store w × Handle w) :=
  if x.j < x.t then
    let k := x.j + 1
    if Word.rem x.i (Word.satPow k) < Word.satPow x.j then
      .inl (S, ⟨x.t, x.i, k, x.buf⟩)
    else
      let z := prepend S x.buf (.num x.j)
      .inl (z.1, ⟨x.t, x.i, k, z.2⟩)
  else .inr (S, x.buf)

inductive Decodes : Store w → Decoder w → Store w → Handle w → Nat → Prop where
  | halt {S T : Store w} {d : Decoder w} {y : Handle w}
      (h : decodeStep S d = .inr (T,y)) : Decodes S d T y 1
  | more {S T U : Store w} {d e : Decoder w} {y : Handle w} {n : Nat}
      (h : decodeStep S d = .inl (T,e)) (next : Decodes T e U y n) :
      Decodes S d U y (n+1)

private def items (i j : Nat) : List Val :=
  (decodeMask j (i % (2^j))).map Val.num

private theorem items_step (i j : Nat) :
    items i (j+1) = if i % 2^(j+1) < 2^j then items i j else .num j :: items i j := by
  have m := Nat.mod_mod_of_dvd i (Nat.pow_dvd_pow 2 (Nat.le_succ j))
  unfold items
  rw [decodeMask]
  split
  next hi => rw [Nat.mod_eq_of_lt hi] at m; rw [m]
  next hi =>
    have h := Nat.mod_lt i (Nat.pow_pos (n := j+1) (by decide : 0 < 2))
    have h' : i % 2^(j+1) < 2^j * 2 := by simpa only [Nat.pow_succ] using h
    rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt hi), Nat.mod_eq_of_lt (by omega)] at m
    rw [m,List.map_cons]

private theorem decode_aux (t i : Word w) (ht : 2^t.val < 2^w) (hi : i.val < 2^t.val)
    (r : Nat) (j : Word w) (h : Handle w) (b : Nat)
    (hj : j.val+r=t.val) (hb : r ≤ b) (ha : Alloc S T t.val)
    (buf : Buffer T h (items i.val j.val) S.top.val b) :
    ∃ U y, Decodes T ⟨t,i,j,h⟩ U y (r+1) ∧ Alloc S U t.val ∧
      Rep U y (put (decodeMask t.val i.val)) := by
  induction r generalizing j h b T with
  | zero =>
    have e : j = t := Fin.ext hj
    subst j
    refine ⟨T,h,.halt (by simp [decodeStep]),ha,?_⟩
    have rep := buf.rep
    rw [items,Nat.mod_eq_of_lt hi] at rep
    exact rep
  | succ r ih =>
    have hjt : j < t := Fin.lt_def.mpr (by omega)
    have hw : 0 < w := Nat.pos_of_ne_zero (by
      intro hw
      have ht0 := Nat.pow_pos (n := t.val) (by decide : 0 < 2)
      have hz : 2^w = 1 := by rw [hw,Nat.pow_zero]
      omega)
    have hk : (j+1).val = j.val+1 := by
      rw [Fin.val_add, Word.one_val hw,Nat.mod_eq_of_lt (by omega)]
    have hle : 2^(j.val+1) < 2^w :=
      Nat.lt_of_le_of_lt (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)) ht
    have hle' : 2^j.val < 2^w :=
      Nat.lt_of_le_of_lt (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)) ht
    have test : Word.rem i (Word.satPow (j+1)) < Word.satPow j ↔
        i.val % 2^(j.val+1) < 2^j.val := by
      rw [Fin.lt_def,Word.rem_val,Word.satPow_val,Word.satPow_val,hk,
        Nat.min_eq_left (by omega),Nat.min_eq_left (by omega)]
    by_cases hbit : i.val % 2^(j.val+1) < 2^j.val
    · have buf' : Buffer T h (items i.val (j+1).val) S.top.val b := by
        rw [hk,items_step,if_pos hbit]
        exact buf
      obtain ⟨U,y,d,a,p⟩ := ih (j+1) h b (by omega) (by omega) ha buf'
      exact ⟨U,y,.more (by simp only [decodeStep,if_pos hjt,if_pos (test.mpr hbit)]) d,a,p⟩
    · cases b with
      | zero => omega
      | succ b =>
        let z := prepend T h (.num j)
        obtain ⟨f,hbuf⟩ := prepend_spec buf (.num j)
        have ha' : Alloc S z.1 t.val := ⟨f.growth ha.toGrowth (Nat.le_refl _),
          (congrArg Fin.val f.top_eq).trans ha.top_eq, fun hs => f.fresh (ha.fresh hs)⟩
        have buf' : Buffer z.1 z.2 (items i.val (j+1).val) S.top.val b := by
          rw [hk,items_step,if_neg hbit]
          exact hbuf
        obtain ⟨U,y,d,a,p⟩ := ih (j+1) z.2 b (by omega) (by omega) ha' buf'
        exact ⟨U,y,.more (by simp only [decodeStep,if_pos hjt,if_neg (mt test.mp hbit)]; rfl)
          d,a,p⟩

/-- The word decoder reserves exactly `t` slots and makes exactly `t+1`
transitions, including the final transition returning the handle. -/
theorem decode_spec (hs : Fresh S) (t i : Word w)
    (ht : 2^t.val < 2^w) (hi : i.val < 2^t.val) (room : S.top.val+t.val < 2^w) :
    ∃ T y, Decodes (beginDecode S t i).1 (beginDecode S t i).2 T y (t.val+1) ∧
      Alloc S T t.val ∧ Rep T y (put (decodeMask t.val i.val)) := by
  obtain ⟨a,b⟩ := reserve_spec hs t room
  exact decode_aux t i ht hi t.val 0 (reserve S t).2 t.val (Nat.zero_add _) (Nat.le_refl _) a b

end DualColoring.Uniform.Bounded.Heap
