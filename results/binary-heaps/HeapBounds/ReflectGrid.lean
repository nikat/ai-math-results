import HeapBounds.ReflectWalk
import HeapBounds.VisitExpansion

/-! From checked routing tables to affine forms. The factor D^(k-|w|)
on an input of length |w| compensates for the number of transitions
inside the recurrence. The cutoff on the first visit removes exactly
the empty input. -/
namespace HeapBounds.TermCheck.PrefixData.Reflect
open Truncation Routing.Fast Routing.Sparse Guard Guard.Letter Guard.Law
noncomputable section

def load (t : List (Routing.Word × ℕ)) : Law Guard.Word :=
  t.map (fun e => ((e.2:ℝ)/2^112, Payload.letters e.1))

theorem read_dot (m k : ℕ) (t : List (Routing.Word × ℕ)) (f : Price)
    (h : t.all (fun e => decide (e.1.length ≤ k)) = true) :
    I.dot (den m) (read m k t) f = (2:ℝ)^112 * den m^k * eval (load t) f := by
  induction t with
  | nil => simp [read,I.dot,load]
  | cons e t ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [read,I.dot_add,I.dot_mono,ih h.2]
    simp only [load,List.map_cons,eval_cons,Payload.letters,List.length_map,Nat.cast_mul,
      Nat.cast_pow]
    have eq := pow_add (den m:ℝ) (k-e.1.length) e.1.length
    rw [Nat.sub_add_cancel h.1] at eq
    push_cast
    rw [mul_assoc (e.2:ℝ),← eq]
    ring

theorem discard_dot (q : ℝ) (x : I) (f : Price) :
    I.dot q (discard x) f = I.dot q x (fun w => match w with | [] => 0 | a::t => f (a::t)) := by
  cases x <;> simp [I.dot,discard]

def factor (m k : ℕ) (p : Phase) : ℤ := 2^112 * (den m:ℤ)^k *
  (match p with | .formation => (den m:ℤ) | .firstVisit => 1) * (2*(m:ℤ)-1)

theorem factor_pos {m : ℕ} (hm : 1 < m) (k : ℕ) (p : Phase) :
    (0:ℝ) < factor m k p := by
  have h := den_pos hm
  have hh : (1:ℝ) < m := by exact_mod_cast hm
  have hp : 0 < 2*(m:ℝ)-1 := by linarith
  cases p <;> simp only [factor] <;> push_cast <;> positivity

theorem source_ok {m k h : ℕ} {d : Routing.Fast.Tree} (hm : 1 < m)
    (hr : (report d 13).all (fun e => decide (e.1.length ≤ k)) = true)
    (hd : (sparseRun h 13).Perm (report d 13)) (p : Phase) (f g : Price) :
    (difference m (source m k d p)).value f g =
    (factor m k p:ℝ) * priceChange m p (Concrete.Level.table h) f g := by
  have pe : priceChange m p (Concrete.Level.table h) f g =
      eval (load (report d 13)) (charge m f g p) := by
    exact ((hd.map fun e => ((e.2:ℝ)/2^112, Payload.letters e.1)).map
      (fun e => e.1 * charge m f g p e.2)).sum_eq
  rw [pe,difference_ok hm]
  cases p with
  | formation =>
    simp only [source,I.dot_before,read_dot m k _ _ hr,factor]
    have e : charge m f g .formation = fun w => change m (L::w) f g := rfl
    rw [e]
    push_cast
    ring
  | firstVisit =>
    simp only [source,discard_dot,read_dot m k _ _ hr,factor]
    have e : charge m f g .firstVisit =
        fun w => match w with | [] => 0 | a::t => change m (a::t) f g := by
      ext w
      cases w <;> rfl
    rw [e]
    push_cast
    ring

theorem agrees_value {a : Basis} {d : ℤ} {x : I}
    (e : I.agrees a.den d x (I.edges a.data) = true) (f : Price) :
    I.dot 1 x f = d * a.value f := by
  have h := I.dot_agrees _ _ _ _ f e
  rw [Int.cast_natCast,I.dot_edges,mul_left_comm (d:ℝ)] at h
  exact mul_left_cancel₀ (show (a.den:ℝ) ≠ 0 by exact_mod_cast a.pos.ne') h

theorem checked {m k h : ℕ} {d : Routing.Fast.Tree} {p : Phase}
    {a b : Basis} {u v : ℕ} (hm : 1 < m) (hv : 0 < v)
    (hr : (report d 13).all (fun e => decide (e.1.length ≤ k)) = true)
    (hd : (sparseRun h 13).Perm (report d 13))
    (he : test m k d p a b u v = true) (f g : Price) :
    priceChange m p (Concrete.Level.table h) f g =
      (u:ℝ)/v + a.value f + b.value g := by
  let y := difference m (source m k d p)
  let s := factor m k p
  change (decide (y.root * v = s * u) &&
    I.agrees a.den s y.left (I.edges a.data) &&
    I.agrees b.den s y.right (I.edges b.data)) = true at he
  simp only [Bool.and_eq_true,decide_eq_true_eq] at he
  have c : (y.root:ℝ) = s*((u:ℝ)/v) := by
    rw [← mul_div_assoc,eq_div_iff (show (v:ℝ) ≠ 0 by exact_mod_cast hv.ne')]
    exact_mod_cast he.1.1
  apply mul_left_cancel₀ (factor_pos hm k p).ne'
  rw [← source_ok hm hr hd,Form.value,c,agrees_value he.1.2,agrees_value he.2]
  ring

end
end HeapBounds.TermCheck.PrefixData.Reflect
#print axioms HeapBounds.TermCheck.PrefixData.Reflect.checked
