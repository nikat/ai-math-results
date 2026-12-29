import HeapBounds.ChargeCertificate

/-!
# From prefix coefficients to two-point laws

For a coefficient on a nonempty word w, the signed pair at w and
w.dropLast has mass zero. Its only possibly nonzero coefficient on
a nonempty prefix is that of w itself. Thus the clipping threshold
can be checked on the individual collected prefix coefficients.
-/
namespace HeapBounds.TermCheck.PrefixData
open Guard Guard.Prefix Guard.Law Finset Payload
open scoped Classical

noncomputable section

def atom (w : Guard.Word) (q : ℝ) : Guard.Law Guard.Word :=
  [(q,w),(-q,w.dropLast)]

theorem balanced (w : Guard.Word) (q : ℝ) : mass (atom w q) = 0 := by
  simp [mass,atom]

theorem evaluation (w : Guard.Word) (q : ℝ) (f : Price) :
    eval (atom w q) f = q * delta f w := by
  simp [atom,delta]
  ring

theorem coefficient (w v : Guard.Word) (q : ℝ) (hv : v ≠ []) :
    coeff (atom w q) v = if v = w then q else 0 := by
  rw [coeff,evaluation,delta]
  induction w using List.reverseRecOn with
  | nil => simp [hv]
  | append_singleton w a _ =>
    rw [List.dropLast_concat]
    by_cases he : v = w++[a]
    · have h : ¬v <+: w := by
        intro h
        have t := h.length_le
        rw [he,List.length_append,List.length_cons,List.length_nil] at t
        omega
      have h2 := List.prefix_concat_iff.mpr (Or.inl he)
      rw [ite_eq_left h2,ite_eq_right h,ite_eq_left he,sub_zero,mul_one]
    · simp [List.prefix_concat_iff,he]

theorem variation_le (w : Guard.Word) (q : ℝ) :
    variation (atom w q) ≤ if |q| < 1/10^11 then |q| else 0 := by
  have h : variation (atom w q) =
      ∑ v ∈ small (atom w q), if v = w then |q| else 0 := by
    apply Finset.sum_congr rfl
    intro v hv
    obtain ⟨_,_,nz,_⟩ := mem_support.mp (Finset.mem_filter.mp hv).1
    rw [coefficient w v q nz]
    split <;> simp
  rw [h,Finset.sum_ite_eq']
  split
  · rename_i h
    obtain ⟨hs,t⟩ := Finset.mem_filter.mp h
    obtain ⟨_,_,nz,_⟩ := mem_support.mp hs
    rw [coefficient w w q nz,ite_eq_left rfl] at t
    exact le_of_eq (ite_eq_left t).symm
  · split <;> simp [abs_nonneg]

structure Fee where
  price : Guard.Price
  bounded : ∀ w, |delta price w| ≤ 274

def Fee.row (f : Fee) (c : ℝ) (w : Guard.Word) (x : ℝ) : Guard.Prefix.Row where
  law := atom w x
  pay := f.price
  factor := c
  zero := balanced w x
  bounded v _ := f.bounded v

end

/-- A leading binary one followed by the visit bits, least significant
visit first. All tables below have at most eleven visit letters. -/
def decode : ℕ → ℕ → Guard.Word
  | 0, _ => []
  | t+1, n => if n < 2 then [] else
    (if n % 2 = 0 then Guard.Letter.L else Guard.Letter.H) :: decode t (n/2)

abbrev Entry := ℕ × ℤ

def clip (d : ℕ) (e : Entry) : ℕ :=
  if e.2.natAbs * 10^11 < d then e.2.natAbs else 0

def lossUnits (d : ℕ) (a : List Entry) : ℕ := (a.map (clip d)).sum

structure Basis where
  den : ℕ
  pos : 0 < den
  data : List Entry

noncomputable section

namespace Basis

def price (d : ℕ) (e : Entry) := (e.2:ℝ) / d

def rows (b : Basis) (c : ℝ) (f : Fee) : List Guard.Prefix.Row :=
  b.data.map fun e => f.row c (decode 11 e.1) (price b.den e)

def value (b : Basis) (f : Guard.Price) :=
  (b.data.map fun e => price b.den e * delta f (decode 11 e.1)).sum

def cost (b : Basis) : ℝ := (lossUnits b.den b.data : ℝ) / b.den

theorem clipped_eq {d : ℕ} (hd : 0 < d) (e : Entry) :
    (if |price d e| < 1/10^11 then |price d e| else 0) =
      (clip d e : ℝ) / d := by
  have pos : (0:ℝ) < d := by exact_mod_cast hd
  have he : |price d e| = (e.2.natAbs:ℝ) / d := by
    simp [price,abs_div,abs_of_pos pos]
  have cmp : ((e.2.natAbs:ℝ) / d < 1/10^11) ↔ e.2.natAbs * 10^11 < d := by
    rw [div_lt_div_iff₀ pos (by norm_num),one_mul]
    exact_mod_cast Iff.rfl
  simp only [he,cmp,clip]
  split <;> simp

theorem loss (b : Basis) (c : ℝ) (f : Fee) :
    ((b.rows c f).map Guard.Prefix.Row.loss).sum ≤ |c| * b.cost := by
  obtain ⟨d,hd,t⟩ := b
  induction t with
  | nil => simp [rows,cost,lossUnits]
  | cons e t ih =>
    have a := variation_le (decode 11 e.1) (price d e)
    rw [clipped_eq hd] at a
    have k := add_le_add (mul_le_mul_of_nonneg_left a (abs_nonneg c)) ih
    simpa only [rows,List.map_cons,List.sum_cons,Guard.Prefix.Row.loss,Fee.row,cost,
      lossUnits,Nat.cast_add,add_div,mul_add] using k

theorem full (b : Basis) (c : ℝ) (f : Fee) :
    ((b.rows c f).map Guard.Prefix.Row.full).sum = c * b.value f.price := by
  obtain ⟨d,hd,t⟩ := b
  induction t with
  | nil => simp [rows,value]
  | cons e t ih =>
    simp only [rows,value,List.map_cons,List.sum_cons,Guard.Prefix.Row.full,
      Fee.row,evaluation,mul_add] at ih ⊢
    rw [ih]

end Basis
end
end HeapBounds.TermCheck.PrefixData

#print axioms HeapBounds.TermCheck.PrefixData.Basis.loss
#print axioms HeapBounds.TermCheck.PrefixData.Basis.full
