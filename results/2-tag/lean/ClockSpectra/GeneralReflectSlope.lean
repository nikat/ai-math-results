import ClockSpectra.GeneralReflectDefs

/-! Integer slope equations for finite prefixes. No rational or 2-adic
completion is needed. The same argument works with either normalization. -/
namespace ClockSpectra.Opposite

def code (s : Bool) (p : Mask) : Nat → Int
  | 0 => 0
  | n+1 => ((s ^^ p 0).toNat : Int) + 2 * code s (shift p) n

def slope (s : Bool) (f : Mask → Mask) (a d : Int) : Prop :=
  ∀ n p q, ∃ k : Int,
    d * (code s (f p) n - code s (f q) n) =
      a * (code s p n - code s q n) + 2^n * k

theorem slope.comp {s : Bool} {f g : Mask → Mask} {a b c d : Int}
    (hf : slope s f a b) (hg : slope s g c d) :
    slope s (fun p => g (f p)) (a*c) (b*d) := by
  intro n p q
  obtain ⟨x,hx⟩ := hf n p q
  obtain ⟨y,hy⟩ := hg n (f p) (f q)
  refine ⟨c*x+b*y,?_⟩
  grind

theorem slope.id (s : Bool) : slope s (fun p => p) 1 1 :=
  fun n p q => ⟨0,by simp⟩

def spike (s : Bool) (j : Nat) : Mask := fun i => s ^^ decide (i = j)

private theorem diff_spike (s : Bool) (m : Mask) (j n : Nat) (hn : j < n) :
    code s (add (spike s j) m) n - code s (add (fun _ => s) m) n =
      (if m j then -1 else 1) * 2^j := by
  induction j generalizing n m with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      have he : shift (add (spike s 0) m) = shift (add (fun _ => s) m) := by
        funext i; simp [shift,add,spike]
      rw [code,code,he]
      cases s <;> cases h : m 0 <;> simp [add,spike,h] <;> omega
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      have h₀ : add (spike s (j+1)) m 0 = add (fun _ => s) m 0 := by
        simp [add,spike]
      have he : shift (add (spike s (j+1)) m) = add (spike s j) (shift m) := by
        funext i; simp [shift,add,spike]
      rw [code,code,he,h₀,Int.pow_succ]
      have aux := ih (shift m) n (by omega)
      change code s (add (spike s j) (shift m)) n -
        code s (shift (add (fun _ => s) m)) n = (if m (j+1) then -1 else 1) * 2^j at aux
      grind

theorem slope.sign {s : Bool} {f : Mask → Mask} {a d : Int} {m : Mask}
    (h : slope s f a d) (ht : ∀ p, f p = add p m) (j : Nat) :
    a = if m j then -d else d := by
  let diff := (d * (if m j then -1 else 1) - a) * 2^j
  let n := diff.natAbs + j + 1
  have hv : j < n := by unfold n; omega
  obtain ⟨k,hk⟩ := h n (spike s j) (fun _ => s)
  rw [ht,ht,diff_spike s m j n hv] at hk
  have hzero : code s (spike s j) n - code s (fun _ => s) n = 2^j := by
    have eq (p : Mask) : add p zero = p := by funext i; simp [add,zero]
    have := diff_spike s zero j n hv
    rw [eq,eq] at this
    simpa [zero] using this
  rw [hzero] at hk
  have hd : (2:Int)^n ∣ diff := ⟨k,by unfold diff; grind⟩
  have hz : diff = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
    rw [Int.natAbs_pow]
    change diff.natAbs < 2^n
    exact Nat.lt_trans (by unfold n; omega : diff.natAbs < n) Nat.lt_two_pow_self
  have hz' := (Int.mul_eq_zero.mp hz).resolve_right (Int.pow_ne_zero (by decide))
  cases hm : m j <;> simp [hm] at hz' ⊢ <;> omega

end ClockSpectra.Opposite
