import ClockSpectra.GeneralReflectWitness
import ClockSpectra.GeneralReflectAffine

/-! Exact token cost in the reflection case. A product with negative
slope contributes one copy of the common intercept and a signed sum
of unit translations. All congruences are on finite binary prefixes. -/
namespace ClockSpectra.Opposite
variable {α : Type} {P : Table α} {X Y E : α} {s : Bool} {l u : Bool → Nat}

private theorem code_upper (h : Profile P X Y E s l u)
    (hc : condition (parity (P X)) l u) (p : Mask) (n : Nat) :
    ∃ k : Int, code s (action P (P X) p) n =
      imbalance l u - 1 - code s p n + 2^n*k := by
  induction n generalizing p with
  | zero => exact ⟨1 - imbalance l u,by simp [code]; omega⟩
  | succ n ih =>
    let x := s ^^ p 0
    let left := action P (shifts P Y (l x)) (shift p)
    obtain ⟨a,ha⟩ := h.shift_code n (l x) (shift p)
    obtain ⟨b,hb⟩ := ih left
    obtain ⟨c,hd⟩ := h.shift_code n (u x) (action P (P X) left)
    have dig : (((x ^^ parity (P X)).toNat : Int) +
        2 * (imbalance l u - 1 - l x + u x)) = imbalance l u - 1 - x.toNat := by
      unfold condition at hc
      unfold imbalance
      cases x <;> cases hr : parity (P X) <;> simp [hr] at hc ⊢ <;> omega
    refine ⟨b - a + c,?_⟩
    rw [code_step,h.upper,block,action_append,action_append,hd,hb,code,Int.pow_succ]
    unfold left at *
    rw [ha]
    unfold x at *
    grind


private theorem intercept (h : Profile P X Y E s l u)
    (hc : condition (parity (P X)) l u) (v : List α) :
    (∃ c : Int, c.natAbs ≤ v.length ∧ ∀ (p : Mask) (n : Nat),
      ∃ k : Int, code s (action P (v.flatMap P) p) n = code s p n + c + 2^n*k) ∨
    (∃ c : Int, c.natAbs+1 ≤ v.length ∧ ∀ (p : Mask) (n : Nat),
      ∃ k : Int, code s (action P (v.flatMap P) p) n =
        imbalance l u - 1 - code s p n + c + 2^n*k) := by
  have nil (p : Mask) : action P [] p = p := by funext i; simp [action]
  induction v with
  | nil => exact .inl ⟨0,by simp,fun _ _ => ⟨0,by simp [nil]⟩⟩
  | cons i v ih =>
    simp only [List.length_cons,List.flatMap_cons,action_append]
    rcases ih with ⟨c,b,act⟩|⟨c,b,act⟩
    · rcases h.cover i with rfl|rfl|rfl
      · refine .inr ⟨c,by omega,fun p n => ?_⟩
        obtain ⟨k,hk⟩ := act (action P (P i) p) n
        obtain ⟨j,hj⟩ := code_upper h hc p n
        exact ⟨j+k,by rw [hk,hj]; grind⟩
      · refine .inl ⟨1+c,by omega,fun p n => ?_⟩
        obtain ⟨k,hk⟩ := act (action P (P i) p) n
        obtain ⟨j,hj⟩ := h.lower_code n p
        exact ⟨j+k,by rw [hk,hj]; grind⟩
      · exact .inl ⟨c,by omega,fun p n => by rw [h.erase,nil]; exact act p n⟩
    · rcases h.cover i with rfl|rfl|rfl
      · refine .inl ⟨c,by omega,fun p n => ?_⟩
        obtain ⟨k,hk⟩ := act (action P (P i) p) n
        obtain ⟨j,hj⟩ := code_upper h hc p n
        exact ⟨k-j,by rw [hk,hj]; grind⟩
      · refine .inr ⟨c-1,by omega,fun p n => ?_⟩
        obtain ⟨k,hk⟩ := act (action P (P i) p) n
        obtain ⟨j,hj⟩ := h.lower_code n p
        exact ⟨k-j,by rw [hk,hj]; grind⟩
      · exact .inr ⟨c,by omega,fun p n => by rw [h.erase,nil]; exact act p n⟩

private theorem complement (s : Bool) (p : Mask) (n : Nat) :
    code s (add p ones) n = 2^n - 1 - code s p n := by
  induction n generalizing p with
  | zero => simp [code]
  | succ n ih =>
    have hd : shift (add p ones) = add (shift p) ones := rfl
    rw [code,hd,ih,code,Int.pow_succ]
    have h₀ : ((s ^^ add p ones 0).toNat : Int) = 1 - (s ^^ p 0).toNat := by
      simp only [add,ones]; cases s <;> cases p 0 <;> rfl
    rw [h₀]
    omega

theorem Profile.minimum_ones (h : Profile P X Y E s l u)
    (hc : condition (parity (P X)) l u) :
    Minimum (TokenLength P ones) (cost l u) := by
  refine ⟨h.exact_ones hc,?_⟩
  rintro _ ⟨v,rfl,hv⟩
  have ha := (stream_iff.mp hv).2
  rcases intercept h hc v with ⟨c,_,act⟩|⟨c,hc',act⟩
  · have pos : slope s (action P (v.flatMap P)) 1 1 := by
      intro n p q
      obtain ⟨k,hk⟩ := act p n
      obtain ⟨j,hj⟩ := act q n
      exact ⟨k-j,by rw [hk,hj]; grind⟩
    have contra := pos.sign ha 0
    simp [ones] at contra
  · let t := imbalance l u + c
    obtain ⟨k,hk⟩ := act zero t.natAbs
    rw [ha,complement] at hk
    have hv' : (2:Int)^t.natAbs ∣ t := ⟨1-k,by unfold t at *; grind⟩
    have ht : t = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hv'
      rw [Int.natAbs_pow]
      exact Nat.lt_two_pow_self
    unfold cost
    unfold t at ht
    omega

end ClockSpectra.Opposite
