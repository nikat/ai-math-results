import MSSC.ButterflyMasks
import MSSC.FlowScaled
import MSSC.WalkMarkData

/-!
Encode the subset weight and the scaled word in one exponent. The
stride exceeds the sum of any two scaled words, so equality with a
target forces equality of weights and hence disjointness. The low
part then tests the current minimum and the required next-digit sum.
-/
namespace MSSC.RAM.Flow.Radix
open Suffix

def stride (k : Nat) : Nat := 2^(k+2)

def key {n : Nat} (β k : Nat) (f : Table n) (a : Mask.Addr n) : Nat :=
  weight a * stride k + (Scale.word β k f (Butterfly.ix a)).toNat

def target {n : Nat} (k : Nat) (s : Mask.Addr n) (h : Int) (b : Nat) : Nat :=
  weight s * stride k + (2*h).toNat + b

variable {n β k : Nat} {f g : Table n} {m : Mem}

theorem weight_le (a : Mask.Addr n) : weight a ≤ n := by
  induction a with
  | nil => exact Nat.le_refl _
  | cons x a ih => cases x <;> simp [weight] <;> omega

theorem word_range (β k : Nat) (f : Table n) (i : Index n) :
    0 ≤ Scale.word β k f i ∧ 2 * (Scale.word β k f i).toNat < stride k := by
  have h := Refine.pref_bound β k f i
  have d := Refine.bit_bound β k f i
  unfold IsDigit at d
  rw [show (2:Int)^k = ↑((2:Nat)^k) by simp] at h
  unfold Scale.word stride
  rw [Nat.pow_succ,Nat.pow_succ]
  omega

private theorem minimum_range (cur : Scale.Scaled β k f g m) (i : Index n)
    (b : Nat) (hb : b ≤ 1) :
    0 ≤ m (recordAddr n i.val) ∧ (2*m (recordAddr n i.val)).toNat + b < stride k := by
  obtain ⟨a,_,eq⟩ := (cur.minima i).1
  dsimp only at eq
  have x := Refine.pref_bound β k f a
  have y := Refine.pref_bound β k g (other i a)
  rw [show (2:Int)^k = ↑((2:Nat)^k) by simp] at x y
  rw [stride,Nat.pow_succ,Nat.pow_succ]
  omega

private theorem within {a : Mask.Addr n} {x : Nat} (hx : x < stride k) :
    weight a * stride k + x < (n+1)*stride k := by
  have h := Nat.mul_le_mul_right (stride k) (weight_le a)
  rw [Nat.succ_mul]
  omega

theorem key_lt (β k : Nat) (f : Table n) (a : Mask.Addr n) :
    key β k f a < (n+1)*stride k :=
  within (a:=a) (by have := (word_range β k f (Butterfly.ix a)).2; omega)

theorem target_lt (cur : Scale.Scaled β k f g m) (s : Mask.Addr n)
    (b : Nat) (hb : b ≤ 1) :
    target k s (m (recordAddr n (Butterfly.ix s).val)) b < (n+1)*stride k := by
  rw [target,Nat.add_assoc]
  exact within (minimum_range cur _ b hb).2

private theorem separate {u v x y r : Nat} (hx : x < r) (hy : y < r) :
    u*r+x = v*r+y ↔ u = v ∧ x = y := by
  constructor
  · intro eq
    have pos : 0 < r := by omega
    have high := congrArg (fun z => z/r) eq
    rw [Nat.mul_comm u,Nat.mul_comm v,Nat.mul_add_div pos,Nat.mul_add_div pos,
      Nat.div_eq_of_lt hx,Nat.div_eq_of_lt hy,Nat.add_zero,Nat.add_zero] at high
    subst v
    exact ⟨rfl,Nat.add_left_cancel eq⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem key_sum (cur : Scale.Scaled β k f g m) (a c s : Mask.Addr n)
    (un : s = union a c) (b : Nat) (hb : b ≤ 1) :
    key β k f a + key β k g c = target k s (m (recordAddr n (Butterfly.ix s).val)) b ↔
      disjoint a c = true ∧
      Scale.word β k f (Butterfly.ix a) + Scale.word β k g (Butterfly.ix c)
        - 2*m (recordAddr n (Butterfly.ix s).val) = b := by
  obtain ⟨x,hx⟩ := word_range β k f (Butterfly.ix a)
  obtain ⟨y,hy⟩ := word_range β k g (Butterfly.ix c)
  obtain ⟨h,high⟩ := minimum_range cur (Butterfly.ix s) b hb
  have low : (Scale.word β k f (Butterfly.ix a)).toNat +
      (Scale.word β k g (Butterfly.ix c)).toNat < stride k := by omega
  unfold key target
  rw [Nat.add_add_add_comm,←Nat.add_mul,Nat.add_assoc (weight s * stride k),
    separate low high,disjoint_iff,←un]
  omega

theorem key_match (cur : Scale.Scaled β k f g m) (s : Mask.Addr n)
    (b : Nat) (hb : b ≤ 1) :
    (∃ a c, s = union a c ∧ key β k f a + key β k g c =
      target k s (m (recordAddr n (Butterfly.ix s).val)) b) ↔
      Refine.Tag β k f g (Butterfly.ix s) (m (recordAddr n (Butterfly.ix s).val)) b := by
  have bit : (b:Int) ≤ 1 := by omega
  constructor
  · rintro ⟨a,c,un,eq⟩
    obtain ⟨dis,excess⟩ := (key_sum cur a c s un b hb).mp eq
    obtain ⟨valid,otherEq⟩ := (Butterfly.mask_cut a c s).mp ⟨un,dis⟩
    rw [otherEq] at excess
    exact ⟨_,valid,(Walk.delta_eq_tag cur valid bit).mp excess⟩
  · rintro ⟨i,valid,minimum,digit⟩
    obtain ⟨a,rfl⟩ := Butterfly.ix_surjective i
    obtain ⟨c,otherEq⟩ := Butterfly.ix_surjective (other (Butterfly.ix s) (Butterfly.ix a))
    obtain ⟨un,dis⟩ := (Butterfly.mask_cut a c s).mpr ⟨valid,otherEq⟩
    refine ⟨a,c,un,(key_sum cur a c s un b hb).mpr ⟨dis,?_⟩⟩
    rw [otherEq]
    exact (Walk.delta_eq_tag cur valid bit).mpr ⟨minimum,digit⟩

end MSSC.RAM.Flow.Radix
