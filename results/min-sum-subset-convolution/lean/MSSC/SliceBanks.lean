import MSSC.SlicePower
import MSSC.KronSafety

/-! Use two disjoint buffer pairs for the two input transforms.
A second power on the first pair always leaves the result in its
original input position, including powers of order zero. -/
namespace MSSC.RAM.Flow.SliceK

variable {p q r a b c d H W k w n R : Nat} {m t v : Mem} {f g : Nat → Int}

theorem front_cases (a b n : Nat) :
    front a b n = a ∧ front b a n = b ∨ front a b n = b ∧ front b a n = a := by
  induction n generalizing a b with
  | zero => exact .inl ⟨rfl,rfl⟩
  | succ n ih =>
    rw [front,front]
    exact (ih b a).symm

theorem front_twice (a b n : Nat) : front (front a b n) (front b a n) n = a := by
  rcases front_cases a b n with ⟨h,l⟩ | ⟨h,l⟩ <;> rw [h,l] <;> assumption

theorem Buffers.after (h : Buffers H W a b R) (n : Nat) :
    Buffers H W (front a b n) (front b a n) R := by
  rcases front_cases a b n with ⟨e,l⟩|⟨e,l⟩ <;> rw [e,l]
  · exact h
  · exact h.flip

structure Quartet (H W a b c d R : Nat) : Prop where
  left : Buffers H W a b R
  right : Buffers H W c d R
  across : ∀ s t, (s = a ∨ s = b) → (t = c ∨ t = d) → Buffers H W s t R

theorem Quartet.cross (h : Quartet H W a b c d R) (n : Nat) :
    Buffers H W (front a b n) (front c d n) R :=
  h.across _ _ (by have := front_cases a b n; omega) (by have := front_cases c d n; omega)

theorem Buffers.away (h : Buffers H W a b R) {i : Nat} (hi : i < R) :
    a+i < b ∨ b+R ≤ a+i := by have := h.sep; omega

theorem Saved.header (h : Saved a b R m t) (free : Buffers H W a b R)
    {j : Nat} (hj : j < 10 ∨ 25 < j) (lo : j < 64) : t j = m j :=
  h j hj (by have := free.src; omega) (by have := free.dst; omega)

theorem Saved.array (h : Saved a b R m t) (p₁ : Buffers H W c a R)
    (p₂ : Buffers H W c b R) (size : n ≤ R) (src : Tape c n f m) : Tape c n f t := by
  intro i hi
  exact (h _ (by have := p₁.src; omega) (p₁.away (by omega)) (p₂.away (by omega))).trans (src i hi)

def BoundedTape (N w : Nat) (f : Nat → Int) : Prop :=
  ∀ i, i < N → (f i).natAbs ≤ 2^w

def transform (M : Kron.Matrix p q) (n : Nat) (f : Nat → Int) := Kron.rotateAll M n 1 f

theorem transform_bound (M : Kron.Matrix p q) (hp : p ≤ 2^k)
    (hc : ∀ b a, (M b a).natAbs ≤ 2^k) (hv : BoundedTape (p^n) w f) :
    BoundedTape (q^n) (2*k*n+w) (transform M n f) := by
  have h := Kron.rotateAll_bound M f n 1 hp hc (by rw [Nat.one_mul]; exact hv)
  rw [Nat.one_mul] at h
  exact h

theorem transform_eq (M : Kron.Matrix p q) (f : Nat → Int) (y : Kron.Word q n) :
    transform M n f (Kron.index y).val =
      Kron.act M (fun x => f (Kron.index x).val) y := Kron.rotateAll_one M f y

end MSSC.RAM.Flow.SliceK
