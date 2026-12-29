import ClockSpectra.PumpList
import ClockSpectra.SingletonGcd

/-! Exact affine actions for the two short split tables. The input and
output streams are complemented and read least significant bit first.
All equations below hold on every finite prefix, modulo its capacity. -/
namespace ClockSpectra.AffineThree
open Same Opposite

def reflecting : Pump.Triple := ([0],[0,1,2],[1,2])
def contracting : Pump.Triple := ([0],[0,2,1],[2,1])
abbrev R := Pump.table reflecting
abbrev C := Pump.table contracting

def act (P : Profile.Rules) (i : Fin 3) := op P true (P i)

def Affine (f : Act) (a d b : Int) (n : Nat) : Prop :=
  ∀ p, ∃ k : Int,
    d * code false (f p) n = a * code false p n + b + 2^n*k

theorem affine_slope {f : Act} {a d b : Int} (h : ∀ n, Affine f a d b n) :
    slope false f a d := by
  intro n p q
  obtain ⟨x,hx⟩ := h n p
  obtain ⟨y,hy⟩ := h n q
  exact ⟨x-y,by grind⟩

private theorem split_mask (p : Mask) : ∃ x q, p = prepend x q := by
  refine ⟨p 0,shift p,?_⟩; funext i; cases i <;> rfl

private theorem code_pre (x : Bool) (p : Mask) (n : Nat) :
    code false (prepend x p) (n+1) = (x.toNat : Int)+2*code false p n := by
  rw [code,Bool.false_xor]; rfl

theorem copier {P : Profile.Rules} (h : P 0 = [0]) (n : Nat) : Affine (act P 0) 1 1 1 n := by
  induction n with
  | zero => exact fun p => ⟨-1,by simp [code]⟩
  | succ n ih =>
    intro p
    obtain ⟨x,q,rfl⟩ := split_mask p
    cases x
    · have he : act P 0 (prepend false q) = prepend true q := by
        rw [act,op_step,h];simp [sweep]
      exact ⟨0,by rw [he,code_pre,code_pre];simp;omega⟩
    · have he : act P 0 (prepend true q) = prepend false (act P 0 q) := by
        rw [act,op_step,h];simp [sweep,h]
      obtain ⟨k,hk⟩ := ih q
      exact ⟨k,by rw [he,code_pre,code_pre,Int.pow_succ];simp;grind⟩

/-- The actions on the two productive tokens are -n-1 and -n. -/
theorem reflecting_codes (n : Nat) :
    Affine (act R 1) (-1) 1 (-1) n ∧ Affine (act R 2) (-1) 1 0 n := by
  induction n with
  | zero => exact ⟨fun p => ⟨1,by simp [code]⟩,fun p => ⟨0,by simp [code]⟩⟩
  | succ n ih =>
    constructor
    · intro p
      obtain ⟨x,q,rfl⟩ := split_mask p
      have he : act R 1 (prepend x q) = prepend (!x) (act R 1 q) := by
        rw [act,op_step]
        cases x <;> rfl
      obtain ⟨k,hk⟩ := ih.1 q
      exact ⟨k,by rw [he,code_pre,code_pre,Int.pow_succ];cases x <;> simp <;> grind⟩
    · intro p
      obtain ⟨x,q,rfl⟩ := split_mask p
      cases x
      · have he : act R 2 (prepend false q) = prepend false (act R 2 q) := by
          rw [act,op_step]; rfl
        obtain ⟨k,hk⟩ := ih.2 q
        exact ⟨k,by rw [he,code_pre,code_pre,Int.pow_succ];simp;grind⟩
      · have he : act R 2 (prepend true q) = prepend true (act R 1 q) := by
          rw [act,op_step]; rfl
        obtain ⟨k,hk⟩ := ih.1 q
        exact ⟨k,by rw [he,code_pre,code_pre,Int.pow_succ];simp;grind⟩

/-- The actions on the two productive tokens are (n-1)/3 and (n-2)/3.
The equations use integer coefficients, with no division on prefixes. -/
theorem contracting_codes (n : Nat) :
    Affine (act C 1) 1 3 (-1) n ∧ Affine (act C 2) 1 3 (-2) n := by
  induction n with
  | zero => exact ⟨fun p => ⟨1,by simp [code]⟩,fun p => ⟨2,by simp [code]⟩⟩
  | succ n ih =>
    constructor
    · intro p
      obtain ⟨x,q,rfl⟩ := split_mask p
      cases x
      · have he : act C 1 (prepend false q) = prepend true (act C 2 q) := by
          rw [act,op_step]; rfl
        obtain ⟨k,hk⟩ := ih.2 q
        exact ⟨k,by rw [he,code_pre,code_pre,Int.pow_succ];simp;grind⟩
      · have he : act C 1 (prepend true q) = prepend false (act C 1 (act C 0 q)) := by
          rw [act,op_step]
          change prepend false (op C true (C 0 ++ C 1) q) = _
          rw [op_append];rfl
        obtain ⟨k,hk⟩ := ih.1 (act C 0 q)
        obtain ⟨j,hj⟩ := copier (P := C) rfl n q
        exact ⟨k+j,by rw [he,code_pre,code_pre,Int.pow_succ];simp;grind⟩
    · intro p
      obtain ⟨x,q,rfl⟩ := split_mask p
      cases x
      · have he : act C 2 (prepend false q) = prepend false (act C 1 q) := by
          rw [act,op_step];rfl
        obtain ⟨k,hk⟩ := ih.1 q
        exact ⟨k,by rw [he,code_pre,code_pre,Int.pow_succ];simp;grind⟩
      · have he : act C 2 (prepend true q) = prepend true (act C 2 q) := by
          rw [act,op_step];rfl
        obtain ⟨k,hk⟩ := ih.2 q
        exact ⟨k,by rw [he,code_pre,code_pre,Int.pow_succ];simp;grind⟩

end ClockSpectra.AffineThree

