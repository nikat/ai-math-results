import MSSC.ExactStage
import MSSC.ExactBits

/-! One multiplier per moving pool. Every remaining pool is scored
with the same running product, starting at one. -/
namespace MSSC.ExactFilter
open Joint

def factors (D B A u : Nat) (g : Pool) : Nat → Nat → List Pool → List Nat
  | m,Q,P::rest =>
    let q := pick D B A m Q u g P rest
    q :: factors D B A u g (m*u) (Q*q) rest
  | _,_,[] => []

def Caps (A B u : Nat) : Nat → Nat → List Pool → List Nat → Prop
  | _,_,[],[] => True
  | m,Q,P::rest,q::qs =>
    (0 < q ∧ q ≤ limit (B*u)) ∧ m*u * count (Q*q) P ≤ A * P.cap ∧
      Caps A B u (m*u) (Q*q) rest qs
  | _,_,_,_ => False

variable {D B A u m Q K J N : Nat} {ps : List Pool} {g : Pool} {qs : List Nat}

theorem Caps.prod (h : Caps A B u m Q ps qs) :
    qs.length = ps.length ∧ 0 < qs.prod ∧ qs.prod ≤ (limit (B*u))^ps.length := by
  induction ps generalizing m Q qs with
  | nil => cases qs <;> simp_all [Caps]
  | cons P rest ih =>
    cases qs with
    | nil => contradiction
    | cons q qs =>
      obtain ⟨⟨pos,le⟩,_,tail⟩ := h
      obtain ⟨len,gt,bound⟩ := ih tail
      rw [List.prod_cons,List.length_cons,List.length_cons,Nat.pow_succ']
      exact ⟨congrArg Nat.succ len,Nat.mul_pos pos gt,Nat.mul_le_mul le bound⟩

theorem factors_spec (h : Bound D B A m Q (g::ps)) (hb : 0 < B) (hu : 0 < u)
    (mov : ∀ P ∈ ps, Moving P) :
    let rs := factors D B A u g m Q ps
    Caps A B u m Q ps rs ∧
      Bound D B A (m*u^ps.length) (Q*rs.prod) [g] := by
  induction ps generalizing m Q with
  | nil => exact ⟨trivial,by simpa only [factors,List.prod_nil,List.length_nil,Nat.pow_zero,
      Nat.mul_one]⟩
  | cons P ps ih =>
    obtain ⟨ok,cap,next⟩ := pick_spec h (mov P List.mem_cons_self) hb hu
    obtain ⟨tail,bound⟩ := ih next (fun R hr => mov R (List.mem_cons_of_mem _ hr))
    rw [factors]
    refine ⟨⟨ok,cap,tail⟩,?_⟩
    rw [List.prod_cons,List.length_cons,Nat.pow_succ',←Nat.mul_assoc,←Nat.mul_assoc]
    exact bound

def moduli (B K J : Nat) (g : Pool) (ps : List Pool) :=
  factors (common (g::ps)) B (J+1) (2^bitWidth J K) g 1 1 ps

theorem moduli_spec (hj : 0 < J) (hb : 0 < B) (hk : 0 < K)
    (size : g.cap = K*N) (fit : ∀ P ∈ g::ps, P.events.length ≤ P.cap)
    (small : SmallPools B (g::ps)) (len : ps.length = J) (mov : ∀ P ∈ ps, Moving P) :
    let rs := moduli B K J g ps
    Caps (J+1) B (2^bitWidth J K) 1 1 ps rs ∧
    2 * ((g.events.filter (keep rs.prod)).filter bad).length ≤ N := by
  have start := initial_bound fit small
  rw [List.length_cons,len] at start
  obtain ⟨caps,last⟩ := factors_spec start hb (Nat.two_pow_pos (bitWidth J K)) mov
  refine ⟨caps,?_⟩
  have done := last.genuine (g:=g) List.mem_cons_self
  rw [Nat.one_mul,Nat.one_mul,len,size,←Nat.pow_mul,Nat.mul_comm (bitWidth J K) J] at done
  have target := enough hj K
  rw [schedule,List.length_replicate,List.sum_replicate_nat] at target
  have half := Nat.le_trans (Nat.mul_le_mul_right _ target) done
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by omega : 0 < J+1) hk)
  rw [Nat.mul_assoc _ K N]
  exact Nat.le_trans (Nat.le_of_eq (by unfold moduli; ac_rfl)) half

end MSSC.ExactFilter
