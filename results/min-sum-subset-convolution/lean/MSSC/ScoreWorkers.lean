import MSSC.ScoreControl
import MSSC.ScoreLimits

/-! Consecutive stages decrease the number of remaining maps.
The same program bound works for every tested multiplier. -/
namespace MSSC.RAM.Flow.ScoreK
open Joint ExactFilter

variable {H W T D Q M u A N B d p j x : Nat} {m v t s : Mem} {R : Nat → Prop}
  {P g : Pool} {ps : List Pool} {c : Cmd} {reader : Nat → Cmd}

variable {a b e q J K n β : Nat}

theorem stageWorker (fixed : Fixed R s d D A g.cap)
    (regs : Exact.Registers B u M Q v) (fr : Exact.Preserve R s v) (len : ps.length ≤ J)
    (valid : ∀ p, 0 < p → p ≤ limit (B*u) → Safe D A M u (Q*p) H W d g P ps)
    (first : ∀ p, 0 < p → p ≤ limit (B*u) → M*u*count (Q*p) P ≤ A*P.cap →
      Reader c true g (Q*p) H W T R s)
    (jobs : ∀ p, 0 < p → p ≤ limit (B*u) → Readers reader (Q*p) H W T R s (P::ps)) :
    Exact.StageWorker (command c reader ps.length) D A M Q B u H W
      (9+price J T) g P ps R v := by
  obtain ⟨anc,head,need⟩ := fixed.header regs fr
  have job := scorer (control_quiet fixed.quiet) need head valid
    (fun p hp le ok => (first p hp le ok).control anc) (fun p hp le => (jobs p hp le).control anc)
  intro p hp le m z one key frame
  obtain ⟨t,l,time,ev,out,fit,keep,save⟩ := job p hp le m z one key frame
  have := Nat.mul_le_mul_right (T+3+5) (Nat.add_le_add_right len 1)
  exact ⟨_,_,by unfold price at *; omega,ev,out,fit,keep,save⟩

/-- A genuine counter only runs at its own stage, inside the prefix
modulus bound and after the moving report cap has passed. -/
def Accepted (code : Nat → Cmd) (J B A u H W T : Nat) (R : Nat → Prop) (s : Mem)
    (g : Pool) : List Pool → Prop
  | [] => True
  | P::ps =>
    (∀ V, 0 < V → V ≤ (limit (B*u))^(J-ps.length) →
      u^(J-ps.length) * count V P ≤ A*P.cap →
      Reader (code ps.length) true g V H W T R s) ∧
    Accepted code J B A u H W T R s g ps

theorem workers {code : Nat → Cmd} (fixed : Fixed R s d D A g.cap)
    (h : Bound D B A M Q (g::ps)) (moving : ∀ P ∈ ps, Moving P)
    (hb : 0 < B) (hu : 0 < u) (pos : 0 < Q)
    (len : ps.length ≤ J) (caps : ∀ V ∈ g::ps, V.cap ≤ 2^b)
    (den : D ≤ 2^a) (allow : A ≤ 2^e)
    (scale : M*u^ps.length ≤ 2^e) (moduli : Q*(limit (B*u))^ps.length ≤ 2^q)
    (bits : a+b+e+q+(J+1)+5 ≤ W) (low : 100 ≤ d) (far : Addr H W d)
    (prior : Q ≤ (limit (B*u))^(J-ps.length)) (power : M = u^(J-ps.length))
    (first : Accepted code J B A u H W T R s g ps)
    (jobs : ∀ V, 0 < V → V ≤ 2^q → Readers reader V H W T R s ps) :
    Exact.Workers (fun j => command (code j) reader j) D B A u H W (9+price J T) g R s M Q ps := by
  have npos : 0 < limit (B*u) :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos hb hu)) (Nat.succ_pos _)
  induction ps generalizing M Q with
  | nil => trivial
  | cons P ps ih =>
    rw [List.length_cons,Nat.pow_succ',← Nat.mul_assoc] at scale moduli
    have bound (p : Nat) (hp : p ≤ limit (B*u)) :
        Q*p*(limit (B*u))^ps.length ≤ 2^q :=
      Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp)) moduli
    have small (p : Nat) (hp : p ≤ limit (B*u)) : Q*p ≤ 2^q :=
      Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos npos)) (bound p hp)
    rw [List.length_cons] at len
    have eq : J-ps.length = J-(P::ps).length+1 := by rw [List.length_cons]; omega
    have ext (p : Nat) (le : p ≤ limit (B*u)) : Q*p ≤ (limit (B*u))^(J-ps.length) := by
      rw [eq,Nat.pow_succ]
      exact Nat.mul_le_mul prior le
    have extM : M*u = u^(J-ps.length) := by rw [eq,Nat.pow_succ,power]
    constructor
    · intro v regs fr
      apply stageWorker fixed regs fr (by omega : ps.length ≤ J) _
        (fun p hp le ok => first.1 _ (Nat.mul_pos pos hp) (ext _ le) (extM ▸ ok))
        (fun p hp le => jobs _ (Nat.mul_pos pos hp) (small _ le))
      intro p _ hp
      apply Safe.of_bounds den allow (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hu)) scale)
        (small p hp) _ (fun V hv => (h.fits V hv).1) caps bits low far
      rw [List.length_cons,List.length_cons]
      have := Nat.lt_two_pow_self (n:=J+1)
      omega
    · obtain ⟨⟨hp,le⟩,_,next⟩ := pick_spec h (moving P List.mem_cons_self) hb hu
      apply ih next (fun P hp => moving _ (List.mem_cons_of_mem _ hp))
        (Nat.mul_pos pos hp) (by omega) _ scale (bound _ le) (ext _ le) extM first.2
        (fun V hv ok => (jobs V hv ok).2)
      intro V hv
      rcases List.mem_cons.mp hv with rfl | mem
      · exact caps _ List.mem_cons_self
      · exact caps _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))

end MSSC.RAM.Flow.ScoreK
