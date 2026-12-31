import MSSC.KronCandidates
import MSSC.FirstSuccess

/-! Search in increasing order of a single bound. Termination requires
only existence of one feasible integral plan. The runtime arguments
are the tensor and budget, never a plan, a threshold or a proof. -/
namespace MSSC.Kron
variable {p q s B k : Nat} {T : Tensor3 p q s}

def Fits (T : Tensor3 p q s) (B : Nat) : Prop :=
  ∃ k : Nat, 0 < k ∧ ∃ A : Plan p q s k, Tensor.Represents T A ∧ A.length ≤ B^k

def trial (T : Tensor3 p q s) (B L : Nat) : Option (Block p q s) :=
  (candidates p q s L).find? (fun d => accept T B d.terms)

theorem trial_sound {d : Block p q s} {L : Nat} (h : trial T B L = some d) :
    Tensor.Represents T d.terms ∧ d.terms.length ≤ B^d.k :=
  (accept_iff T B _).mp (List.find?_some (p:=fun u : Block p q s => accept T B u.terms) h)

theorem trial_complete {A : Plan p q s k} (hk : 0 < k)
    (rep : Tensor.Represents T A) (cap : A.length ≤ B^k) {L : Nat}
    (mem : Block.mk k hk A ∈ candidates p q s L) : ∃ d, trial T B L = some d := by
  cases h : trial T B L with
  | some d => exact ⟨d,rfl⟩
  | none =>
    exact False.elim (List.find?_eq_none.mp h _ mem ((accept_iff T B A).mpr ⟨rep,cap⟩))

theorem hits_iff (T : Tensor3 p q s) (B : Nat) :
    (∃ L d, trial T B L = some d) ↔ Fits T B := by
  constructor
  · rintro ⟨L,d,h⟩
    exact ⟨d.k,d.pos,d.terms,trial_sound h⟩
  · rintro ⟨k,hk,A,rep,cap⟩
    obtain ⟨L,h⟩ := candidates_complete hk A
    exact ⟨L,trial_complete hk rep cap (h L (Nat.le_refl _))⟩

def generate (T : Tensor3 p q s) (B : Nat) (h : Fits T B) : Block p q s :=
  findFirst (trial T B) ((hits_iff T B).mpr h)

theorem generate_first (h : Fits T B) :
    ∃ L, trial T B L = some (generate T B h) ∧ ∀ j, j < L → trial T B j = none :=
  findFirst_spec _ _

theorem generate_spec (h : Fits T B) :
    let d := generate T B h
    Tensor.Represents T d.terms ∧ d.terms.length ≤ B^d.k := by
  obtain ⟨_,hit,_⟩ := generate_first h
  exact trial_sound hit

theorem profile_fits (rank : Profile.RankInput T) : Fits T (2^Profile.budgetBits) := by
  obtain ⟨m₀,witness⟩ := rank _ Profile.diskChecked
  exact ⟨m₀+1,Nat.zero_lt_succ _,witness _ (Nat.le_succ _)⟩

end MSSC.Kron
