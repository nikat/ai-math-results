import HeapBounds.RollBridge

namespace HeapBounds.Truncation.Concrete.Count.Roll.Small
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

/-! Dense consecutive indices for the 240 unguarded size-fifteen
states, including both ordered representations of a free pair. -/

def bit : triple.S → ℕ
  | .inl _ => 0
  | .inr _ => 1

def small : ℕ → triple.S
  | 0 => .inl ()
  | _ => .inr ()

def rank : seven.S → ℕ
  | .inl (.d x y) => 2*bit x+bit y
  | .inl (.e _ _ _) => 10
  | .inr (.u x y) => 4+2*bit x+bit y
  | .inr (.q _ y) => 8+bit y

def sevenAt (i : ℕ) : seven.S :=
  if i < 4 then .inl (.d (small (i/2)) (small (i%2)))
  else if i < 8 then .inr (.u (small (i%4/2)) (small (i%2)))
  else .inr (.q () (small (i%2)))

def pending (x : seven.Pending) := 2*bit x.1 + bit x.2
def pairAt (i : ℕ) : seven.Pending := (small (i/2),small (i%2))

def ix (a b c : ℕ) := if b < 10 ∧ c < 10 then a+10*b+c else 240

def index : X → ℕ
  | .inl (.d x y) => ix 0 (rank x) (rank y)
  | .inl (.e _ _ _) => 240
  | .inr (.u x y) => ix 100 (rank x) (rank y)
  | .inr (.q p y) => ix 200 (pending p) (rank y)

def unrank (i : ℕ) : X :=
  let x := i%100/10
  let y := sevenAt (i%10)
  if i < 100 then .inl (.d (sevenAt x) y)
  else if i < 200 then .inr (.u (sevenAt x) y)
  else .inr (.q (pairAt x) y)

theorem seven_inverse (x : seven.S) (h : rank x < 10) : sevenAt (rank x) = x := by
  rcases x with (⟨a,b⟩|⟨_,_,_⟩)|(⟨a,b⟩|⟨a,b⟩)
  · rcases a with a|a <;> rcases b with b|b <;> cases a <;> cases b <;> rfl
  · exact False.elim (Nat.lt_irrefl 10 h)
  · rcases a with a|a <;> rcases b with b|b <;> cases a <;> cases b <;> rfl
  · cases a; rcases b with b|b <;> cases b <;> rfl

theorem pair_inverse (x : seven.Pending) : pairAt (pending x) = x := by
  rcases x with ⟨a|a,b|b⟩ <;> cases a <;> cases b <;> rfl

theorem inverse (x : X) (h : index x < 240) : unrank (index x) = x := by
  rcases x with (⟨a,b⟩|⟨_,_,_⟩)|(⟨a,b⟩|⟨a,b⟩)
  · rw [index,ix] at h ⊢
    split at h
    · rename_i e
      rw [ite_eq_left e,unrank]
      dsimp only
      rw [ite_eq_left (by omega),show (0+10*rank a+rank b)%100/10 = rank a by omega,
        show (0+10*rank a+rank b)%10 = rank b by omega,seven_inverse _ e.1,seven_inverse _ e.2]
    · omega
  · exact False.elim (Nat.lt_irrefl 240 h)
  · rw [index,ix] at h ⊢
    split at h
    · rename_i e
      rw [ite_eq_left e,unrank]
      dsimp only
      rw [ite_eq_right (by omega),ite_eq_left (by omega),
        show (100+10*rank a+rank b)%100/10 = rank a by omega,
        show (100+10*rank a+rank b)%10 = rank b by omega,seven_inverse _ e.1,seven_inverse _ e.2]
    · omega
  · rw [index,ix] at h ⊢
    split at h
    · rename_i e
      rw [ite_eq_left e,unrank]
      dsimp only
      rw [ite_eq_right (by omega),ite_eq_right (by omega),
        show (200+10*pending a+rank b)%100/10 = pending a by omega,
        show (200+10*pending a+rank b)%10 = rank b by omega,pair_inverse,seven_inverse _ e.2]
    · omega

end
end HeapBounds.Truncation.Concrete.Count.Roll.Small
