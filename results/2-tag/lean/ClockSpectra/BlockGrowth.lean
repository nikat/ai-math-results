import ClockSpectra.Model

/-! Growth from a repeated input. Physical words and token words each
    supply their own residual, output and concatenation laws. -/
namespace ClockSpectra

structure BlockAction (α : Type) where
  R : List α → List Bool → List α
  O : List α → List Bool → List Bool
  init : ∀ w, R w [] = w
  empty : ∀ p, R [] p = []
  seq : ∀ w p q, R w (p ++ q) = R (R w p) q
  join : ∀ u v p, R (u ++ v) p = R u p ++ R v (O u p)
  pass : ∀ u v p, O (u ++ v) p = O v (O u p)

namespace BlockAction
variable {α : Type} (F : BlockAction α) {w v : List α} {p : List Bool}

def bounded (w : List α) := ∃ N, ∀ p, (F.R w p).length ≤ N

/-- A strictly increasing lower bound on length suffices. -/
theorem grows {i : Nat} (G : List α → Nat → Prop) (start : G w i)
    (step : ∀ u k, G u k → k ≤ u.length ∧ ∃ l, k < l ∧ G (F.R u p) l) :
    ¬F.bounded w := by
  have reach (n : Nat) : ∃ q k, n ≤ k ∧ G (F.R w q) k := by
    induction n with
    | zero => exact ⟨[],i,Nat.zero_le _,by rwa [F.init]⟩
    | succ n ih =>
      obtain ⟨q,k,hk,h⟩ := ih
      obtain ⟨l,hl,hs⟩ := (step _ _ h).2
      exact ⟨q++p,l,by omega,by rwa [F.seq]⟩
  rintro ⟨N,hN⟩
  obtain ⟨q,k,hk,h⟩ := reach (N+1)
  exact Nat.not_succ_le_self N (Nat.le_trans hk (Nat.le_trans (step _ _ h).1 (hN q)))

abbrev Node (α : Type) := List α × List Bool
def advance (e : Node α) := (F.R e.1 e.2,F.O e.1 e.2)

/-- Carry the entire tail and its incoming bits. The invariant may be infinite. -/
theorem tails (S : Node α → Prop) (first : F.R w p = w ++ v)
    (start : S (v,F.O w p)) (closed : ∀ e, S e → e.1 ≠ [] ∧ S (F.advance e)) :
    ¬F.bounded w := by
  apply F.grows (p := p) (fun u k => u.length = k ∧
    ∃ t, F.R u p = u ++ t ∧ S (t,F.O u p)) ⟨rfl,v,first,start⟩
  rintro u _ ⟨rfl,t,he,hs⟩
  obtain ⟨ht,hn⟩ := closed _ hs
  have hp : 0 < t.length := List.length_pos_iff.mpr ht
  rw [he]
  refine ⟨Nat.le_refl _,(u++t).length,by rw [List.length_append]; omega,rfl,
    F.R t (F.O u p),?_,?_⟩
  · rw [F.join,he]
  · rw [F.pass]; exact hn

def orbit : Nat → Node α → List (Node α)
  | 0, _ => []
  | n+1, e => e :: orbit n (F.advance e)

def trail [DecidableEq α] (w v : List α) (p : List Bool) (n : Nat) : Bool :=
  let start := (v,F.O w p)
  let S := F.orbit n start
  F.R w p == w ++ v && decide (start ∈ S) &&
    S.all (fun e => !e.1.isEmpty && decide (F.advance e ∈ S))

theorem trail_sound [DecidableEq α] {n} (h : F.trail w v p n = true) : ¬F.bounded w := by
  simp only [trail,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.isEmpty_eq_false_iff,decide_eq_true_eq] at h
  exact F.tails (fun e => e ∈ F.orbit n (v,F.O w p)) h.1.1 h.1.2 h.2

def copies (w : List α) : Nat → List α
  | 0 => []
  | k+1 => w ++ copies w k

/-- A pair passes p unchanged, so only the final unpaired copy needs
    the one-copy rule. The output of that copy is unrestricted. -/
theorem copy_count {m n : Nat} (one : F.R w p = copies w m)
    (two : F.R (w++w) p = copies w n) (reset : F.O (w++w) p = p)
    (k j : Nat) (hj : j ≤ 1) :
    F.R (copies w (2*k+j)) p = copies w (n*k+m*j) := by
  have ap (i j) : copies w i ++ copies w j = copies w (i+j) := by
    induction i with
    | zero => simp [copies]
    | succ i ih => rw [copies,List.append_assoc,ih,Nat.succ_add,copies]
  induction k with
  | zero =>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl|rfl <;> simp [copies,F.empty,one]
  | succ k ih =>
    rw [show 2*(k+1)+j = 2*k+j+2 by omega,copies,copies,←List.append_assoc,
      F.join,two,reset,ih,ap,Nat.mul_succ]
    congr 1; omega

def pairs [DecidableEq α] (w : List α) (p : List Bool) (m n : Nat) : Bool :=
  !w.isEmpty && decide (2 ≤ m) && decide (3 ≤ n) &&
    F.R w p == copies w m && F.R (w++w) p == copies w n && F.O (w++w) p == p

theorem pairs_sound [DecidableEq α] {m n} (h : F.pairs w p m n = true) : ¬F.bounded w := by
  simp only [pairs,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff,
    decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hw,hm⟩,hn⟩,h₁⟩,h₂⟩,hr⟩ := h
  have len (k) : k ≤ (copies w k).length := by
    have := List.length_pos_iff.mpr hw
    induction k <;> simp only [copies,List.length_append,List.length_nil] <;> omega
  apply F.grows (p := p) (fun u k => 0 < k ∧ u = copies w k)
    (i := 1) ⟨by decide,by simp [copies]⟩
  rintro _ k ⟨hk,rfl⟩
  have div : 2*(k/2)+k%2 = k := by omega
  have eq := F.copy_count h₁ h₂ hr (k/2) (k%2) (by omega)
  rw [div] at eq
  have := Nat.mul_le_mul_right (k/2) hn
  have := Nat.mul_le_mul_right (k%2) hm
  exact ⟨len k,_,by omega,by omega,eq⟩

end BlockAction
end ClockSpectra
