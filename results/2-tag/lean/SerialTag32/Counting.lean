import SerialTag32.Printing

/-! Counting argument for any fixed alphabet and any encoding of
program and data together. The answer relation need only be functional
on its domain. In particular, termination need not be decidable. -/
namespace SerialTag32
namespace Lower
open Source

theorem distinct (n : Nat) : (Paired.words n).Nodup := by
  induction n with
  | zero => simp [Paired.words]
  | succ n ih =>
    have a (x : Bool) : ((Paired.words n).map (x :: ·)).Nodup := by
      rw [List.Nodup,List.pairwise_map]
      exact List.Pairwise.imp (by intro a b ne h;exact ne (List.cons.inj h).2) ih
    rw [Paired.words,List.nodup_append]
    refine ⟨a _,a _,?_⟩
    intro x hx y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    simp

variable {α : Type}

def queues (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | L+1 => [] :: alphabet.flatMap (fun x => (queues alphabet L).map (x :: ·))

theorem cover (alphabet : List α) (w : List α) (h : ∀ x ∈ w, x ∈ alphabet) (L : Nat)
    (len : w.length ≤ L) : w ∈ queues alphabet L := by
  induction L generalizing w with
  | zero => simp [queues,List.eq_nil_of_length_eq_zero (by omega : w.length=0)]
  | succ L ih =>
    cases w with
    | nil => simp [queues]
    | cons x w =>
      rw [queues,List.mem_cons,List.mem_flatMap]
      exact .inr ⟨x,h _ (by simp),List.mem_map.mpr ⟨w,
        ih w (fun y hy => h _ (by simp [hy])) (Nat.le_of_succ_le_succ len),rfl⟩⟩

theorem count (alphabet : List α) (q : Nat) (l : alphabet.length = q) (big : 2 ≤ q)
    (L : Nat) : (queues alphabet L).length < q^(L+1) := by
  induction L with
  | zero => simp [queues];omega
  | succ L ih =>
    have e : (alphabet.map fun x => ((queues alphabet L).map (x :: ·)).length)
        = List.replicate alphabet.length (queues alphabet L).length :=
      List.map_eq_replicate_iff.mpr (by simp)
    rw [queues,List.length_cons,List.length_flatMap,e,List.sum_replicate_nat,l,
      Nat.pow_succ _ (L+1),Nat.mul_comm (q^(L+1))]
    have a := Nat.mul_le_mul_left q (Nat.succ_le_of_lt ih)
    rw [Nat.mul_succ] at a
    omega

def Functional (R : List α → Bits → Bits → Prop) :=
  ∀ w u v x y, R w u v → R w x y → u = x ∧ v = y

theorem pigeonhole (R : List α → Bits → Bits → Prop) (det : Functional R)
    (xs : List Bits) (nd : xs.Nodup) (ys : List (List α))
    (full : ∀ x ∈ xs, ∃ y ∈ ys, R y x []) : xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨y,hy,a⟩ := full x (by simp)
    obtain ⟨ne,nd'⟩ := List.nodup_cons.mp nd
    have z : xs.length ≤ (ys.erase y).length := by
      apply ih nd'
      intro u hu
      obtain ⟨w,hw,b⟩ := full u (by simp [hu])
      have diff : w ≠ y := by
        intro e;subst w
        exact ne ((det y x [] u [] a b).1.symm ▸ hu)
      exact ⟨w,(List.mem_erase_of_ne diff).mpr hw,b⟩
    rw [List.length_erase_of_mem hy] at z
    have nonempty : 0 < ys.length := List.length_pos_of_mem hy
    rw [List.length_cons];omega

abbrev Encoder (α : Type) :=
  ∀ i : Nat, Program (i+1) → Bits → Bits → List α

def Correct (A : List α) (E : Encoder α) (R : List α → Bits → Bits → Prop) :=
  ∀ i (p : Program (i+1)) x y u v, Halts p (Source.start x y i) u v →
    (∀ a ∈ E i p x y, a ∈ A) ∧ R (E i p x y) u v

def Bound (E : Encoder α) (m n L : Nat) :=
  ∀ i, i+1 ≤ m → ∀ (p : Program (i+1)) (x y : Bits), x.length+y.length = n →
    (E i p x y).length ≤ L

theorem many (A : List α) (E : Encoder α) (R : List α → Bits → Bits → Prop)
    (det : Functional R) (ok : Correct A E R) (m n k L : Nat) (fits : 20*2^k ≤ m)
    (short : Bound E m n L) : 2^(k*2^k+n) ≤ (queues A L).length := by
  rw [← words_len]
  apply pigeonhole R det _ (distinct _) _
  intro w hw
  obtain ⟨i,l,p,u,hu,h⟩ := all_answers k n w ((Paired.enumerated _ _).mp hw)
  obtain ⟨a,b⟩ := ok i p u [] w [] h
  exact ⟨_,cover A _ a L (short i (by omega) p u [] (by simp [hu])),b⟩

theorem entropy (A : List α) (E : Encoder α) (R : List α → Bits → Bits → Prop)
    (det : Functional R) (ok : Correct A E R) (q : Nat) (big : 2 ≤ q) (l : A.length = q)
    (m n k L : Nat) (pos : 0 < k) (fits : 20*2^k ≤ m)
    (short : Bound E m n L) : k*2^k+n ≤ 2*q*L := by
  have e := many A E R det ok m n k L fits short
  have hp : 0 < L := by
    apply Classical.byContradiction
    intro h
    rw [show L = 0 by omega,queues] at e
    have b := Nat.mul_pos pos (Nat.two_pow_pos k)
    have g := Nat.lt_two_pow_self (n := k*2^k+n)
    simp only [List.length_cons,List.length_nil] at e
    omega
  have z := Nat.lt_of_le_of_lt e (count _ q l big L)
  have u : q^(L+1) ≤ 2^(q*(L+1)) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _
  have lt : k*2^k+n < q*(L+1) := by
    apply Classical.byContradiction
    intro h
    exact (Nat.not_le_of_lt (Nat.lt_of_lt_of_le z u)) (Nat.pow_le_pow_right (by decide) (by omega))
  have t := Nat.mul_le_mul_left q (show L+1 ≤ 2*L by omega)
  rw [← Nat.mul_assoc,Nat.mul_comm q 2] at t
  omega

end Lower
end SerialTag32
