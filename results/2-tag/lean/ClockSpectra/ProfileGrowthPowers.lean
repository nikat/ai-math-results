import ClockSpectra.ProfileGrowthBase

/-!
# Substitution and power certificates

Two nonempty blocks, possibly equal, each send a fixed input prefix to
itself and produce a sequence of at least two blocks. Two bits at once
cover the Fibonacci cases. A separate condition handles odd remainders
for powers of a single token.
-/
namespace ClockSpectra.Profile.Growth

variable {g : Pair} {a b p : Word}

private def concat (a b : Word) (u : Word) := u.flatMap fun i => if i then b else a

private theorem concat_len (ha : a ≠ []) (hb : b ≠ []) (u : Word) :
    u.length ≤ (concat a b u).length := by
  induction u with
  | nil => exact Nat.le_refl _
  | cons i u ih =>
    have hp := List.length_pos_iff.mpr ha
    have hq := List.length_pos_iff.mpr hb
    change u.length+1 ≤ ((if i then b else a) ++ concat a b u).length
    cases i <;> simp only [Bool.false_eq_true,ite_false,ite_true,List.length_append] <;> omega

private def codes : List Word :=
  [[false,false],[false,true],[true,false],[true,true],
   [false,false,false],[false,false,true],[false,true,false],[false,true,true],
   [true,false,false],[true,false,true],[true,true,false],[true,true,true]]

def multiplies (g : Pair) (a b p : Word) : Bool :=
  !a.isEmpty && !b.isEmpty && [a,b].all fun w =>
    (out g w p == p) && codes.any fun u => image g w p == concat a b u

theorem multiplies_sound (h : multiplies g a b p = true) : ¬limited g := by
  simp only [multiplies,Bool.and_eq_true,Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  obtain ⟨⟨ha,hb⟩,hs⟩ := h
  have sub (u : Word) :
      ∃ v : Word, 2*u.length ≤ v.length ∧ image g (concat a b u) p = concat a b v := by
    induction u with
    | nil =>
      have empty (q : Word) : image g [] q = [] := by
        induction q with
        | nil => rfl
        | cons i q ih => exact ih
      exact ⟨[],Nat.le_refl _,empty p⟩
    | cons i u ih =>
      let w := if i then b else a
      have hw : w ∈ [a,b] := by unfold w; cases i <;> simp
      obtain ⟨hf,hv⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hs w hw)
      obtain ⟨v,hc,hv⟩ := List.any_eq_true.mp hv
      have minlen : codes.all (fun v => decide (2 ≤ v.length)) = true := by decide
      have len : 2 ≤ v.length := by
        have hvlen := List.all_eq_true.mp minlen v hc
        exact of_decide_eq_true hvlen
      obtain ⟨t,ht,he⟩ := ih
      refine ⟨v++t,by simp only [List.length_append,List.length_cons]; omega,?_⟩
      change image g (w ++ concat a b u) p = _
      rw [image_join,beq_iff_eq.mp hf,beq_iff_eq.mp hv,he]
      exact List.flatMap_append.symm
  have paths (n : Nat) : ∃ q v : Word, n+1 ≤ v.length ∧ image g a q = concat a b v := by
    induction n with
    | zero => exact ⟨[],[false],Nat.le_refl _,by simp [concat,image]⟩
    | succ n ih =>
      obtain ⟨q,v,hv,he⟩ := ih
      obtain ⟨w,hw,he'⟩ := sub v
      exact ⟨q++p,w,by omega,by rw [image_seq,he,he']⟩
  intro lim
  obtain ⟨B,hB⟩ := lim a
  obtain ⟨q,v,hv,he⟩ := paths B
  have hu := hB q
  rw [he] at hu
  have := concat_len ha hb v
  omega

def A : Word := [false]
def B : Word := [true]
def AA : Word := [false,false]
def AB : Word := [false,true]
def BA : Word := [true,false]
def BB : Word := [true,true]

def alternating (g : Pair) (p : Word) : Bool :=
  (out g AA p == p) && (image g AA p == [false,false,false]) && (image g A p == AA)

theorem alternating_sound (h : alternating g p = true) : ¬limited g := by
  simp only [alternating,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨hf,he⟩,ho⟩ := h
  have sub (n : Nat) : 0 < n → ∃ m : Nat, n < m ∧
      image g (List.replicate n false) p = List.replicate m false := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      match n with
      | 0 => omega
      | 1 => exact ⟨2,by decide,ho⟩
      | 2 => exact ⟨3,by decide,he⟩
      | k+3 =>
        obtain ⟨m,hm,eq⟩ := ih (k+1) (by omega) (by omega)
        refine ⟨m+3,by omega,?_⟩
        change image g (AA ++ List.replicate (k+1) false) p = _
        rw [image_join,hf,he,eq]
        rfl
  have paths (n : Nat) : ∃ q : Word, ∃ m : Nat, n < m ∧
      image g A q = List.replicate m false := by
    induction n with
    | zero => exact ⟨[],1,by decide,rfl⟩
    | succ n ih =>
      obtain ⟨q,m,hm,he'⟩ := ih
      obtain ⟨k,hk,eq⟩ := sub m (by omega)
      exact ⟨q++p,k,by omega,by rw [image_seq,he',eq]⟩
  intro lim
  obtain ⟨N,hN⟩ := lim A
  obtain ⟨q,m,hm,he'⟩ := paths N
  have hu := hN q
  rw [he',List.length_replicate] at hu
  omega

end ClockSpectra.Profile.Growth
