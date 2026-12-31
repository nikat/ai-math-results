import ClockSpectra.TraceDepth

/-!
# Odd words fixing two or three levels in the mixed pairs

A congruence on the length L of the expanded word gives a two-level
identity. Padding an even row by copiers realizes the congruence. At
the third level we apply it on both stripes with the same padding.
-/
namespace ClockSpectra.Trace

def OddFix (P : Rules) (d : Nat) :=
  ∃ w : Word, w.length%2 = 1 ∧ fixes P d (w.flatMap P) = true

variable {P : Rules} {d a b : Nat} {i : Fin 3} {σ : Bool}

theorem fixed_succ {w : Word} : fixes P (d+1) w = true ↔
    parity w = false ∧ ∀ x, fixes P d (sweep P x w) = true := by
  simp only [fixes,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true]
  exact and_congr_right fun _ => ⟨fun h x => h x (by cases x <;> simp), fun h x _ => h x⟩

def copies (n : Nat) : Word := List.replicate n 2

theorem copy_block (hc : P 2 = [2]) (n) : (copies n).flatMap P = copies n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change P 2 ++ (copies n).flatMap P = 2 :: copies n
    rw [hc,ih]; rfl

private def score (P : Rules) (σ : Bool) (w : Word) :=
  (w.flatMap P).length + (if σ then 2*w.count 0 else 0)

private def Balance (P : Rules) (σ : Bool) := ∀ (w : Word) (x : Bool),
  ((sweep P x (w.flatMap P)).length + (if σ then w.count 0 else 0))%2 =
    (stripe x (w.flatMap P)).length%2

private theorem balanceA (h : Pattern P 1 2) (hs : StripeLaw P (pairedA σ))
    (hu : extraA P%2=1) (hv : extraB P%2=1) : Balance P σ := by
  intro w x
  have he := product_law hs (addA σ) w x
  have ha (n) : (extraA P*n)%2 = n%2 := by rw [m2,hu,Nat.one_mul]
  have hb (n) : (extraB P*n)%2 = n%2 := by rw [m2,hv,Nat.one_mul]
  have := ha ((stripe x (w.flatMap P)).count 0)
  have := hb ((stripe x (w.flatMap P)).count 1)
  rw [sweep_stripe,(expansions h _).2.2]
  unfold pairedA at he
  cases σ <;> simp only [Bool.false_eq_true,ite_false,ite_true] at * <;> omega

private theorem balanceB (h : Pattern P 2 1) (hs : StripeLaw P pairedB)
    (hu : extraA P%2=0) : Balance P false := by
  intro w x
  have he := product_law hs addB w x
  unfold pairedB at he
  have ha (n) : (extraA P*n)%2 = 0 := by rw [m2,hu]; simp
  have hb : (extraB P*(stripe x (w.flatMap P)).count 1)%2 = 0 := by
    rw [Nat.mul_mod,he]; simp
  have := ha ((stripe x (w.flatMap P)).count 0)
  rw [sweep_stripe,(expansions h _).2.2]
  simp only [Bool.false_eq_true,ite_false]
  omega

private theorem scored (hb : Balance P σ) (w : Word)
    (hw : score P σ w%4=0) : fixes P 2 (w.flatMap P) = true := by
  unfold score at hw
  apply fixed_succ.mpr
  constructor
  · simp only [parity,decide_eq_false_iff_not]
    cases σ <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hw <;> omega
  intro x
  have hf := hb w x
  have hs := stripe_lengths (w.flatMap P)
  simp only [fixes,parity,List.all_cons,List.all_nil,Bool.and_true,
    Bool.not_eq_true',decide_eq_false_iff_not]
  cases x <;> cases σ <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hw hf <;> omega

private theorem pad (hc : P 2 = [2]) (hb : Balance P σ) (w : Word) (n : Nat)
    (hw : (score P σ w+n)%4=0) : fixes P 2 (w.flatMap P ++ copies n) = true := by
  rw [← copy_block hc n,← List.flatMap_append]
  apply scored hb
  unfold score at *
  rw [List.flatMap_append,copy_block hc,List.length_append,List.count_append]
  simp only [copies,List.length_replicate,List.count_replicate,show (2 : Fin 3) ≠ 0 by decide,
    ite_false,beq_iff_eq,Nat.add_zero]
  omega

private theorem two (hc : P 2 = [2]) (hb : Balance P σ) (hi : (P i).length%2=0) :
    OddFix P 2 := by
  let n := 4 - score P σ [i]%4
  refine ⟨[i] ++ copies n,?_,?_⟩
  · have he : score P σ [i]%2 = 0 := by
      unfold score
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
      cases σ <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
    simp only [List.length_append,List.length_cons,List.length_nil,copies,List.length_replicate,n]
    omega
  · rw [List.flatMap_append,copy_block hc n]
    exact pad hc hb [i] n (by unfold n; omega)

private theorem three (hc : P 2 = [2]) (hb : Balance P σ) (hi : (P i).length%2=0)
    (eq : score P σ (stripe false (P i))%4 = score P σ (stripe true (P i))%4) :
    OddFix P 3 := by
  let n := 4 - score P σ (stripe false (P i))%4
  have hh : (double (copies n)).flatMap P = double (copies n) := by
    generalize n = j
    induction j with
    | zero => rfl
    | succ j ih =>
      change P 2 ++ (P 2 ++ (double (copies j)).flatMap P) = 2 :: 2 :: double (copies j)
      rw [hc,ih]; rfl
  refine ⟨i :: double (copies n),?_,?_⟩
  · rw [List.length_cons,double_length]; omega
  rw [List.flatMap_cons,hh]
  apply fixed_succ.mpr
  constructor
  · simp only [parity,List.length_append,double_length,decide_eq_false_iff_not]; omega
  intro x
  rw [sweep_append,sweep_double,copy_block hc,sweep_stripe]
  apply pad hc hb
  cases x <;> unfold n <;> omega

private theorem diff (u v j k n m : Nat) (σ : Bool)
    (hu : u%2=1) (hv : v%2=1) (he : (u+v)%4=0)
    (hj : j+k=1) (hn : n+m=1) (hs : (j+n)%2 = if σ then 1 else 0) :
    (u*j + v*n + (if σ then 2*j else 0))%4 =
    (u*k + v*m + (if σ then 2*k else 0))%4 := by
  rcases (show j=0 ∧ k=1 ∨ j=1 ∧ k=0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases (show n=0 ∧ m=1 ∨ n=1 ∧ m=0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    cases σ <;> simp at hs ⊢ <;> omega

theorem shortA (h : Pattern P 1 2) (hp : Paired P 1)
    (hu : extraA P%2=1) (hv : extraB P%2=1) :
    OddFix P (if (extraA P+extraB P)%4=0 then 3 else 2) := by
  obtain ⟨σ,hs⟩ := lawA h hp
  have hb := balanceA h hs hu hv
  have ha : (P 0).length%2=0 := by unfold extraA at hu; omega
  split
  next he =>
    apply three h.copy hb ha
    have hf := hs 0 false
    change ((stripe false (P 0)).count 0+(stripe false (P 0)).count 1)%2 =
      if σ then 1 else 0 at hf
    have hj := (Binary.count_stripe 0 (P 0)).trans h.aa
    have hn := (Binary.count_stripe 1 (P 0)).trans h.ab
    have hd := diff _ _ _ _ _ _ σ hu hv he hj hn hf
    have hl := stripe_lengths (P 0)
    unfold score
    rw [(expansions h _).2.2,(expansions h _).2.2]
    omega
  · exact two h.copy hb ha

theorem shortB (h : Pattern P 2 1) (hp : Paired P 2)
    (hu : extraA P%2=0) (hv : extraB P%2=1) :
    OddFix P (if extraA P%4=0 then 3 else 2) := by
  have hb := balanceB h (lawB h hp) hu
  have ha : (P 1).length%2=0 := by unfold extraB at hv; omega
  split
  next he =>
    apply three h.copy hb ha
    have hj := (Binary.count_stripe 1 (P 1)).trans h.bb
    have hz (x) : (stripe x (P 1)).count 1 = 0 := by cases x <;> omega
    have hf (x) : (extraA P*(stripe x (P 1)).count 0)%4 = 0 := by rw [m4,he]; simp
    have := hf false
    have := hf true
    have hl := stripe_lengths (P 1)
    unfold score
    rw [(expansions h _).2.2,(expansions h _).2.2,hz,hz,Nat.mul_zero]
    simp only [Bool.false_eq_true,ite_false]
    omega
  · exact two h.copy hb ha

end ClockSpectra.Trace
