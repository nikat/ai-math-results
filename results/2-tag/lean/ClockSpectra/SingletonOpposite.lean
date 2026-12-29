import ClockSpectra.SingletonSlope

/-! Opposite stripes. Unit slope reduces the problem to an elementary
gcd. Reflection gives all constant suffixes. -/
namespace ClockSpectra.Singleton
open Same Opposite
variable {α : Type} {P : Table α} {X B C : α} {k : Nat} {l u : Bool → Nat}

private theorem next_size (x y : Bool) (l u : Bool → Nat)
    {i j : Nat} (hij : i+j ≤ 2*(letters l u+1)) (r : Bool) :
    ((x.toNat+i)/2+l y) + (u y + ((y ^^ r).toNat+j)/2) ≤ 2*(letters l u+1) := by
  unfold letters at *
  cases x <;> cases y <;> cases r <;> simp <;> omega

private theorem bal_step (r x : Bool) (hc : condition r l u)
    (i j : Nat) (hij : balanced l u i j) :
    let y := x ^^ decide (i % 2 = 1)
    balanced l u ((x.toNat + i)/2 + l y) (u y + ((y ^^ r).toNat + j)/2) := by
  unfold balanced condition at *
  cases x <;> cases r <;> by_cases hi : i % 2 = 1 <;> simp at hc <;> simp [hi] <;> omega

private theorem Split.paths (h : Split P X B C k l u)
    {i j : Nat} (hij : i+j ≤ 2*(letters l u+1)) (xs : List Bool) :
    ∃ I J : Nat, I+J ≤ 2*(letters l u+1) ∧
      run P (block P X C i j) xs = block P X C I J ∧
      (condition (parity (P X)) l u → balanced l u i j → balanced l u I J) := by
  induction xs generalizing i j with
  | nil => exact ⟨i,j,hij,rfl,fun _ h => h⟩
  | cons v xs ih =>
    obtain ⟨x,rfl⟩ : ∃ x, v = (true ^^ x) := ⟨true ^^ v,by simp⟩
    let y := x ^^ decide (i%2=1)
    obtain ⟨I,J,hIJ,he,hb⟩ := ih (next_size x y l u hij (parity (P X)))
    refine ⟨I,J,hIJ,?_,fun hc h' => hb hc (bal_step _ _ hc _ _ h')⟩
    rw [run]
    refine Eq.trans ?_ he
    rw [block,sweep_append,sweep_append,h.toBase.shift_step,parity_append,
      h.toBase.shift_parity,Bool.xor_assoc,h.upper,Bool.xor_assoc true x,
      ← Bool.xor_assoc x (decide (i % 2 = 1)) (parity (P X)), h.toBase.shift_step]
    simp only [block,shifts_add,List.append_assoc,y]

theorem Split.bounded (h : Split P X B C k l u) {i j : Nat}
    (hij : i+j ≤ 2*(letters l u+1)) : Bounded P (block P X C i j) := by
  refine ⟨2*(letters l u+1)*(P C).length+(P X).length,fun xs => ?_⟩
  obtain ⟨I,J,hIJ,he,_⟩ := h.paths hij xs
  rw [he,block_length]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hIJ) _

theorem Split.reflect (h : Split P X B C k l u)
    (hc : condition (parity (P X)) l u) :
    HasClass P .IV := by
  let i := l false+l true
  let j := u false+u true
  have hs : i+j ≤ 2*(letters l u+1) := by unfold letters i j;omega
  have tok : TokenLength P ones (i+1+j) := by
    obtain ⟨w,hw,he⟩ :=
      ((built_shifts P C i).mul (built_one P X)).mul (built_shifts P C j)
    refine ⟨w,hw,?_⟩
    rw [he]
    refine ⟨h.bounded hs,fun xs => ?_⟩
    obtain ⟨I,J,hIJ,hr,hb⟩ := h.paths hs xs
    have bal := hb hc (by unfold balanced i j;omega)
    change parity (run P (block P X C i j) xs) = _
    rw [hr,block,parity_append,parity_append,h.toBase.shift_parity,h.toBase.shift_parity]
    unfold balanced at bal
    unfold condition at hc
    cases hp : parity (P X) <;> rw [hp] at hc <;> simp at hc <;> simp [ones] <;> omega
  have ht : spectrum P (prepend false ones) :=
    (spectrum_iff_length ..).mpr ⟨2*(i+1+j),(interleaving ..).mpr ⟨_,rfl,tok,tok⟩⟩
  have hp : spectrum P pulse := spectrum_pulse ht (fun h => Bool.noConfusion (congrFun h 1))
  intro m
  constructor
  · intro hm
    obtain ⟨_,hm'⟩ := (suffix_member_iff P _).mp ⟨_,hm,rfl⟩
    rcases h.token_cases hm' with hh|⟨hh,_⟩ <;>
      exact fun n => (congrFun hh (n+1)).trans (congrFun hh n).symm
  · intro hm
    have eq (n : Nat) : m (n+1) = m 1 := by
      induction n with
      | zero => rfl
      | succ n ih => exact (hm n).trans ih
    cases h1 : m 1
    · cases h0 : m 0
      · rw [show m = zero by funext n; cases n with
                              | zero => exact h0
                              | succ n => exact (eq n).trans h1]; exact spectrum_zero _
      · rw [show m = pulse by funext n; cases n with
                               | zero => exact h0
                               | succ n => exact (eq n).trans h1]; exact hp
    · cases h0 : m 0
      · rw [show m = prepend false ones by funext n; cases n with
                                            | zero => exact h0
                                            | succ n => exact (eq n).trans h1];exact ht
      · rw [show m = ones by funext n; cases n with
                              | zero => exact h0
                              | succ n => exact (eq n).trans h1];exact spectrum_shift ht


private theorem TC {p q : Mask} {n : Nat} (h : ∀ i, i ≤ n → p i = q i)
    (j : Int) : T j p n = T j q n := by
  induction n generalizing p q j with
  | zero => rw [T,T,h 0 (by omega)]
  | succ n ih =>
    have eq : ∀ i, i ≤ n → shift p i = shift q i := fun i hi => h (i+1) (by omega)
    rw [T,T,h 0 (by omega)]
    exact ih eq _

theorem Split.constant (h : Split P X B C k l u)
    (hs : numer (parity (P X)) u = denom l) :
    op P true (P X) = T (-(letters l u : Int)) := by
  let t := -(letters l u : Int)
  have digit' : digit t = parity (P X) := by
    unfold numer denom at hs
    unfold digit t letters
    cases hr : parity (P X) <;> simp [hr] at hs <;> simp <;> omega
  have carry' (x : Bool) : carry t x = (l x : Int) + t + u x := by
    unfold numer denom at hs
    unfold carry t letters
    cases hr : parity (P X) <;> simp [hr] at hs <;> cases x <;> simp <;> omega
  change _ = T t
  funext p n
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    obtain ⟨x,p,rfl⟩ : ∃ x v, p = prepend x v := by
      refine ⟨p 0,shift p,?_⟩; funext j; cases j <;> rfl
    rw [h.recursion,T_step,digit',carry',← T_add,← T_add]
    cases n with
    | zero => rfl
    | succ j => exact TC (fun i hi => ih i (by omega) (T (l x) p)) (u x)

def splitClass (r : Bool) (l u : Bool → Nat) (k : Nat) :=
  if numer r u = -denom l then Label.IV
  else if numer r u = denom l ∧ Nat.gcd (letters l u+1) (k-1) = 1 then .II else .I

theorem Split.classify (h : Split P X B C k l u) :
    HasClass P (splitClass (parity (P X)) l u k) := by
  unfold splitClass
  split
  next hm => exact h.reflect ((reflect_iff ..).mp hm)
  next hm =>
    have hc : ¬condition (parity (P X)) l u := fun e => hm ((reflect_iff ..).mpr e)
    split
    next hs =>
      have hb : Bounded P (P X) := by
        have hb := h.bounded (i := 0) (j := 0) (by omega)
        simpa [block,shifts] using hb
      have he := h.constant hs.1
      have non : nonzero P := by
        apply (nonzero_iff_gcd_one P).mpr
        refine ⟨fun _ _ => Nat.one_dvd _,fun d hd => ?_⟩
        have gap := h.toBase.gap (built_one P X) hb h.lower_pos he hd
        have len := hd _ (build_id ((built_one P X).mul (built_shifts P C (letters l u)))
          (bounded_append.mpr ⟨hb,h.toBase.boundedS _⟩) (by
            rw [op_append,he,h.toBase.Ts,T_add,show -(letters l u:Int)+letters l u=0 by omega,T_zero]))
        rw [Nat.add_comm] at len
        rw [← hs.2]
        exact Nat.dvd_gcd len gap
      apply yes_class non
      intro m n ht
      exact (h.token_cases ht).resolve_right (fun hh => hc hh.2)
    next hs =>
      apply no_class
      intro hn
      have hu := (h.unit_slope hn).resolve_right hc
      have hg := h.constant hu
      exact hs ⟨hu,h.toBase.gcd_necessary (M := letters l u) (by rw [hg];exact .unit _) hn⟩

end ClockSpectra.Singleton
