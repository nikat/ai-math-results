import ClockSpectra.GeneralSameDefs

/-! A vanishing central gap forces doubling, already on positive
physical words. No simultaneous choice of local inputs is assumed. -/
namespace ClockSpectra.Same
open Opposite
variable {α : Type} {P : Table α} {X Y E : α} {s : Bool} {b : Shape}

theorem Data.shift_parity (h : Data P X Y E s b) (i : Nat) :
    parity (shifts P Y i) = decide (i % 2 = 1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [shifts_succ,parity_append,h.odd,ih]
    apply Bool.eq_iff_iff.mpr
    simp
    omega

theorem Data.shift_step (h : Data P X Y E s b) (x : Bool) (i : Nat) :
    sweep P (s ^^ x) (shifts P Y i) = shifts P Y ((x.toNat+i)/2) := by
  induction i generalizing x with
  | zero => cases x <;> rfl
  | succ i ih =>
    rw [shifts_succ,sweep_append,h.odd,h.lower,Bool.xor_assoc,ih]
    cases x
    · simp [Nat.add_comm]
    · simp only [ite_true,Bool.true_xor,Bool.not_true,Bool.toNat_true,Bool.toNat_false]
      rw [show (1+(i+1))/2 = (0+i)/2+1 by omega,shifts_succ]

private theorem even (h : Data P X Y E s b) (hd : b.d (parity (P X)) = 0)
    {i j : Nat} (eq : j+i = b.m) : parity (block P X Y i j) = false := by
  rw [block,parity_append,parity_append,h.shift_parity,h.shift_parity]
  have he := b.gap_parity (parity (P X))
  rw [hd] at he
  cases hr : parity (P X) <;> rw [hr] at he <;> by_cases hi : i%2 = 1 <;>
    by_cases hj : j%2 = 1 <;> simp [digit,hi,hj] at he ⊢ <;> omega

private theorem count (r : Bool) (hd : b.d r = 0)
    {i j : Nat} (eq : j+i = b.m) :
    (b.u + ((b.z ^^ r).toNat + j)/2) +
    (((b.z ^^ decide (i%2 = 1)).toNat + i)/2 + b.l) = b.m := by
  unfold Shape.d Shape.A Shape.B at hd
  cases hz : b.z <;> cases r <;> by_cases hi : i%2 = 1 <;> simp [hz] at hd <;>
    simp [hi] <;> omega

private theorem doubling (h : Data P X Y E s b) (hd : b.d (parity (P X)) = 0)
    {i j : Nat} (eq : j+i = b.m) :
    ∃ (x : Bool) (I J : Nat), J+I = b.m ∧
      sweep P x (block P X Y i j) = block P X Y I J ++ block P X Y I J := by
  let x := b.z ^^ decide (i%2 = 1)
  have he : (x ^^ decide (i%2 = 1)) = b.z := by simp [x]
  have dec := count _ hd eq
  refine ⟨s ^^ x,_,_,dec,?_⟩
  rw [block,sweep_append,sweep_append,h.shift_step,parity_append,
      h.shift_parity,Bool.xor_assoc,h.upper,Bool.xor_assoc s x,← Bool.xor_assoc
      x (decide (i % 2 = 1)) (parity (P X)), he, h.shift_step,ite_eq_left_iff.mpr (by simp)]
  let I := (x.toNat+i)/2 + b.l
  let J := b.u + ((b.z ^^ parity (P X)).toNat+j)/2
  have merge : shifts P Y b.m = shifts P Y J ++ shifts P Y I := by
    rw [← shifts_add, show J+I=b.m from dec]
  unfold pairBlock
  rw [merge]
  simp only [block,I,J,shifts_add,List.append_assoc,x]

private theorem copies {w v : List α} {x : Bool} (he : parity w = false)
    (h : sweep P x w = v ++ v) (n : Nat) :
    sweep P x ((List.replicate n w).flatten) = (List.replicate (2*n) v).flatten := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,List.replicate_succ,List.flatten_cons,sweep_append,he,
      Bool.xor_false,h,ih,List.replicate_succ,List.replicate_succ]
    simp [List.append_assoc]


theorem Data.bounded_shift (h : Data P X Y E s b) (n : Nat) : Bounded P (shifts P Y n) := by
  have base : Bounded P (P Y) := by
    have stay (xs) : run P (P Y) xs = P Y ∨ run P (P Y) xs = [] := by
      induction xs with
      | nil => exact .inl rfl
      | cons x xs ih =>
        obtain ⟨y,rfl⟩ : ∃ y, x = (s ^^ y) := ⟨s ^^ x,by simp⟩
        rw [run,h.lower]
        cases y
        · exact .inr (run_nil_word P xs)
        · exact ih
    exact ⟨(P Y).length,fun xs => by rcases stay xs with h|h <;> simp [h]⟩
  induction n with
  | zero => exact (realizes_nil P).1
  | succ n ih => rw [shifts_succ]; exact bounded_append.mpr ⟨base,ih⟩

theorem Data.unbounded (h : Data P X Y E s b) (hd : b.d (parity (P X)) = 0) :
    ¬Bounded P (P X) := by
  intro hx
  have hb : Bounded P (block P X Y 0 b.m) :=
    bounded_append.mpr ⟨bounded_append.mpr ⟨h.bounded_shift _,hx⟩,h.bounded_shift _⟩
  obtain ⟨B,hB⟩ := hb
  have paths (n : Nat) : ∃ (xs : List Bool) (i j : Nat), j+i=b.m ∧
      run P (block P X Y 0 b.m) xs =
      (List.replicate (2^n) (block P X Y i j)).flatten := by
    induction n with
    | zero => exact ⟨[],0,b.m,rfl,by simp [run]⟩
    | succ n ih =>
      obtain ⟨xs,i,j,he,hr⟩ := ih
      obtain ⟨x,I,J,hj,hs⟩ := doubling h hd he
      have step (w : List α) (ys : List Bool) :
          run P w (ys ++ [x]) = sweep P x (run P w ys) := by
        induction ys generalizing w with
        | nil => rfl
        | cons y ys ih' => exact ih' _
      exact ⟨xs++[x],I,J,hj,by rw [step,hr,copies (even h hd he) hs,Nat.pow_succ,Nat.mul_comm]⟩
  obtain ⟨xs,i,j,_,he⟩ := paths B
  have len (k : Nat) : k ≤ (List.replicate k (block P X Y i j)).flatten.length := by
    have hp := List.length_pos_iff.mpr h.nonempty
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      rw [List.replicate_succ,List.flatten_cons,List.length_append,block_length]
      omega
  specialize hB xs
  rw [he] at hB
  exact Nat.not_le.mpr Nat.lt_two_pow_self (Nat.le_trans (len _) hB)

theorem Data.zero_case (h : Data P X Y E s b) (hd : b.d (parity (P X)) = 0)
    {m : Mask} {k : Nat} (ht : TokenLength P m k) : m = zero := by
  obtain ⟨w,_,hw⟩ := ht
  have lower (u : List α) (hb : Bounded P (u.flatMap P)) :
      ∃ n : Int, op P s (u.flatMap P) = T n := by
    induction u with
    | nil => exact ⟨0,by simp⟩
    | cons i u ih =>
      rw [List.flatMap_cons] at hb ⊢
      obtain ⟨hi,hb⟩ := bounded_append.mp hb
      obtain ⟨n,he⟩ := ih hb
      rw [op_append,he]
      rcases h.cover i with rfl|rfl|rfl
      · exact (h.unbounded hd hi).elim
      · exact ⟨_,by rw [h.lower_op,T_add]⟩
      · exact ⟨n,by rw [h.erase,op_nil,left_id]⟩
  obtain ⟨n,hn⟩ := lower w hw.1
  have hx := op_realizes s hw
  rw [hn] at hx
  have hz := ((Grade.unit n).translation hx).1
  have he := hx zero
  rw [hz,T_zero] at he
  funext i
  simpa [add,zero] using (congrFun he i).symm

end ClockSpectra.Same
