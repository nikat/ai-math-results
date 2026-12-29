import ClockSpectra.GeneralSame
import ClockSpectra.ProfileCheck

/-! A singleton source above shifts by a positive integer k and by one.
All actions are in complemented coordinates. -/
namespace ClockSpectra.Singleton
open Same Opposite
variable {α : Type} {P : Table α} {X B C : α} {k M : Nat}

structure Base (P : Table α) (X B C : α) (k : Nat) : Prop where
  cover : ∀ i, i = X ∨ i = B ∨ i = C
  pos : 0 < k
  lower : P B = shifts P C k
  copy : P C = [C]

theorem Base.odd (h : Base P X B C k) : parity (P C) = true := by rw [h.copy]; rfl

theorem Base.step (h : Base P X B C k) (x : Bool) :
    sweep P (true ^^ x) (P C) = if x then P C else [] := by
  rw [h.copy]; cases x <;> simp [sweep,h.copy]

theorem Base.TC (h : Base P X B C k) : op P true (P C) = T 1 := by
  funext p i
  induction i generalizing p with
  | zero =>
    change (true ^^ ((true ^^ p 0) ^^ parity (P C))) = _
    simp [h.odd,T,digit]
  | succ i ih =>
    obtain ⟨x,q,rfl⟩ : ∃ x q, p = prepend x q := by
      refine ⟨p 0,shift p,?_⟩; funext j; cases j <;> rfl
    rw [op_step,h.step,T_step]
    cases x
    · change op P true [] q i = T 0 q i
      rw [op_nil,T_zero]
    · exact ih q

theorem Base.Ts (h : Base P X B C k) (n : Nat) :
    op P true (shifts P C n) = T n := by
  induction n with
  | zero => simp [shifts]
  | succ n ih =>
    rw [shifts_succ,op_append,h.TC,ih,T_add]
    congr 1; omega

theorem Base.TB (h : Base P X B C k) : op P true (P B) = T k := by rw [h.lower,h.Ts]

theorem Base.boundedC (h : Base P X B C k) : Bounded P (P C) := by
  refine ⟨1,fun xs => ?_⟩
  induction xs with
  | nil => rw [run,h.copy]; exact Nat.le_refl _
  | cons x xs ih =>
    obtain ⟨y,rfl⟩ : ∃ y, x = (true ^^ y) := ⟨true ^^ x,by simp⟩
    rw [run,h.step]
    cases y
    · simp
    · exact ih

theorem Base.boundedS (h : Base P X B C k) (n : Nat) : Bounded P (shifts P C n) := by
  induction n with
  | zero => exact (realizes_nil P).1
  | succ n ih => rw [shifts_succ]; exact bounded_append.mpr ⟨h.boundedC,ih⟩

theorem Base.boundedB (h : Base P X B C k) : Bounded P (P B) := by rw [h.lower]; exact h.boundedS _

theorem Base.shift_parity (h : Base P X B C k) (n : Nat) :
    parity (shifts P C n) = decide (n%2=1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [shifts_succ,parity_append,h.odd,ih]
    apply Bool.eq_iff_iff.mpr
    simp
    omega

theorem Base.shift_step (h : Base P X B C k) (x : Bool) (n : Nat) :
    sweep P (true ^^ x) (shifts P C n) = shifts P C ((x.toNat+n)/2) := by
  induction n generalizing x with
  | zero => cases x <;> rfl
  | succ n ih =>
    rw [shifts_succ,sweep_append,h.odd,h.step,Bool.xor_assoc,ih]
    cases x
    · simp [Nat.add_comm]
    · simp only [ite_true,Bool.true_xor,Bool.not_true,Bool.toNat_true,Bool.toNat_false,
        Bool.toNat_false]
      rw [show (1+(n+1))/2 = (0+n)/2+1 by omega,shifts_succ]

def Built (P : Table α) (n : Nat) (w : List α) := ∃ u : List α, u.length = n ∧ u.flatMap P = w

theorem Built.mul {n m : Nat} {w v : List α} (h : Built P n w) (hv : Built P m v) :
    Built P (n+m) (w ++ v) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := hv
  exact ⟨a++b,List.length_append,List.flatMap_append⟩

theorem built_one (P : Table α) (x : α) : Built P 1 (P x) := ⟨[x],rfl,by simp⟩

theorem built_shifts (P : Table α) (x : α) (n : Nat) :
    Built P n (shifts P x n) := ⟨List.replicate n x,List.length_replicate,rfl⟩

theorem build_id {w : List α} {n : Nat} (h : Built P n w) (hb : Bounded P w)
    (he : op P true w = id) : TokenLength P zero n := by
  obtain ⟨u,rfl,rfl⟩ := h
  obtain ⟨N,hN⟩ := hb
  refine ⟨u,rfl,stream_iff.mpr ⟨⟨N,fun _ _ => hN _⟩,?_⟩⟩
  intro p
  have eq := congrFun he (norm true p)
  simp only [op,norm_norm,id_eq] at eq
  funext j
  simpa [norm,add,zero] using congrFun eq j

theorem token_op {m : Mask} {w : List α} (h : Realizes P w m) :
    XorMode (op P true w) m := op_realizes true h

theorem identity_op {w : List α} (h : Realizes P w zero) : op P true w = id := by
  funext p j; simpa [add,zero] using congrFun (token_op h p) j

theorem Base.identity_needs (h : Base P X B C k) {w : List α} (hne : w ≠ [])
    (hid : Realizes P (w.flatMap P) zero) : X ∈ w := by
  apply Classical.byContradiction
  intro hx
  have aux (v : List α) (hv : X ∉ v) : ∃ n : Nat, v.length ≤ n ∧ op P true (v.flatMap P) = T n := by
    induction v with
    | nil => exact ⟨0,by simp,by simp⟩
    | cons a v ih =>
      simp only [List.mem_cons,not_or] at hv
      obtain ⟨n,hn,he⟩ := ih hv.2
      rw [List.flatMap_cons,op_append,he,List.length_cons]
      rcases h.cover a with rfl|rfl|rfl
      · exact (hv.1 rfl).elim
      · exact ⟨k+n,by have := h.pos; omega,by rw [h.TB,T_add]; congr 1⟩
      · exact ⟨1+n,by omega,by rw [h.TC,T_add]; congr 1⟩
  obtain ⟨n,hn,he⟩ := aux w hx
  have hz := T_faithful (he.symm.trans (identity_op hid))
  have := List.length_pos_iff.mpr hne
  omega

end ClockSpectra.Singleton
