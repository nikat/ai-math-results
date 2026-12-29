import ClockSpectra.Delay
import ClockSpectra.Marks

/-!
# One marked source over two translating tokens

Products of the lower tokens act by one of two masks. Each section of
the marked token contains just one marked token, with lower products on
either side. The factors may change length and spelling indefinitely.
Tracking their two translation bits gives an exact state recurrence.
-/
namespace ClockSpectra
namespace Sandwich

variable {α : Type} {P : Table α} {R w u v : List α} {ν a b : Bool}

/-- The mask of a power of the lower translation. -/
private def wave (ν b : Bool) : Mask
  | 0 => b
  | _+1 => ν && b

private def Lower (P : Table α) (ν : Bool) (w : List α) (b : Bool) :=
  Translates P w (wave ν b)

private theorem empty (P : Table α) (ν : Bool) : Lower P ν [] false := by
  have h : wave ν false = zero := by
    funext n
    cases n <;> simp [wave,zero]
  rw [Lower,h]
  exact (realizes_nil P).2

private theorem root (h : Lower P ν u a) : parity u = a := h []

private theorem concat (hu : Lower P ν u a) (hv : Lower P ν v b) :
    Lower P ν (u ++ v) (a ^^ b) := by
  intro xs
  rw [run_append,parity_append,hu xs,hv (feed P u xs),feed_length]
  cases xs.length with
  | zero => rfl
  | succ => simp only [wave]; cases ν <;> simp

private theorem child (hu : Lower P ν u a) (x : Bool) :
    Lower P ν (sweep P x u) (ν && a) := by
  intro xs
  have h : parity (run P (sweep P x u) xs) = wave ν a (xs.length+1) := hu (x::xs)
  rw [h]
  cases xs.length <;> cases ν <;> rfl

/-- A physical word with exactly one distinguished middle factor. -/
private def Between (P : Table α) (ν : Bool) (R w : List α) (s : Bool × Bool) :=
  ∃ u v, w = (u ++ R) ++ v ∧ Lower P ν u s.1 ∧ Lower P ν v s.2

private theorem between_root {s} (hw : Between P ν R w s) :
    parity w = (s.1 ^^ parity R ^^ s.2) := by
  obtain ⟨u,v,rfl,hu,hv⟩ := hw
  rw [parity_append,parity_append,root hu,root hv]

private def update (ν : Bool) (d : Bool → Bool × Bool) (s : Bool × Bool) (x : Bool) :=
  let z := x ^^ s.1
  ((ν && s.1) ^^ (d z).1, (ν && s.2) ^^ (d z).2)

private theorem between_step (d : Bool → Bool × Bool)
    (hd : ∀ x, Between P ν R (sweep P x R) (d x)) {s} (hw : Between P ν R w s)
    (x : Bool) : Between P ν R (sweep P x w) (update ν d s x) := by
  obtain ⟨u,v,rfl,hu,hv⟩ := hw
  obtain ⟨l,r,hr,hl,ht⟩ := hd (x ^^ s.1)
  rw [sweep_append,sweep_append,root hu,hr]
  refine ⟨sweep P x u ++ l, r ++ sweep P (x ^^ parity (u ++ R)) v,
    by simp [List.append_assoc], concat (child hu x) hl, ?_⟩
  unfold update
  dsimp only
  rw [Bool.xor_comm (ν && s.2)]
  exact concat ht (child hv _)

private def state (ν : Bool) (d : Bool → Bool × Bool) (p : Mask) : Nat → Bool × Bool
  | 0 => (false,false)
  | n+1 => update ν d (state ν d p n) (p n)

private theorem run_snoc (P : Table α) (w : List α) (xs : List Bool) (x : Bool) :
    run P w (xs ++ [x]) = sweep P x (run P w xs) := by
  induction xs generalizing w with
  | nil => rfl
  | cons y ys ih => exact ih _

private theorem between_run (d : Bool → Bool × Bool)
    (hd : ∀ x, Between P ν R (sweep P x R) (d x)) (p : Mask) (i : Nat) :
    Between P ν R (run P R (history p i)) (state ν d p i) := by
  induction i with
  | zero =>
    exact ⟨[],[],by simp [history,run],empty _ _,empty _ _⟩
  | succ i ih =>
    have hh : history p (i+1) = history p i ++ [p i] := by
      unfold history
      rw [List.ofFn_succ_last]
      rfl
    rw [hh,run_snoc]
    exact between_step d hd ih _

/-- Shear is exactly the parity difference of the left and right section
exponents. Thus a marked source has opposite slopes on the two sides. -/
private theorem linear_source (hs : shear P R = true)
    (d : Bool → Bool × Bool) (hd : ∀ x, Between P ν R (sweep P x R) (d x)) :
    ∃ mode, Linear P R mode 1 := by
  let l : Bool → Bool := fun x => (d x).1
  let v : Bool → Bool := fun x => (d x).2
  have different : (l false ^^ l true) ≠ (v false ^^ v true) := by
    rw [shear,between_root (hd false),between_root (hd true)] at hs
    exact (by decide : ∀ a b c d e : Bool,
      ((a ^^ e ^^ b) ^^ (c ^^ e ^^ d)) = true → (a ^^ c) ≠ (b ^^ d)) _ _ _ _ _ hs
  let L : Mask → Mask := fun p i => (state ν d p i).1
  let W : Mask → Mask := fun p i => (state ν d p i).2
  exact ⟨_,Linear.of_sandwich ν (parity R) l v different L W (fun _ _ => rfl)
    (fun _ _ => rfl) (fun p i => between_root (between_run d hd p i))
    (fun _ _ => rfl) (fun _ _ => rfl)⟩

private theorem lower_product
    (lo : ∀ i, shear P (P i) = false → ∃ b, Lower P ν (P i) b)
    (ix : List α) (h : ∀ i ∈ ix, shear P (P i) = false) :
    ∃ b, Lower P ν (ix.flatMap P) b := by
  induction ix with
  | nil => exact ⟨_,empty _ _⟩
  | cons i ix ih =>
    obtain ⟨a,ha⟩ := lo i (h i (by simp))
    obtain ⟨b,hb⟩ := ih (fun j hj => h j (by simp [hj]))
    exact ⟨_,concat ha hb⟩

private theorem factor
    (lo : ∀ i, shear P (P i) = false → ∃ b, Lower P ν (P i) b)
    (hi : ∀ i, shear P (P i) = true → P i = R)
    (ix : List α) (h : mass (markWeight P) ix = 1) :
    ∃ s, Between P ν R (ix.flatMap P) s := by
  induction ix with
  | nil => simp at h
  | cons i ix ih =>
    rw [mass_cons] at h
    cases e : shear P (P i) with
    | false =>
      obtain ⟨a,ha⟩ := lo i e
      obtain ⟨s,u,v,hv,hu,hw⟩ := ih (by simpa [markWeight,e] using h)
      exact ⟨(a ^^ s.1,s.2),P i ++ u,v,by simp [hv,List.append_assoc],concat ha hu,hw⟩
    | true =>
      have hz : mass (markWeight P) ix = 0 := by simpa [markWeight,e] using h
      have hz' : ∀ j ∈ ix, shear P (P j) = false := by
        clear ih h
        induction ix with
        | nil => simp
        | cons j js ih =>
          rw [mass_cons,Nat.add_eq_zero_iff] at hz
          rw [List.forall_mem_cons]
          refine ⟨?_,ih hz.2⟩
          have x := hz.1
          cases hj : shear P (P j)
          · rfl
          · simp [markWeight,hj] at x
      obtain ⟨b,hb⟩ := lower_product lo ix hz'
      exact ⟨(false,b),[],ix.flatMap P, by simp [hi i e],empty _ _,hb⟩

private theorem contradiction_of_linear (hf : FullProjection P)
    (lo : ∀ i, shear P (P i) = false → ∃ b, Lower P ν (P i) b)
    (hi : ∀ i, shear P (P i) = true → P i = R)
    {mode : Bool} (hr : Linear P R mode 1) : False := by
  have each (i : α) : Linear P (P i) mode (markWeight P i) := by
    cases h : shear P (P i)
    · obtain ⟨b,hb⟩ := lo i h
      have hz : markWeight P i = 0 := by simp [markWeight,h]
      rw [hz]
      exact Linear.of_translates hb mode
    · have hz : markWeight P i = 1 := by simp [markWeight,h]
      rw [hz,hi i h]
      exact hr
  obtain ⟨m,⟨w,hw⟩,h₁,h₂⟩ := hf false true
  have ht := (realizes_step hw false).2
  rw [sweep_stripe] at ht
  have hs := Linear.tokens_zero each ht
  obtain ⟨b,hb⟩ := lower_product lo (stripe false w) (by
    intro i h
    have h0 := hs i h
    cases hi : shear P (P i)
    · rfl
    · simp [markWeight,hi] at h0)
  have h0 : b = m 1 := (hb []).symm.trans (ht [])
  have h1 : (ν && b) = m 2 := (hb [false]).symm.trans (ht [false])
  simp [h0,h₁,h₂] at h1

end Sandwich

open Sandwich

/-- One marked source over the identity and a lower translation by
a pulse or a constant cannot have full two-bit projection. -/
theorem one_mark_delay {P : Table (Fin 3)} (hf : FullProjection P) (hd : Diagonal P)
    (A B C : Fin 3) (cover : ∀ i, i = A ∨ i = B ∨ i = C)
    (ha : shear P (P A) = true) (hb : shear P (P B) = false)
    (hc : shear P (P C) = false) (hz : Translates P (P C) zero)
    (ν : Bool) (ht : Translates P (P B) (fun n => if n = 0 then true else ν)) : False := by
  have lo (i) (h : shear P (P i) = false) : ∃ b, Lower P ν (P i) b := by
    rcases cover i with rfl | rfl | rfl
    · simp [ha] at h
    · refine ⟨true,?_⟩
      have e : wave ν true = (fun n => if n = 0 then true else ν) := by
        funext n
        cases n <;> simp [wave]
      rwa [Lower,e]
    · refine ⟨false,?_⟩
      have e : wave ν false = zero := by funext n; cases n <;> simp [wave,zero]
      rwa [Lower,e]
  have hi (i) (h : shear P (P i) = true) : P i = P A := by
    rcases cover i with rfl | rfl | rfl
    · rfl
    · simp [hb] at h
    · simp [hc] at h
  have split (x : Bool) : ∃ s, Between P ν (P A) (sweep P x (P A)) s := by
    rw [sweep_stripe]
    apply factor lo hi
    rw [diagonal_mark_stripe hf ⟨A,ha⟩ hd]
    simp [markWeight,ha]
  obtain ⟨d,hd'⟩ := Classical.skolem.mp split
  obtain ⟨_,hr⟩ := linear_source ha d hd'
  exact contradiction_of_linear hf lo hi hr

end ClockSpectra
