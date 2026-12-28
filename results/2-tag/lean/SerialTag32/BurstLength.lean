import SerialTag32.BurstUniversal

/-! Count actual selections. No evaluation of an exponential list or
iteration of a machine on sample inputs is used. -/
namespace SerialTag32.Burst
open Control Paired

theorem paths (n : Nat) :
    (walk n).length = 8*n ∧ (clear n).length = 8*n ∧ (Raw.skip n).length = 4*n := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    rw [walk,clear,Raw.skip,List.length_append,List.length_append,List.length_append,
      show (op true 12).length=8 by rfl, show (op false 12).length=8 by rfl,
      show (keep 12).masks.length=4 by rfl,ih.1,ih.2.1,ih.2.2]
    omega

theorem line_len (bs : Bits) : (line bs).length ≤ 8*bs.length := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    have e : (if b then gate else op true 12).length ≤ 8 := by cases b <;> decide
    rw [line,List.length_append,List.length_cons];omega

theorem comparison_len (bs : Bits) : (compare bs).length ≤ 14*bs.length := by
  have h (ws : Bits) : (compareWord ws).length ≤ 14*ws.length := by
    induction ws with
    | nil => exact Nat.le_refl _
    | cons b ws ih =>
      have e : (op true (testBit b)).length ≤ 14 := by cases b <;> decide
      rw [compareWord,List.length_append,List.length_cons];omega
  cases bs with
  | nil => exact Nat.le_refl _
  | cons b bs =>
    have e : (op true (if b then 10 else 5)).length ≤ 14 := by cases b <;> decide
    rw [compare,List.length_append,List.length_cons];have := h bs;omega

theorem lookup_len (n d : Nat) (hd : d ≤ n) (F : Bits → Bits) :
    (rom n d F).length ≤ 16*n + 22*(2^d*n) := by
  have a (ws : List Bits) (l : ∀ w ∈ ws, w.length=n) :
      (scan n F ws).length ≤ 8*n+22*(ws.length*n) := by
    induction ws with
    | nil =>
      cases n with
      | zero => exact Nat.le_refl _
      | succ n =>
        rw [scan,wipe,List.length_append,show (op false 0).length=8 by rfl,
          (paths n).2.1,List.length_nil,Nat.zero_mul];omega
    | cons w ws ih =>
      have e := comparison_len w
      rw [l _ (by simp)] at e
      have b := line_len (fit n (F w))
      have f : (fit n (F w)).length = n := by unfold fit;split <;> simp_all only [blank_length]
      rw [f] at b
      specialize ih (fun w h => l w (by simp [h]))
      rw [scan,List.length_append,List.length_append,List.length_cons,Nat.succ_mul ws.length n];omega
  have b (d r : Nat) : (keys d r).length = 2^d := by
    induction d <;> simp [keys,Nat.pow_succ,Nat.mul_two, *]
  have h := a (keys d (n-d)) (fun w e => by have := ((key _ _ _).mp e).1;omega)
  rw [b] at h
  rw [rom,List.length_append,(paths n).1];omega

theorem wiring (n i j H : Nat) (hi : n+i ≤ H) (hj : 2*n+j ≤ 3*H) :
    (Raw.liftBits n i j).length ≤ n*(64*(H+1)) ∧
    (Raw.lowerBits n i j).length ≤ n*(128*(H+1)) := by
  induction n generalizing i j with
  | zero => simp [Raw.liftBits,Raw.lowerBits]
  | succ n ih =>
    have a := (ih (i+1) (j+1) (by omega) (by omega)).1
    have b := (ih (i+1) (j+2) (by omega) (by omega)).2
    rw [Raw.liftBits,Raw.lowerBits,Raw.toPair,Raw.toSingle,Raw.single]
    have skip (k : Nat) := (paths k).2.2
    simp only [List.length_append,skip,show Paired.write.length=6 by rfl,
      show (Control.drop 10).masks.length=9 by rfl,show (op false 10).length=13 by rfl,
      show (Control.drop 12).masks.length=4 by rfl,Nat.succ_mul n]
    omega

theorem synth_len (n d : Nat) (hd : d ≤ n) (F : Bits → Bits) :
    (synthesize n d F).length ≤ 192*(n*n)+216*n+22*(2^d*n) := by
  have a := (wiring n 0 n n (by omega) (by omega)).1
  have b := (wiring n 0 (n-1) n (by omega) (by omega)).2
  rw [Nat.mul_left_comm n 64,Nat.mul_succ] at a
  rw [Nat.mul_left_comm n 128,Nat.mul_succ] at b
  have := lookup_len n d hd F
  rw [synthesize,Raw.prepare,List.length_append,List.length_append,List.length_append,(paths _).2.2]
  omega

set_option maxRecDepth 5000 in
theorem program_len (n d : Nat) (hd : d ≤ n) (L : Assembly.Logic) :
    (compile n d L).body.length+2 ≤ 576*(n*n)+696*n+66*(2^d*n)+2048 := by
  have a := synth_len n d hd L.before
  have b := synth_len n d hd L.between
  have c := synth_len n d hd L.after
  have skip (k : Nat) := (paths k).2.2
  have cost : (BytePort.program 8).length+(Capacity.program Capacity.masks).length+
      (keep 10).masks.length+2 ≤ 2048 := by decide
  simp only [compile,Test.routine,core,preload,Device.invoke,List.length_append,skip]
  omega

end SerialTag32.Burst
