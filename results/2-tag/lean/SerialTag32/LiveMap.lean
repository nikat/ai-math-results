import SerialTag32.LiveGates

/-! Every enabled and disabled row returns to the register invariant. -/
namespace SerialTag32.Live
open Space Paired Control Burst
variable {B : Nat}

theorem comparePeak (v x ys : Bits) (l : v.length=x.length) (pos : 0<x.length)
    (a : Bool) {fr : Banks} (hf : high fr) (h : Ready (x ++ ys))
    (cap : dataSize fr+2*(x ++ ys).length+5 ≤ B) :
    Peak (2^128*B) (Burst.compare v) (put fr (x ++ ys) a) := by
  cases x with
  | nil => contradiction
  | cons b x =>
    cases v with
    | nil => contradiction
    | cons c v =>
      rw [List.cons_append] at h cap ⊢
      rw [Burst.compare]
      apply Peak.append (pairUnit (by cases c <;> decide) cap)
      rw [pair true b a _ (by cases c <;> decide) hf _ h,List.append_assoc]
      apply compareWord _ _ _ _ hf (same h (by simp;omega)) (Nat.succ.inj l)
      simp at cap ⊢;omega

theorem line_hit (bs rest : Bits) {fr : Banks} (hf : high fr) (h : Ready (blanks bs.length ++ rest))
    (cap : dataSize fr+2*(blanks bs.length ++ rest).length+5 ≤ B) :
    Peak (2^128*B) (line bs) (put fr (blanks bs.length ++ rest) true) := by
  induction bs generalizing rest with
  | nil => exact pairUnit (by decide) cap
  | cons b bs ih =>
    rw [List.length_cons,blank_next,List.cons_append] at h cap ⊢
    have z := same (ys:=blanks bs.length ++ (rest ++ [b])) h (by simp;omega)
    have a : play (if b then gate else op true 12)
        (put fr (false :: (blanks bs.length ++ rest)) true) =
        put fr ((blanks bs.length ++ rest) ++ [b]) true := by
      cases b
      · exact pair true false true 12 (by decide) hf _ h
      · exact emit true false (by simp) hf _ h
    rw [line]
    apply Peak.append (pairUnit (by cases b <;> decide) cap)
    rw [a,List.append_assoc];apply ih _ z;simp at cap ⊢;omega

theorem line_miss (bs xs rest : Bits) (l : bs.length = xs.length)
    {fr : Banks} (hf : high fr) (h : Ready (xs ++ rest))
    (cap : dataSize fr+2*(xs ++ rest).length+5 ≤ B) :
    Peak (2^128*B) (line bs) (put fr (xs ++ rest) false) := by
  induction bs generalizing xs rest with
  | nil => exact pairUnit (by decide) cap
  | cons b bs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [List.cons_append] at h cap ⊢
      have z := same (ys:=xs ++ (rest ++ [x])) h (by simp;omega)
      have a : play (if b then gate else op true 12) (put fr (x :: (xs ++ rest)) false) =
          put fr ((xs ++ rest) ++ [x]) false := by
        cases b
        · simp only [Bool.false_eq_true,ite_false];rw [pair true x false 12 (by decide) hf _ h,preserve,Bool.true_and]
        · exact emit false x (by simp) hf _ h
      rw [line]
      apply Peak.append (pairUnit (by cases b <;> decide) cap)
      rw [a,List.append_assoc];apply ih _ _ (Nat.succ.inj l) z;simp at cap ⊢;omega

theorem scan_peak (x y : Bits) (a : Bool) (F : Bits → Bits) (ws : List Bits)
    (ly : y.length=x.length) (pos : 0<x.length) (out : (F x).length=x.length)
    (distinct : ws.Nodup) (l : ∀ w ∈ ws, w.length=x.length)
    (pending : if x ∈ ws then y = blanks x.length else y = F x)
    {fr : Banks} (hf : high fr) (h : Ready (x ++ y))
    (cap : dataSize fr+2*(x ++ y).length+5 ≤ B) :
    Peak (2^128*B) (Burst.scan x.length F ws) (put fr (x ++ y) a) := by
  induction ws generalizing y a with
  | nil =>
    cases x with
    | nil => contradiction
    | cons b x =>
      rw [List.cons_append] at h cap ⊢
      rw [Burst.scan,List.length_cons,wipe]
      apply Peak.append (pairUnit (by decide) cap)
      rw [pair false b a 0 (by decide) hf _ h,List.append_assoc]
      apply clear _ _ _ hf (same h (by simp;omega));simp at cap ⊢;omega
  | cons w ws ih =>
    have z := same (ys:=y ++ x) h (by simp;omega)
    rw [Burst.scan]
    apply Peak.append (comparePeak _ _ _ (l _ (by simp)) pos _ hf h cap)
    rw [comparison _ _ _ (l _ (by simp)) pos _ hf h]
    obtain ⟨miss,d⟩ := List.nodup_cons.mp distinct
    have tail : ∀ u ∈ ws, u.length=x.length := fun u hu => l _ (by simp [hu])
    by_cases e : w=x
    · subst w
      simp only [List.mem_cons,true_or,ite_true] at pending
      subst y
      have r := Burst.line_hit (F x) x hf
      have p := line_hit (B:=B) (F x) x hf
      rw [out] at p
      rw [out] at r
      rw [fit,ite_eq_left out,decide_eq_true rfl]
      apply Peak.append (p z (by simp at cap ⊢;omega))
      rw [r z]
      exact ih _ _ out d tail (by simp [miss]) (same h (by simp [out])) (by simp [out] at cap ⊢;omega)
    · have len : (fit x.length (F w)).length=y.length := by
        unfold fit;split <;> simp_all only [blank_length]
      rw [decide_eq_false e]
      apply Peak.append (line_miss _ _ _ len hf z (by simp at cap ⊢;omega))
      rw [Burst.line_miss _ _ _ len hf z]
      exact ih _ _ ly d tail (by simpa [Ne.symm e] using pending) h cap

theorem rom_peak (n d : Nat) (F : Bits → Bits) (xs : Bits) (l : xs.length=n)
    (b : (F xs).length=n) (hd : d ≤ n) (pos : 0<n) (short : Short d xs)
    {fr : Banks} (hf : high fr) (h : Ready (blanks n ++ xs))
    (cap : dataSize fr+2*(blanks n ++ xs).length+5 ≤ B) :
    Peak (2^128*B) (rom n d F) (put fr (blanks n ++ xs) false) := by
  subst n
  have a := walk_spec _ _ false hf h
  rw [blank_length] at a
  have w := walk _ _ false hf h cap
  rw [blank_length] at w
  rw [rom];apply Peak.append w;rw [a]
  have k : xs ∈ keys d (xs.length-d) := (key _ _ _).mpr ⟨by omega,short⟩
  exact scan_peak xs (blanks xs.length) false F _ (blank_length _) pos b (distinct _ _)
    (fun w e => by have := ((key _ _ _).mp e).1;omega)
    (by simp [k]) hf (same h (by simp)) (by simpa using cap)


end SerialTag32.Live
