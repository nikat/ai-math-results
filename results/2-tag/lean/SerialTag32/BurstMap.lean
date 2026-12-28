import SerialTag32.Burst

/-! Enumerate only meaningful keys. A matching key enables an entire
vector, with no per-column return trip to the key. -/
namespace SerialTag32.Burst
open Control Paired

def keys : Nat → Nat → List Bits
  | 0, r => [blanks r]
  | n+1, r => (keys n r).map (false :: ·) ++ (keys n r).map (true :: ·)

theorem distinct (n r : Nat) : (keys n r).Nodup := by
  induction n with
  | zero => simp [keys]
  | succ n ih =>
    have h (x : Bool) : ((keys n r).map (x::·)).Nodup :=
      List.Pairwise.map _ (by intro a b e eq;exact e (List.cons.inj eq).2) ih
    rw [keys,List.nodup_append]
    exact ⟨h _,h _,by simp⟩

theorem key (n r : Nat) (v : Bits) :
    v ∈ keys n r ↔ v.length = n+r ∧ v.drop n = blanks r := by
  induction n generalizing v with
  | zero => simp [keys];intro h;rw [h,blank_length]
  | succ n ih =>
    cases v with
    | nil => simp [keys,Nat.succ_add]
    | cons b bs => cases b <;> simp [keys,ih,Nat.succ_add]

def compare : Bits → Codeword
  | [] => []
  | b::bs => op true (if b then 10 else 5) ++ compareWord bs

theorem comparison (v x ys : Bits) (l : v.length = x.length) (pos : 0 < x.length)
    (a : Bool) {fr : Banks} (hf : high fr) (h : Ready (x ++ ys)) :
    play (compare v) (put fr (x ++ ys) a) = put fr (ys ++ x) (decide (v=x)) := by
  cases x with
  | nil => contradiction
  | cons b x =>
    cases v with
    | nil => contradiction
    | cons c v =>
      have e : evalBit (if c then 10 else 5) a b = decide (c=b) := by
        cases a <;> cases b <;> cases c <;> rfl
      have z := same (ys:=x ++ (ys ++ [b])) h (by simp;omega)
      rw [List.cons_append] at h ⊢
      rw [compare,play_append,pair true b a _ (by cases c <;> decide) hf _ h,e,
        Bool.true_and,List.append_assoc,compare_spec _ _ _ _ hf z (Nat.succ.inj l),
        List.append_assoc,List.singleton_append]
      simp

def wipe : Nat → Codeword
  | 0 => []
  | n+1 => op false 0 ++ clear n

theorem wiped (x y : Bits) (a : Bool) (pos : 0 < x.length)
    {fr : Banks} (hf : high fr) (h : Ready (x ++ y)) :
    play (wipe x.length) (put fr (x ++ y) a) = put fr (y ++ blanks x.length) false := by
  cases x with
  | nil => contradiction
  | cons b x =>
    have e : evalBit 0 a b = false := by cases a <;> cases b <;> rfl
    have z := same (ys:=x ++ (y ++ [false])) h (by simp;omega)
    rw [List.cons_append] at h ⊢
    rw [List.length_cons,wipe,play_append,pair false b a 0 (by decide) hf _ h,
      Bool.false_and,e,List.append_assoc,clear_spec _ _ _ hf z,List.append_assoc,
      List.singleton_append,blank_next];rfl

def fit (n : Nat) (v : Bits) := if v.length=n then v else blanks n

def scan (n : Nat) (F : Bits → Bits) : List Bits → Codeword
  | [] => wipe n
  | w::ws => compare w ++ (line (fit n (F w)) ++ scan n F ws)

theorem scan_spec (x y : Bits) (a : Bool) (F : Bits → Bits) (ws : List Bits)
    (ly : y.length=x.length) (pos : 0<x.length) (out : (F x).length=x.length)
    (distinct : ws.Nodup) (l : ∀ w ∈ ws, w.length=x.length)
    (pending : if x ∈ ws then y = blanks x.length else y = F x)
    {fr : Banks} (hf : high fr) (h : Ready (x ++ y)) :
    play (scan x.length F ws) (put fr (x ++ y) a) = put fr (F x ++ blanks x.length) false := by
  induction ws generalizing y a with
  | nil =>
    simp at pending
    rw [scan,wiped x y a pos hf h,pending]
  | cons w ws ih =>
    have z := same (ys:=y ++ x) h (by simp;omega)
    rw [scan,play_append,comparison _ _ _ (l _ (by simp)) pos _ hf h,play_append]
    obtain ⟨miss,d⟩ := List.nodup_cons.mp distinct
    have tail : ∀ u ∈ ws, u.length=x.length := fun u hu => l _ (by simp [hu])
    by_cases e : w=x
    · subst w
      simp only [List.mem_cons,true_or,ite_true] at pending
      subst y
      have r := line_hit (F x) x hf
      rw [out] at r
      rw [fit,ite_eq_left out,decide_eq_true rfl,r z]
      exact ih _ _ out d tail (by simp [miss]) (same h (by simp [out]))
    · have len : (fit x.length (F w)).length=y.length := by
        unfold fit;split <;> simp_all only [blank_length]
      rw [decide_eq_false e,line_miss _ _ _ len hf z]
      exact ih _ _ ly d tail (by simpa [Ne.symm e] using pending) h

def rom (n d : Nat) (F : Bits → Bits) :=
  walk n ++ scan n F (keys d (n-d))

def Short (d : Nat) (xs : Bits) := xs.drop d = blanks (xs.length-d)

theorem rom_spec (n d : Nat) (F : Bits → Bits) (xs : Bits) (l : xs.length=n)
    (b : (F xs).length=n) (hd : d ≤ n) (pos : 0<n) (short : Short d xs)
    {fr : Banks} (hf : high fr) (h : Ready (blanks n ++ xs)) :
    play (rom n d F) (put fr (blanks n ++ xs) false) = put fr (F xs ++ blanks n) false := by
  subst n
  have a := walk_spec _ _ false hf h
  rw [blank_length] at a
  rw [rom,play_append,a]
  have k : xs ∈ keys d (xs.length-d) := (key _ _ _).mpr ⟨by omega,short⟩
  exact scan_spec xs (blanks xs.length) false F _ (blank_length _) pos b (distinct _ _)
    (fun w e => by have := ((key _ _ _).mp e).1;omega)
    (by simp [k]) hf (same h (by simp))

end SerialTag32.Burst
