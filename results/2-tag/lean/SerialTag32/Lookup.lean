import SerialTag32.Paired

/-! Truth-table synthesis on a paired ring. This construction prioritizes
correctness, not the asymptotics of the separate row-lookup circuit.
All generated commands are independent of the runtime bits. -/
namespace SerialTag32
namespace Paired
open Control

def testBit (b : Bool) := if b then 8 else 4

theorem bitMatch (a b x : Bool) : evalBit (testBit b) a x = (a && decide (b = x)) := by
  cases a <;> cases b <;> cases x <;> rfl

def compareWord : Bits → Codeword
  | [] => []
  | b :: w => op true (testBit b) ++ compareWord w

theorem compare_spec (w xs rest : Bits) (a : Bool) {fr : Banks} (hf : high fr)
    (h : Ready (xs ++ rest)) (eq : w.length = xs.length) :
    play (compareWord w) (put fr (xs ++ rest) a) =
      put fr (rest ++ xs) (a && decide (w = xs)) := by
  induction w generalizing xs rest a with
  | nil =>
    have e := List.eq_nil_of_length_eq_zero eq.symm
    subst xs; simp [compareWord,play]
  | cons b w ih =>
    cases xs with
    | nil => simp at eq
    | cons x xs =>
      have hj : testBit b < 16 := by cases b <;> decide
      have hz : Ready (xs ++ (rest ++ [x])) := same h (by simp;omega)
      rw [compareWord,play_append,List.cons_append,pair true x a _ hj hf (xs ++ rest) h,
        Bool.true_and,bitMatch,List.append_assoc,ih _ _ _ hz (Nat.succ.inj eq)]
      simp [List.cons.injEq,Bool.and_assoc]

/-- Examine a single row, OR it into the first bit and align again. -/
def rowCode (n : Nat) (w : Bits) :=
  op true 15 ++ (compareWord w ++ (op false 14 ++ (walk n ++ (write ++ walk n))))

theorem one_row (w xs : Bits) (b a : Bool) {fr : Banks} (hf : high fr)
    (h : Ready (b :: xs)) (eq : w.length = xs.length) :
    play (rowCode xs.length w) (put fr (b :: xs) a) =
      put fr ((b || decide (w = xs)) :: xs) false := by
  have h1 : Ready (xs ++ [b]) := same h (by simp)
  have h2 : Ready (xs ++ [false]) := same h (by simp)
  have h3 : Ready (false :: xs) := same h rfl
  have h4 : Ready (xs ++ [b || decide (w = xs)]) := same h (by simp)
  have yes : evalBit 15 a b = true := by cases a <;> cases b <;> rfl
  have orBit (c : Bool) : evalBit 14 c b = (b || c) := by cases b <;> cases c <;> rfl
  unfold rowCode
  rw [play_append,pair true b a 15 (by decide) hf xs h,yes,Bool.true_and,
    play_append,compare_spec _ _ _ _ hf h1 eq,Bool.true_and,List.singleton_append,
    play_append,pair false b _ 14 (by decide) hf xs h,orBit,Bool.false_and,
    play_append,walk_spec _ _ _ hf h2,List.singleton_append,
    play_append,write_pair _ hf _ h3,walk_spec _ _ _ hf h4,List.singleton_append]

def table (n : Nat) : List Bits → Codeword
  | [] => op true 0 ++ walk n
  | w::ws => rowCode n w ++ table n ws

theorem table_spec (rows : List Bits) (xs : Bits) (b a : Bool) {fr : Banks} (hf : high fr)
    (h : Ready (b :: xs)) (eq : ∀ w ∈ rows, w.length = xs.length) :
    play (table xs.length rows) (put fr (b :: xs) a) =
      put fr ((b || decide (xs ∈ rows)) :: xs) false := by
  induction rows generalizing b a with
  | nil =>
    have h1 : Ready (xs ++ [b]) := same h (by simp)
    have e : evalBit 0 a b = false := by cases b <;> cases a <;> rfl
    rw [table,play_append,pair true b a 0 (by decide) hf xs h,e,Bool.true_and,
      walk_spec _ _ _ hf h1]
    simp
  | cons w ws ih =>
    have h' : Ready ((b || decide (w = xs)) :: xs) := same h rfl
    rw [table,play_append,one_row _ _ _ _ hf h (eq w (by simp)),
      ih _ _ h' (fun x hx => eq x (by simp [hx]))]
    simp [Bool.or_assoc,eq_comm]

def words : Nat → List Bits
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

theorem enumerated (n : Nat) (xs : Bits) : xs ∈ words n ↔ xs.length = n := by
  induction n generalizing xs with
  | zero => simp [words]
  | succ n ih =>
    cases xs with
    | nil => simp [words]
    | cons x xs => cases x <;> simp [words,ih]

def lookup (n : Nat) (f : Bits → Bool) := table n ((words n).filter f)

theorem lookup_spec (f : Bits → Bool) (xs : Bits) (a : Bool) {fr : Banks} (hf : high fr)
    (h : Ready (false :: xs)) :
    play (lookup xs.length f) (put fr (false :: xs) a) = put fr (f xs :: xs) false := by
  have len : ∀ w ∈ (words xs.length).filter f, w.length = xs.length := by
    intro w hw
    exact (enumerated _ _).mp (List.mem_filter.mp hw).1
  rw [lookup,table_spec _ _ _ _ hf h len]
  simp [enumerated]

end Paired
end SerialTag32
