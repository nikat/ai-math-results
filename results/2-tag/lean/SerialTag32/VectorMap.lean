import SerialTag32.Lookup

/-! Multiple outputs followed by clearing the old state. The front
banks are untouched by a complete use of the paired circuit. -/
namespace SerialTag32
namespace Paired
open Control

abbrev FunBit := Bits → Bool
def blanks (n : Nat) := List.replicate n false
@[simp] theorem blank_length (n : Nat) : (blanks n).length = n := List.length_replicate
theorem blank_next (n : Nat) : blanks (n+1) = false :: blanks n := List.replicate_succ

def outputs (fs : List FunBit) (xs : Bits) : Bits := fs.map (· xs)

def many (n tail : Nat) : List FunBit → Codeword
  | [] => []
  | f::fs =>
    lookup (fs.length+n+tail) (fun w => f ((w.drop fs.length).take n)) ++
    (walk 1 ++ many n (tail+1) fs)

theorem many_spec (fs : List FunBit) (xs rest : Bits) {fr : Banks}
    (hf : high fr) (h : Ready (blanks fs.length ++ xs ++ rest)) :
    play (many xs.length rest.length fs) (put fr (blanks fs.length ++ xs ++ rest) false) =
      put fr (xs ++ rest ++ outputs fs xs) false := by
  induction fs generalizing rest with
  | nil => simp [many,blanks,outputs,play]
  | cons f fs ih =>
    let val := blanks fs.length ++ xs ++ rest
    have first : Ready (false :: val) := by
      simpa only [List.length_cons,blank_next,List.cons_append] using h
    have done : Ready ([f xs] ++ val) := same first rfl
    have enough : Ready (blanks fs.length ++ xs ++ (rest ++ [f xs])) :=
      same first (by simp [val];omega)
    have e : fs.length+xs.length+rest.length = val.length := by simp [val,Nat.add_assoc]
    have cut : (val.drop fs.length).take xs.length = xs := by
      unfold val
      have a := List.drop_left (l₁ := blanks fs.length) (l₂ := xs ++ rest)
      rw [blank_length] at a
      rw [List.append_assoc,a,List.take_left]
    have step := walk_spec [f xs] val false hf done
    simp only [List.length_cons,List.length_nil,List.singleton_append] at step
    rw [many,e,play_append,List.length_cons,blank_next,List.cons_append,List.cons_append,
      lookup_spec _ val false hf first,cut,play_append,
      step]
    unfold val
    rw [List.append_assoc (blanks fs.length ++ xs) rest [f xs]]
    have len : rest.length + 1 = (rest ++ [f xs]).length := by simp
    rw [len,ih _ enough]
    simp [outputs,List.append_assoc]

def fields (n : Nat) (F : Bits → Bits) : List FunBit :=
  (List.range n).map fun i xs => (F xs)[i]?.getD false

@[simp] theorem fields_length (n : Nat) (F : Bits → Bits) :
    (fields n F).length = n := by simp [fields]

theorem fields_spec (n : Nat) (F : Bits → Bits) (xs : Bits) (h : (F xs).length = n) :
    outputs (fields n F) xs = F xs := by
  apply List.ext_getElem
  · simp [outputs,h]
  · intro i hi hj
    simp [outputs,fields,List.getElem?_eq_getElem hj]

def replace (n : Nat) (F : Bits → Bits) :=
  many n 0 (fields n F) ++ clear n

theorem replace_spec (n : Nat) (F : Bits → Bits) (xs : Bits) (a : xs.length = n)
    (b : (F xs).length = n) {fr : Banks} (hf : high fr) (h : Ready (blanks n ++ xs)) :
    play (replace n F) (put fr (blanks n ++ xs) false) =
      put fr (F xs ++ blanks n) false := by
  have eq := many_spec (fields n F) xs [] hf
  simp only [fields_length,List.append_nil,List.length_nil,fields_spec _ _ _ b,a] at eq
  have ready : Ready (xs ++ F xs) := same h (by simp [b];omega)
  have c := clear_spec xs (F xs) false hf ready
  rw [a] at c
  rw [replace,play_append,eq h,c]
  rfl

end Paired
end SerialTag32
