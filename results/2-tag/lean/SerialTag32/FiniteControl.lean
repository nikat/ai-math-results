import SerialTag32.VectorMap

/-! A complete compilation of any fixed-width evolving controller with
one report flag and a read-only payload. Use the first shift of the
following period to compensate for the odd shift in the probe. -/
namespace SerialTag32
namespace FiniteControl
open Control Paired Loop Test

def Width (n : Nat) := ∃ j : Nat, n = 2^j

theorem ready {n : Nat} (h : Width n) (ys : Bits) (l : ys.length = 2*n) :
    Ready ys := by
  obtain ⟨j,e⟩ := h
  exact ⟨1+(1+j),by rw [dupLen,l,e,Nat.pow_add,Nat.pow_add 2 1 j]⟩

def phase (fr : Banks) (n : Nat) (xs : Bits) : Banks :=
  pack (Control.flip true fr) (false :: (duplicate (xs ++ blanks n) ++ [false])) (registers false)

def alignCode (n : Nat) : Codeword := (keep 12).masks ++ walk (n-1)

theorem align_spec {fr : Banks} (hf : high fr) (n : Nat) (hw : Width n)
    (xs : Bits) (h : xs.length+1 = n) :
    play (alignCode n) (phase fr n xs) = put fr (blanks n ++ false::xs) false := by
  let tailBits := duplicate (xs ++ blanks n) ++ [false]
  have len : Ring.Size (false :: tailBits) := by
    obtain ⟨j,e⟩ := hw
    refine ⟨1+(1+j),?_⟩
    rw [Nat.pow_add,Nat.pow_add 2 1 j]
    simp only [tailBits,List.length_cons,List.length_append,dupLen,blank_length,
      List.length_nil,Nat.pow_one]
    omega
  have go := run_gate true false false 12 (by decide) (high_flip hf true) tailBits len
  rw [Bool.true_and,Bool.xor_self,Bool.not_false,flip_twice,Bool.xor_self,
    flip_zero,preserve] at go
  have e : tailBits ++ [false] = duplicate (xs ++ (blanks n ++ [false])) := by
    simp only [tailBits,dupApp,List.append_assoc]
    rfl
  rw [e] at go
  have good := ready hw (xs ++ (blanks n ++ [false])) (by simp;omega)
  have lap := walk_spec _ _ false hf good
  rw [show xs.length = n-1 by omega,List.append_assoc (blanks n) [false] xs,
    List.singleton_append] at lap
  rw [alignCode,phase,play_append]
  exact (congrArg (play (walk (n-1))) go).trans lap

def machine (n : Nat) (F : Bits → Bits) : Routine :=
  routine (alignCode n ++ (Paired.replace n F ++ (keep 10).masks))

theorem cycle {fr : Banks} (hf : high fr) {n : Nat} (hw : Width n) (F : Bits → Bits)
    (xs ys : Bits) (a : Bool) (hx : xs.length + 1 = n) (hy : ys.length + 1 = n)
    (step : F (false :: xs) = a :: ys) :
    let p := machine n F
    let b := phase fr n xs
    check p b = a ∧
    (a = true → ∃ tail, output p b = fr ++ tail) ∧
    (a = false → next p b = phase fr n ys) := by
  have h := ready hw (blanks n ++ false::xs) (by simp;omega)
  have e : (F (false :: xs)).length = n := by rw [step]; exact hy
  have change := replace_spec n F (false::xs) hx e hf h
  rw [step,List.cons_append] at change
  have sz : Ring.Size (a :: a :: duplicate (ys ++ blanks n)) :=
    ready hw (a :: (ys ++ blanks n)) (by simp;omega)
  have load := loaded a (a :: duplicate (ys ++ blanks n)) sz hf false
  dsimp only [machine,routine,check,next,output] at load ⊢
  rw [play_append,align_spec hf n hw xs hx,play_append,change]
  exact ⟨load.1,load.2.1,fun e => by subst a; exact load.2.2 rfl⟩

/-- The control bits can themselves carry a result. This stronger
readback statement uses the one-position displacement at the test. -/
theorem readback {fr : Banks} (hf : high fr) {n : Nat} (hw : Width n) (F : Bits → Bits)
    (xs ys : Bits) (hx : xs.length + 1 = n) (hy : ys.length + 1 = n)
    (step : F (false :: xs) = true :: ys) {data : List Cell}
    (out : ∀ d v, (d,v) ∈ output (machine n F) (phase fr n xs) → unpack d data = v) :
    (Ring.decode (toggled true (unpack 512 data))).tail =
       duplicate (ys ++ blanks n) ++ [true] := by
  have h := ready hw (blanks n ++ false::xs) (by simp;omega)
  have e : (F (false :: xs)).length = n := by rw [step]; exact hy
  have change := replace_spec n F (false::xs) hx e hf h
  rw [step,List.cons_append] at change
  let v := true :: duplicate (ys ++ blanks n)
  have sz : Ring.Size (true :: v) :=
    ready hw (true :: (ys ++ blanks n)) (by simp;omega)
  have sz' : Ring.Size (v ++ [true]) := by simpa [Ring.Size] using sz
  have go := run_gate true false true 10 (by decide) hf v sz
  rw [Bool.true_and,Bool.xor_self,Bool.not_false,Control.load] at go
  change play (keep 10).masks (put fr (true :: (ys ++ blanks n)) false) = _ at go
  dsimp only [machine,routine,output] at out
  rw [play_append,align_spec hf n hw xs hx,play_append,change,go,probe,
    fire_probe _ (high_flip hf true)] at out
  have q : selectedEnd (digit false 2) false (registers true) = true := rfl
  rw [q] at out
  have u := out 512 (toggled true (Ring.encode (v ++ [true]))) (by simp)
  rw [u,Ring.compose,Bool.xor_self,show ∀ b, toggled false b = b by intro b;simp [toggled],
    Ring.decode_encode _ sz']
  rfl

end FiniteControl
end SerialTag32
