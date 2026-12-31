import ClockSpectra.BlockGrowth
import ClockSpectra.ProfileGrowthBase

/-!
# A finite trail forcing an unbounded sequence of prefixes

If one block maps a word u to u ++ v, the next block extends it by the
section of v at the output of u. A closed set of pairs (v, output)
with nonempty words ensures that this continues indefinitely.
-/
namespace ClockSpectra.Profile.Growth

variable {g : Pair} {w v p : Word}

private theorem root_join (g : Pair) (a b : Word) :
    root g (a ++ b) = (root g a ^^ root g b) := by
  induction a with
  | nil => simp [root]
  | cons i a ih => simp [root,ih]

theorem out_join (g : Pair) (u v p : Word) :
    out g (u ++ v) p = out g v (out g u p) := by
  induction p generalizing u v with
  | nil => rfl
  | cons x p ih =>
    simp only [out,child_join,root_join,ih,Bool.xor_assoc]

def tokens (g : Pair) : BlockAction Bool where
  R := image g
  O := out g
  init _ := rfl
  empty p := by induction p with
    | nil => rfl
    | cons i p ih => exact ih
  seq := image_seq g
  join := image_join g
  pass := out_join g

def trail (g : Pair) (w v p : Word) : Bool := (tokens g).trail w v p 12

theorem trail_sound (h : trail g w v p = true) : ¬limited g :=
  fun lim => (tokens g).trail_sound h (lim w)

end ClockSpectra.Profile.Growth
