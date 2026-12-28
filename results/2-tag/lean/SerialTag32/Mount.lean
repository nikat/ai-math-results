import SerialTag32.Simulation
import SerialTag32.Difference

/-!
# Sparse placement

The input has one ordered list of banks. A distance counts clock cells to
the right, independently of the number or length of intervening banks.
-/
namespace SerialTag32
open Signal

abbrev Banks := List (Nat × Bits)
abbrev Mask := Nat → Bool

def Fits : Nat → Banks → Prop
  | _, [] => True
  | n, (d,_) :: bs => d < n ∧ Fits d bs

def selectedEnd (m : Mask) (p : Bool) : Banks → Bool
  | [] => p
  | (d,v) :: bs => selectedEnd m (if m d then foldX p v else p) bs

def applyMask (m : Mask) (p q : Bool) : Banks → Banks
  | [] => []
  | (d,v) :: bs =>
      (d, replaceBank (m d) p q v) ::
      applyMask m (if m d then foldX p v else p) q bs

theorem Fits.applyMask {n : Nat} {bs : Banks} (h : Fits n bs) (m : Mask) (p q : Bool) :
    Fits n (SerialTag32.applyMask m p q bs) := by
  induction bs generalizing n p with
  | nil => trivial
  | cons hd bs ih =>
    obtain ⟨d,v⟩ := hd
    rw [Fits] at h
    rw [SerialTag32.applyMask, Fits]
    exact ⟨h.1, ih h.2 _⟩

def mount (f : Stream) (t : Nat) : Nat → Banks → Line
  | 0, _ => .stop
  | n+1, [] => .clk (diff n f t) (mount f (t+1) n [])
  | n+1, (d,v) :: bs =>
      .clk (diff n f t)
        (if d = n then .bank v (mount f (t+1) n bs)
         else mount f (t+1) n ((d,v) :: bs))

theorem mount_clock (f : Stream) (t n : Nat) (bs : Banks) :
    (mount f t n bs).clock = triangle f t n := by
  induction n generalizing t bs with
  | zero => rfl
  | succ n ih =>
    cases bs with
    | nil => simp [mount, Line.clock, triangle, ih]
    | cons hd bs =>
      obtain ⟨d,v⟩ := hd
      by_cases e : d = n <;> simp [mount, Line.clock, triangle, e, ih]

theorem mount_shift (f : Stream) (t n : Nat) (bs : Banks) :
    (mount f t n bs).shift (diff n f t) = mount f (t+1) n bs := by
  induction n generalizing t bs with
  | zero => rfl
  | succ n ih =>
    cases bs with
    | nil => simp only [mount, Line.shift, diagonal, ih]
    | cons hd bs =>
      obtain ⟨d,v⟩ := hd
      by_cases e : d = n <;> simp [mount, Line.shift, e, diagonal, ih]

/-- Each specified address at a command has the required alignment. -/
def Aligned (f : Stream) (t n : Nat) (bs : Banks) (m : Mask) : Prop :=
  ∀ d v, (d,v) ∈ bs → m d = !(diff d f (t + n - (d+1)))

theorem mount_fire (f : Stream) (t n : Nat) (bs : Banks) (m : Mask)
    (fits : Fits n bs) (ok : Aligned f t n bs m) (b p q : Bool) :
    (mount f t n bs).total b p = selectedEnd m p bs ∧
    (mount f t n bs).fire b p q = mount f t n (applyMask m p q bs) := by
  induction n generalizing t bs b p with
  | zero =>
    cases bs with
    | nil => exact ⟨rfl,rfl⟩
    | cons hd bs => obtain ⟨d,v⟩ := hd; simp [Fits] at fits
  | succ n ih =>
    have move : ∀ d, (t+1)+n-(d+1) = t+(n+1)-(d+1) := by intro; omega
    cases bs with
    | nil =>
      have h := ih (t+1) [] trivial (by simp [Aligned]) (diff n f t) p
      simp only [mount, Line.total, Line.fire, applyMask, selectedEnd] at h ⊢
      exact ⟨h.1, congrArg (Line.clk _) h.2⟩
    | cons hd bs =>
      obtain ⟨d,v⟩ := hd
      rw [Fits] at fits
      by_cases e : d = n
      · subst d
        have sel : m n = !(diff n f t) := by
          simpa using ok n v (by simp)
        have ok' : Aligned f (t+1) n bs m := by
          intro i a h; rw [move]; exact ok i a (by simp [h])
        have h := ih (t+1) bs fits.2 ok' (diff n f t)
          (if m n then foldX p v else p)
        cases hb : diff n f t <;>
          simp [mount, Line.total, Line.fire, applyMask, selectedEnd, sel, hb] at h ⊢ <;>
          exact h
      · have fits' : Fits n ((d,v)::bs) := ⟨by omega, fits.2⟩
        have ok' : Aligned f (t+1) n ((d,v)::bs) m := by
          intro i a h; rw [move]; exact ok i a h
        have h := ih (t+1) _ fits' ok' (diff n f t) p
        simp [mount, Line.total, Line.fire, e, applyMask] at h ⊢
        exact h

end SerialTag32
