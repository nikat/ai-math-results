import SerialTag32.Mount

/-! One command on a sparse list of banks at power-of-two addresses. -/
namespace SerialTag32
open Signal

def station (k : Nat) (f : Stream) (t : Nat) (bs : Banks) (h : Bool) : State :=
  ⟨h,mount f t (2^k) bs⟩

theorem station_shift {k : Nat} {f : Stream} (hp : Periodic (2^k) f)
    (t : Nat) (bs : Banks) :
    (mount f t (2^k) bs).shift false = mount f (t+1) (2^k) bs := by
  rw [← vanish hp t, mount_shift]

theorem station_idle {k : Nat} {f : Stream} (hp : Periodic (2^k) f)
    {t : Nat} (ht : f t = false) (bs : Banks) :
    (station k f t bs false).tick = some (station k f (t+1) bs false) := by
  simp [State.tick, station, mount_clock, head hp, ht, station_shift hp]

theorem station_stop {k : Nat} {f : Stream} (hp : Periodic (2^k) f)
    {t : Nat} (ht : f t = false) (bs : Banks) :
    (station k f t bs true).tick = none ∧
    (station k f t bs true).result = (mount f (t+1) (2^k) bs).cells := by
  simp [State.tick, State.result, station, mount_clock, head hp, ht, station_shift hp]

/-- On an active tick, any power-of-two address sees exactly one delayed bit.
The time lower bound avoids referring to a negative clock index. -/
theorem delay {k : Nat} {f : Stream} (hp : Periodic (2^k) f) {t : Nat}
    (ht : f t = true) (j : Nat) (le : 2^j ≤ t) :
    (!(diff (2^j) f ((t+1) + 2^k - (2^j+1)))) = f (t - 2^j) := by
  have hn := Nat.two_pow_pos k
  rw [diff_power, show (t+1)+2^k-(2^j+1) = (t-2^j)+2^k by omega,
      show t-2^j+2^k+2^j = t+2^k by omega, hp, hp, ht]
  simp

def HasMask (bs : Banks) (f : Stream) (t : Nat) (m : Mask) : Prop :=
  ∀ d v, (d,v) ∈ bs → (∃ j : Nat, d = 2^j) ∧ d ≤ t ∧ f (t-d) = m d

theorem station_fire {k : Nat} {f : Stream} (hp : Periodic (2^k) f) {t : Nat}
    (ht : f t = true) {bs : Banks} (fit : Fits (2^k) bs)
    {m : Mask} (sel : HasMask bs f t m) (h : Bool) :
    let q := selectedEnd m false bs
    (station k f t bs h).tick =
      some (station k f (t+1) (applyMask m false q bs) q) := by
  have ok : Aligned f (t+1) (2^k) bs m := by
    intro d v hv
    obtain ⟨⟨j,rfl⟩,le,eq⟩ := sel d v hv
    exact eq.symm.trans (delay hp ht j le).symm
  dsimp only [station, State.tick]
  rw [mount_clock, head hp, ht, station_shift hp]
  have a := mount_fire f (t+1) _ bs m fit ok false false (selectedEnd m false bs)
  rw [a.1, a.2]; rfl

def emptyMask : Mask := fun _ => false

theorem guard_reset (bs : Banks) :
    selectedEnd emptyMask false bs = false ∧ applyMask emptyMask false false bs = bs := by
  induction bs with
  | nil => exact ⟨rfl,rfl⟩
  | cons hd bs ih =>
    obtain ⟨d,v⟩ := hd
    have he : replaceBank false false false v = v := by
      simp [replaceBank, toggled]
    change selectedEnd emptyMask false bs = false ∧
      (d, replaceBank false false false v) :: applyMask emptyMask false false bs = (d,v) :: bs
    rw [he, ih.1, ih.2]; exact ⟨rfl,rfl⟩

theorem station_reset {k : Nat} {f : Stream} (hp : Periodic (2^k) f) {t : Nat}
    (ht : f t = true) {bs : Banks} (fit : Fits (2^k) bs)
    (sel : HasMask bs f t emptyMask) (h : Bool) :
    (station k f t bs h).tick = some (station k f (t+1) bs false) := by
  have a := station_fire hp ht fit sel h
  dsimp only at a
  rw [(guard_reset bs).1, (guard_reset bs).2] at a
  exact a

end SerialTag32
