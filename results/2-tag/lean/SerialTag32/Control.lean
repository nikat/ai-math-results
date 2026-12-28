import SerialTag32.Program
import SerialTag32.Ring

/-! Command words acting on a logical ring, followed by short registers.
The front may contain arbitrary data words. Flips of those words are
tracked explicitly and compose by XOR. -/
namespace SerialTag32
namespace Control
open Packet

def high (fr : Banks) : Prop := ∀ d v, (d,v) ∈ fr → 512 < d
def flip (q : Bool) (fr : Banks) : Banks := fr.map fun (d,w) => (d,toggled q w)

theorem high_flip {fr : Banks} (h : high fr) (q : Bool) : high (flip q fr) := by
  intro d v hx
  obtain ⟨⟨i,w⟩,mem,e⟩ := List.mem_map.mp hx
  simp at e
  exact e.1 ▸ h i w mem

theorem flip_twice (fr : Banks) (p q : Bool) :
    flip q (flip p fr) = flip (p ^^ q) fr := by
  simp [flip, Function.comp_def, Ring.compose]

@[simp] theorem flip_zero (fr : Banks) : flip false fr = fr := by
  induction fr with
  | nil => rfl
  | cons hd t ih =>
    obtain ⟨d,v⟩ := hd
    simp [flip, toggled] at ih ⊢

def pack (fr : Banks) (r : Bits) (s : Banks) := fr ++ (512,Ring.encode r) :: s

def pulse (m : Mask) (w : Banks) := execute ⟨m,false⟩ w
def play : List Mask → Banks → Banks
  | [], w => w
  | m :: ms, w => play ms (pulse m w)

theorem play_append (a b : List Mask) (w : Banks) :
    play (a ++ b) w = play b (play a w) := by
  induction a generalizing w <;> simp [play, *]

def Above (m : Mask) : Prop := ∀ d, 512 < d → m d = false

theorem front_end {m : Mask} (hm : Above m) {fr : Banks} (hf : high fr) (tail : Banks) :
    selectedEnd m false (fr ++ tail) = selectedEnd m false tail := by
  induction fr with
  | nil => rfl
  | cons hd t ih =>
    obtain ⟨d,v⟩ := hd
    rw [List.cons_append, selectedEnd, hm d (hf d v (by simp))]
    exact ih fun i w h => hf i w (by simp [h])

theorem front_apply {m : Mask} (hm : Above m) {fr : Banks} (hf : high fr)
    (q : Bool) (tail : Banks) :
    applyMask m false q (fr ++ tail) = flip q fr ++ applyMask m false q tail := by
  induction fr with
  | nil => rfl
  | cons hd t ih =>
    obtain ⟨d,v⟩ := hd
    rw [List.cons_append, applyMask, hm d (hf d v (by simp))]
    change (d,toggled q v) :: applyMask m false q (t ++ tail) =
      (d,toggled q v) :: (flip q t ++ applyMask m false q tail)
    rw [ih (fun i w h => hf i w (by simp [h]))]

/-- A small calculation on the last four registers. The first component
is the XOR of the output parities of the successive masks. -/
def small : List Mask → Bool → Banks → Bool × Banks
  | [], _, s => (false,s)
  | m :: ms, x, s =>
    let q := selectedEnd m x s
    let z := small ms false (applyMask m x q s)
    (q ^^ z.1,z.2)

def QuietTail (ms : List Mask) : Prop :=
  ∀ m ∈ ms, Above m ∧ m 512 = false

theorem after_first (ms : List Mask) (ok : QuietTail ms)
    {fr : Banks} (hf : high fr) (v : Bits) (a : Bool) (s : Banks) :
    let r := small ms false s
    play ms (pack fr (v ++ [a]) s) = pack (flip r.1 fr) (v ++ [a ^^ r.1]) r.2 := by
  induction ms generalizing fr a s with
  | nil => simp [play, small]
  | cons m ms ih =>
    obtain ⟨hm,hc⟩ := ok m (by simp)
    have ht : QuietTail ms := fun n h => ok n (by simp [h])
    let q := selectedEnd m false s
    have step : pulse m (pack fr (v ++ [a]) s) =
        pack (flip q fr) (v ++ [a ^^ q]) (applyMask m false q s) := by
      unfold pulse execute parityOf pack
      simp only [front_end hm hf, front_apply hm hf, selectedEnd, applyMask, hc,
        Bool.false_eq_true, ↓reduceIte, Ring.passive, q]
    rw [play, step, ih ht (high_flip hf q)]
    simp only [small, q, flip_twice, Bool.xor_assoc]

theorem first (m : Mask) (hm : Above m) (hc : m 512 = true)
    {fr : Banks} (hf : high fr) (a : Bool) (v : Bits) (hv : Ring.Size (a::v)) (s : Banks) :
    let q := selectedEnd m a s
    pulse m (pack fr (a::v) s) =
      pack (flip q fr) (v ++ [a ^^ (!q)]) (applyMask m a q s) := by
  unfold pulse execute parityOf pack
  simp only [front_end hm hf, front_apply hm hf, selectedEnd, applyMask, hc,
    ↓reduceIte, (Ring.rotate a v hv).1, Ring.selected _ _ _ _ hv, Bool.xor_false]

theorem word (m : Mask) (ms : List Mask) (hm : Above m) (hc : m 512 = true)
    (ok : QuietTail ms) {fr : Banks} (hf : high fr) (a : Bool) (v : Bits)
    (hv : Ring.Size (a::v)) (s : Banks) :
    let r := small (m::ms) a s
    play (m::ms) (pack fr (a::v) s) =
      pack (flip r.1 fr) (v ++ [a ^^ (!r.1)]) r.2 := by
  rw [play, first m hm hc hf a v hv s, after_first ms ok (high_flip hf _)]
  simp only [small, flip_twice, Bool.xor_assoc, Bool.not_xor]

end Control
end SerialTag32
