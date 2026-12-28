import SerialTag32.Loop
import SerialTag32.Exchange

/-! The designated parity test. A positive flag restores the earlier
data at the report. Zero is followed by a recovery pulse. -/
namespace SerialTag32
namespace Test
open Control Loop

def probe := digit false 2
def reset := digit false 10
def routine (program : List Mask) : Routine := ⟨program,probe,reset⟩

def shortZero : Banks :=
  [(128,[true]),(32,[false]),(8,[true]),(2,[true])]

theorem front_probe (z : Nat) {fr : Banks} (hf : high fr) (v : Bits) (s : Banks) :
    selectedEnd (digit false z) false (pack fr v s) =
      selectedEnd (digit false z) false s := by
  rw [pack,front_end (digit_high _ _) hf,selectedEnd]
  rfl

theorem fire_probe (z : Nat) {fr : Banks} (hf : high fr) (v : Bits) (s : Banks) :
    let m := digit false z
    let q := selectedEnd m false s
    pulse m (pack fr v s) =
      Control.flip q fr ++ (512,toggled q (Ring.encode v)) :: applyMask m false q s := by
  unfold pulse Packet.execute Packet.parityOf
  dsimp only
  rw [front_probe z hf,pack,front_apply (digit_high _ _) hf,applyMask]
  rfl

theorem read_acc {fr : Banks} (hf : high fr) (v : Bits) (a : Bool) :
    selectedEnd probe false (pack fr v (registers a)) = a := by
  rw [probe,front_probe _ hf]
  cases a <;> rfl

theorem reset_zero {fr : Banks} (hf : high fr) (v : Bits) :
    pulse reset (pulse probe (pack fr v (registers false))) = pack fr v (registers false) := by
  have step (d : Nat) (s s' : Banks)
      (hz : selectedEnd (digit false d) false s = false)
      (hr : applyMask (digit false d) false false s = s') :
      pulse (digit false d) (pack fr v s) = pack fr v s' := by
    rw [fire_probe _ hf]
    rw [hz,hr,flip_zero]
    simp [pack,toggled]
  rw [probe,reset,step 2 _ shortZero rfl rfl,step 10 _ (registers false) rfl rfl]

theorem high_report {fr : Banks} (hf : high fr) (v : Bits) (s : Banks)
    (flag : selectedEnd probe false s = true) :
    ∃ tail, pulse probe (pack (Control.flip true fr) v s) = fr ++ tail := by
  unfold probe at *
  rw [fire_probe _ (high_flip hf true)]
  rw [flag,flip_twice,Bool.xor_self,flip_zero]
  exact ⟨_,rfl⟩

/-- Loading a ready bit and then testing it restores the output banks. -/
theorem loaded (a : Bool) (v : Bits) (hv : Ring.Size (a::v)) {fr : Banks}
    (hf : high fr) (s : Bool) :
    let p := routine (keep 10).masks
    let bs := pack fr (a::v) (registers s)
    check p bs = a ∧ (a = true → ∃ tail, output p bs = fr ++ tail) ∧
    (a = false → next p bs =
      pack (Control.flip true fr) (v ++ [a]) (registers false)) := by
  have h : play (keep 10).masks (pack fr (a::v) (registers s)) =
      pack (Control.flip true fr) (v ++ [a]) (registers a) := by
    have j := run_gate true s a 10 (by decide) hf v hv
    rw [load,Bool.true_and,Bool.xor_self] at j
    exact j
  dsimp only [routine,check,output,next]
  rw [h]
  refine ⟨read_acc (high_flip hf _) _ _,?_,?_⟩
  · intro e; subst a; exact high_report hf _ _ rfl
  · intro e; subst a; exact reset_zero (high_flip hf _) _

end Test
end SerialTag32
