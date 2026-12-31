import MSSC.FloorFilterRAM

/-! Pack signed floor coordinates into one power-of-two modulus. Each
coordinate uses two guard bits above the digit range. All lists begin
at the least significant coordinate. -/

namespace MSSC.FloorFilter.Packed
open MSSC.Filter MSSC.Select

abbrev Lane := Nat × Choice

def base (c : Lane) := 4 * radix c.1
def bits (cs : List Lane) := (cs.map Prod.fst).sum + 5*cs.length
def volume (cs : List Lane) := 2^bits cs
def Good (cs : List Lane) : Prop := ∀ c ∈ cs, 0 < c.2.1

def value (c : Lane) (x : Int) : Nat :=
  (digit (radix c.1) c.2.1 c.2.2 x).toNat

def encode (f : Lane → Nat) : List Lane → Nat
  | [] => 0
  | c::cs => f c + base c * encode f cs

def word (cs : List Lane) (x : Int) := encode (fun c => value c x) cs
def bias (cs : List Lane) := encode (fun c => radix c.1) cs

def key (cs : List Lane) (x y z : Int) :=
  word cs x + word cs y + bias cs - word cs z

def accept (cs : List Lane) (x y z : Int) : Prop :=
  ∀ c ∈ cs, Pass (radix c.1) c.2.1 c.2.2 x y z

/-- In increasing order, indexed from zero. -/
def choiceAt (p k : Nat) :=
  (if k < 2 then p else 2*p) - 1 + k%2

def offset : List Lane → Nat → Nat
  | [],_ => 0
  | c::cs,i => choiceAt (radix c.1) (i%4) + base c * offset cs (i/4)

def offsets (cs : List Lane) := (List.range (4^cs.length)).map (offset cs)

theorem positive_base (c : Lane) : 0 < base c :=
  Nat.mul_pos (by decide) (positive _)

theorem base_bits (c : Lane) : base c = 2^(c.1+5) := by
  rw [base,radix,Nat.pow_add,Nat.mul_comm (2^c.1),← Nat.mul_assoc]

theorem positive_volume (cs : List Lane) : 0 < volume cs := Nat.two_pow_pos _

theorem volume_cons (c : Lane) (cs : List Lane) :
    volume (c::cs) = base c * volume cs := by
  have e : bits (c::cs) = c.1+5+bits cs := by
    simp only [bits,List.map_cons,List.sum_cons,List.length_cons]
    omega
  rw [volume,volume,e,Nat.pow_add,base_bits]

theorem lanes {c : Lane} {cs : List Lane} :
    Good (c::cs) ↔ 0 < c.2.1 ∧ Good cs := by simp [Good]

theorem value_range {c : Lane} (h : 0 < c.2.1) (x : Int) :
    (value c x : Int) = digit (radix c.1) c.2.1 c.2.2 x ∧ value c x < radix c.1 := by
  have a := digit_range (positive c.1) h (c.2.2:Int) x
  unfold value
  omega

theorem encode_lt (f : Lane → Nat) (cs : List Lane) (h : ∀ c ∈ cs, f c < base c) :
    encode f cs < volume cs := by
  induction cs with
  | nil => exact Nat.zero_lt_one
  | cons c cs ih =>
    have a := h c (by simp)
    have t := Nat.mul_le_mul_left (base c) (ih (fun d hd => h d (by simp [hd])))
    rw [Nat.mul_succ] at t
    rw [encode,volume_cons]
    omega

theorem word_lt {cs : List Lane} (h : Good cs) (x : Int) :
    word cs x < volume cs := by
  apply encode_lt
  intro c hc
  have a := (value_range (h c hc) x).2
  unfold base
  omega

theorem bias_lt (cs : List Lane) : bias cs < volume cs := by
  apply encode_lt
  intro c _
  have a := positive c.1
  unfold base
  omega

theorem offsets_length (cs : List Lane) : (offsets cs).length = 4^cs.length := by
  simp [offsets]

end MSSC.FloorFilter.Packed
