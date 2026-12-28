import HartBasis.SingleLowerDefs

/-!
A finite certificate for the one-law lower bound. The two slots need not
both occur. Boolean tables use four bits in row-major order. A hexagon
table uses four 36-bit planes, one for each interior lower bound. All
operations on these planes are justified in the kernel below.
-/
namespace HartBasis.SingleLower

open Hexagon

structure Sig where
  b : Nat
  i : Nat
  c : Nat
  p : Nat
  q : Nat
  r : Nat
  s : Nat
  deriving DecidableEq

def unitSig : Sig := ⟨15, 15, 15, 0xfffffffff, 0xfffffffff, 0xfffffffff, 0xfffffffff⟩

def varSig : Bool → Sig
  | false => ⟨12, 12, 12, 0xfc003ffc0, 0xfc003f000, 0xffffc0000, 0xfff000000⟩
  | true  => ⟨10, 10, 10, 0x9a69a69a6, 0x924924924, 0xe38e38e38, 0xc30c30c30⟩

def inv (a : Sig) : Sig :=
  ⟨a.b ^^^ 15, a.i, 15, a.p ^^^ 0xfffffffff, (a.p ||| a.s) ^^^ 0xfffffffff,
   a.r ^^^ 0xfffffffff, (a.r ||| a.q) ^^^ 0xfffffffff⟩

def mul (a b : Sig) : Sig :=
  ⟨a.b &&& b.b, a.i &&& b.i, a.c &&& b.c, a.p &&& b.p, a.q &&& b.q,
   a.r &&& b.r, a.s &&& b.s⟩

def table : T Bool → Sig
  | .one => unitSig
  | .var x => varSig x
  | .and a b => mul (table a) (table b)
  | .not a => inv (table a)

set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

/-- Cumulative candidate lists through eight. Only closure, separation
and coverage matter. There is no assumption of exact enumeration. -/
def bucket : Nat → List Sig
  | 0 =>  [
    ⟨15, 15, 15, 0xfffffffff, 0xfffffffff, 0xfffffffff, 0xfffffffff⟩]
  | 1 => bucket 0 ++ [
    ⟨0, 15, 15, 0x000000000, 0x000000000, 0x000000000, 0x000000000⟩,
    ⟨10, 10, 10, 0x9a69a69a6, 0x924924924, 0xe38e38e38, 0xc30c30c30⟩,
    ⟨12, 12, 12, 0xfc003ffc0, 0xfc003f000, 0xffffc0000, 0xfff000000⟩]
  | 2 => bucket 1 ++ [
    ⟨0, 10, 10, 0x000000000, 0x000000000, 0x000000000, 0x000000000⟩,
    ⟨0, 12, 12, 0x000000000, 0x000000000, 0x000000000, 0x000000000⟩,
    ⟨3, 12, 15, 0x03ffc003f, 0x000fc003f, 0x00003ffff, 0x000000fff⟩,
    ⟨5, 10, 15, 0x659659659, 0x249249249, 0x1c71c71c7, 0x0c30c30c3⟩,
    ⟨8, 8, 8, 0x980026980, 0x900024000, 0xe38e00000, 0xc30000000⟩]
  | 3 => bucket 2 ++ [
    ⟨0, 8, 8, 0x000000000, 0x000000000, 0x000000000, 0x000000000⟩,
    ⟨0, 10, 15, 0x000000000, 0x000000000, 0x000000000, 0x000000000⟩,
    ⟨0, 12, 15, 0x000000000, 0x000000000, 0x000000000, 0x000000000⟩,
    ⟨2, 8, 10, 0x026980026, 0x000900024, 0x000038e38, 0x000000c30⟩,
    ⟨4, 8, 12, 0x640019640, 0x240009000, 0x1c71c0000, 0x0c3000000⟩,
    ⟨7, 8, 15, 0x67ffd967f, 0x24ffd967f, 0x1c71fffff, 0x0c71dbfff⟩,
    ⟨10, 10, 15, 0x9a69a69a6, 0x924924924, 0xe38e38e38, 0xc30c30c30⟩,
    ⟨12, 12, 15, 0xfc003ffc0, 0xfc003f000, 0xffffc0000, 0xfff000000⟩,
    ⟨15, 10, 15, 0xfffffffff, 0xfffffffff, 0xfffffffff, 0xfffffffff⟩,
    ⟨15, 12, 15, 0xfffffffff, 0xfffffffff, 0xfffffffff, 0xfffffffff⟩]
  | 4 => bucket 3 ++ [
    ⟨0, 8, 10, 0x000000000, 0x000000000, 0x000000000, 0x000000000⟩,
    ⟨0, 8, 12, 0x000000000, 0x000000000, 0x000000000, 0x000000000⟩,
    ⟨0, 8, 15, 0x000000000, 0x000000000, 0x000000000, 0x000000000⟩,
    ⟨1, 8, 15, 0x019640019, 0x000240009, 0x0000071c7, 0x0000000c3⟩,
    ⟨2, 8, 10, 0x026980026, 0x004900024, 0x000038e38, 0x000010c30⟩,
    ⟨4, 8, 12, 0x640019640, 0x240019000, 0x1c71c0000, 0x0c7000000⟩,
    ⟨8, 8, 10, 0x980026980, 0x900024000, 0xe38e00000, 0xc30000000⟩,
    ⟨8, 8, 12, 0x980026980, 0x900024000, 0xe38e00000, 0xc30000000⟩,
    ⟨8, 8, 15, 0x980026980, 0x900024000, 0xe38e00000, 0xc30000000⟩,
    ⟨10, 8, 10, 0x9a69a69a6, 0x924924924, 0xe38e38e38, 0xc30c30c30⟩,
    ⟨11, 8, 15, 0x9bffe69bf, 0x93cfe69bf, 0xe38e3ffff, 0xc38e36fff⟩,
    ⟨12, 8, 12, 0xfc003ffc0, 0xfc003f000, 0xffffc0000, 0xfff000000⟩,
    ⟨13, 8, 15, 0xfd967ffd9, 0xfd967f3c9, 0xffffc71c7, 0xfff6c71c3⟩,
    ⟨15, 8, 15, 0xfffffffff, 0xfffffffff, 0xfffffffff, 0xfffffffff⟩]
  | 5 => bucket 4 ++ [
    ⟨2, 8, 15, 0x026980026, 0x000900024, 0x000038e38, 0x000000c30⟩,
    ⟨3, 8, 15, 0x03ffc003f, 0x000fc003f, 0x00003ffff, 0x000000fff⟩,
    ⟨4, 8, 15, 0x640019640, 0x240009000, 0x1c71c0000, 0x0c3000000⟩,
    ⟨5, 8, 15, 0x659659659, 0x249249249, 0x1c71c71c7, 0x0c30c30c3⟩,
    ⟨8, 8, 10, 0x980026980, 0x900024100, 0xe38e00000, 0xc30400000⟩,
    ⟨8, 8, 12, 0x980026980, 0x900026000, 0xe38e00000, 0xc38000000⟩,
    ⟨11, 8, 15, 0x9bffe69bf, 0x938fe69bf, 0xe38e3ffff, 0xc38e26fff⟩,
    ⟨13, 8, 15, 0xfd967ffd9, 0xfd966f3c9, 0xffffc71c7, 0xffb6c71c3⟩,
    ⟨14, 8, 15, 0xfe69bffe6, 0xfe69bff24, 0xfffff8e38, 0xfffdb8e30⟩]
  | 6 => bucket 5 ++ [
    ⟨1, 8, 15, 0x019640019, 0x000640009, 0x0000071c7, 0x0000001c3⟩,
    ⟨1, 8, 15, 0x019640019, 0x008240009, 0x0000071c7, 0x0000020c3⟩,
    ⟨2, 8, 15, 0x026980026, 0x004900024, 0x000038e38, 0x000010c30⟩,
    ⟨4, 8, 15, 0x640019640, 0x240019000, 0x1c71c0000, 0x0c7000000⟩,
    ⟨7, 8, 15, 0x67ffd967f, 0x247fd967f, 0x1c71fffff, 0x0c71d9fff⟩,
    ⟨7, 8, 15, 0x67ffd967f, 0x24fbd967f, 0x1c71fffff, 0x0c71dbeff⟩,
    ⟨10, 8, 10, 0x9a69a69a6, 0x920924924, 0xe38e38e38, 0xc30c20c30⟩,
    ⟨10, 8, 15, 0x9a69a69a6, 0x924924924, 0xe38e38e38, 0xc30c30c30⟩,
    ⟨12, 8, 12, 0xfc003ffc0, 0xfc002f000, 0xffffc0000, 0xffb000000⟩,
    ⟨12, 8, 15, 0xfc003ffc0, 0xfc003f000, 0xffffc0000, 0xfff000000⟩]
  | 7 => bucket 6 ++ [
    ⟨2, 8, 15, 0x026980026, 0x000980024, 0x000038e38, 0x000000e30⟩,
    ⟨3, 8, 15, 0x03ffc003f, 0x004fc003f, 0x00003ffff, 0x000010fff⟩,
    ⟨3, 8, 15, 0x03ffc003f, 0x00cfc003f, 0x00003ffff, 0x000012fff⟩,
    ⟨4, 8, 15, 0x640019640, 0x240009200, 0x1c71c0000, 0x0c3080000⟩,
    ⟨5, 8, 15, 0x659659659, 0x249259249, 0x1c71c71c7, 0x0c70c30c3⟩,
    ⟨5, 8, 15, 0x659659659, 0x249659249, 0x1c71c71c7, 0x0c70c31c3⟩,
    ⟨8, 8, 15, 0x980026980, 0x900024100, 0xe38e00000, 0xc30400000⟩,
    ⟨8, 8, 15, 0x980026980, 0x900026000, 0xe38e00000, 0xc38000000⟩,
    ⟨14, 8, 15, 0xfe69bffe6, 0xfe69bdf24, 0xfffff8e38, 0xff7db8e30⟩,
    ⟨14, 8, 15, 0xfe69bffe6, 0xfe69bfe24, 0xfffff8e38, 0xfff9b8e30⟩]
  | 8 => bucket 7 ++ [
    ⟨3, 8, 15, 0x03ffc003f, 0x000bc003f, 0x00003ffff, 0x000000eff⟩,
    ⟨3, 8, 15, 0x03ffc003f, 0x008fc003f, 0x00003ffff, 0x000002fff⟩,
    ⟨5, 8, 15, 0x659659659, 0x241249249, 0x1c71c71c7, 0x0c30c10c3⟩,
    ⟨5, 8, 15, 0x659659659, 0x249649249, 0x1c71c71c7, 0x0c30c31c3⟩,
    ⟨6, 8, 15, 0x666999666, 0x246999624, 0x1c71f8e38, 0x0c7198e30⟩,
    ⟨9, 8, 15, 0x999666999, 0x918666189, 0xe38e071c7, 0xc386061c3⟩,
    ⟨10, 8, 10, 0x9a69a69a6, 0x924924824, 0xe38e38e38, 0xc30830c30⟩,
    ⟨10, 8, 15, 0x9a69a69a6, 0x920924824, 0xe38e38e38, 0xc30820c30⟩,
    ⟨10, 8, 15, 0x9a69a69a6, 0x920924924, 0xe38e38e38, 0xc30c20c30⟩,
    ⟨11, 8, 15, 0x9bffe69bf, 0x93cf669bf, 0xe38e3ffff, 0xc38e36dff⟩,
    ⟨12, 8, 12, 0xfc003ffc0, 0xfc003d000, 0xffffc0000, 0xff7000000⟩,
    ⟨12, 8, 15, 0xfc003ffc0, 0xfc002d000, 0xffffc0000, 0xff3000000⟩,
    ⟨12, 8, 15, 0xfc003ffc0, 0xfc002f000, 0xffffc0000, 0xffb000000⟩,
    ⟨13, 8, 15, 0xfd967ffd9, 0xfd967f1c9, 0xffffc71c7, 0xfff6471c3⟩]
  | _ => []

theorem closedInv : ∀ i : Fin 8, ∀ x ∈ bucket i.val, inv x ∈ bucket (i.val + 1) := by
  decide +kernel

theorem closedMul : ∀ i j : Fin 9, i.val + j.val ≤ 8 →
    ∀ x ∈ bucket i.val, ∀ y ∈ bucket j.val, mul x y ∈ bucket (i.val + j.val) := by
  decide +kernel

def apart (x y : Sig) : Prop :=
  x.b = y.b → x.i ≠ y.i → x.c ≠ y.c →
  x.p = y.p ∧ x.q = y.q ∧ x.r = y.r ∧ x.s = y.s

instance (x y : Sig) : Decidable (apart x y) := by unfold apart; infer_instance

theorem separate : ∀ i j : Fin 9, i.val + j.val ≤ 8 →
    ∀ x ∈ bucket i.val, ∀ y ∈ bucket j.val, apart x y := by
  decide +kernel

theorem smallMask : ∀ i : Fin 9, ∀ x ∈ bucket i.val, x.b < 16 := by
  decide +kernel

end HartBasis.SingleLower
