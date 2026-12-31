import MSSC.SweepDirectory
import MSSC.SweepPackets

/-! All fields except the dense word are independent of the trial
modulus. A packet starts with that word zero and ends with its gross. -/
namespace MSSC.RAM.Flow.SweepK
open Covering Covering.Bundle ExactFilter ScoreK BundleK CollectK

variable {V H W T a d A B : Nat} {m t v : Mem} {R : Nat → Prop} {c : Cmd}

variable {n β k i j q L J b K x t₀ : Nat} {r : Roles} {f g h : Table n}
    (p : Part n) (ps : List (Part n))

variable {I z y : Nat} {ls : List (Join.Label n)}

structure Blank (β k : Nat) (f g h : Table n) (q i B j J I H W : Nat)
    (R : Nat → Prop) (v : Mem) (x a b z : Nat) (ls : List (Join.Label n)) (slots : List Nat) : Prop where
  found : Located p β k f g h q i j H W R v x a b
  keys : ls.Perm p.keys
  raw : QuotaK.Tape v z (blank p i b ls)
  plan : params v x J z (2*ls.length) (PayK.payLabels n b (2^(p.maps i).bits) ls.length)
    (PayK.reservedTags n b (2^(p.maps i).bits) ls.length B)
  cap : v (x-6) = (p.genuine β k f g h).cap
  low : 80 ≤ z
  mid : z+2*ls.length+8 ≤ b
  gap : J < I
  room : PayK.reservedLimit n b (2^(p.maps i).bits) ls.length B ≤ x-offset (I-1)-3
  data : ∀ l, z ≤ l → l < z+2*ls.length+8 → fixed R l
  setup : ∀ l, x-offset J-3 ≤ l → l ≤ x-offset J → fixed R l
  limit : fixed R (x-6)
  allowed : ∀ l, fixed R l → Exact.stable (familyRegion p.plan b x I) l
  localRead : ∀ l, needs p i j x a l → l ∉ slots
  headerRead : ∀ l, x-offset J-3 ≤ l → l ≤ x-offset J → l ∉ slots
  capRead : x-6 ∉ slots

variable {slots : List Nat}

theorem Blank.change (rd : Blank p β k f g h q i B j J I H W R v x a b z ls slots)
    (anc : Anchor R v m) : QuotaK.Tape m z (blank p i b ls) := by
  apply QuotaK.tape_congr rd.raw
  intro l hl hr
  rw [blank_length] at hr
  exact anc _ (rd.data l hl (by omega)).1

theorem Blank.finish (rd : Blank p β k f g h q i B j J I H W R v x a b z ls slots)
    (hn : 1 ≤ n) (anc : Anchor (Avoid R slots) v t) (pad : t (x+2) = 0)
    (out : QuotaK.Tape t z (StageK.packet p β k f g h i V b ls)) :
    StageK.Seed p β k f g h q i V B j J I H W R t x a b z ls := by
  exact ⟨located_transfer hn rd.found rd.localRead pad anc,rd.keys,out,
    StageK.get_params rd.plan (fun l lo hi =>
      anc l ⟨(rd.setup l lo hi).1,rd.headerRead l lo hi⟩),
    (anc _ ⟨rd.limit.1,rd.capRead⟩).trans rd.cap,rd.low,rd.mid,rd.gap,rd.room,
    rd.data,rd.setup,rd.limit,rd.allowed⟩

end MSSC.RAM.Flow.SweepK
