import MSSC.BundleCore
import MSSC.StageData

/-! A record of one split in the dense output consists of the bare
labels followed by eight words. The generator list remains separate. -/
namespace MSSC.RAM.Flow.StageK
open Covering Covering.Bundle ExactFilter ScoreK BundleK

variable {V H W T a d A B : Nat} {m t v : Mem} {R : Nat → Prop} {c : Cmd}

variable {n β k i j q L J b K x t₀ : Nat} {r : Roles} {f g h : Table n}
    (p : Part n) (ps : List (Part n))

variable {I z y : Nat} {ls : List (Join.Label n)}

def packet (β k : Nat) (f g h : Table n) (i V b : Nat) (ls : List (Join.Label n)) :=
  let M := 2^(p.maps i).bits
  let L := ls.length
  labels ls ++ header b M (PayK.payWeights b M L) L (2*n+(p.maps i).bits)
    (PayK.payLabels n b M L) (p.gross β k f g h i V) (mask p.field).val

structure Seed (β k : Nat) (f g h : Table n) (q i V B j J I H W : Nat)
    (R : Nat → Prop) (v : Mem) (x a b z : Nat) (ls : List (Join.Label n)) : Prop where
  found : Located p β k f g h q i j H W R v x a b
  keys : ls.Perm p.keys
  raw : QuotaK.Tape v z (packet p β k f g h i V b ls)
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

theorem packet_length :
    (packet p β k f g h i V b ls).length = 2*ls.length+8 := by
  simp only [packet,List.length_append,labels_length,header_length]

theorem packet_fit (whole : p.plan.Whole p.field) (pos : 0 < V)
    (width : 2*n+2*(p.maps i).bits+7 ≤ W)
    (layout : PayK.ReservedLayout H W n b (2^(p.maps i).bits) ls.length A B y) :
    ∀ w ∈ packet p β k f g h i V b ls, Data W (w : Int) := by
  intro w hw
  rcases List.mem_append.mp hw with hw | hw
  · exact labels_fit (ls:=ls) (by omega) w hw
  · exact layout_fit p.plan p.field p.opened p.maps β k f g h i whole pos width layout w hw

theorem get_params {S C : Nat} (read : params v x J z S y C)
    (same : ∀ l, x-offset J-3 ≤ l → l ≤ x-offset J → m l = v l) : params m x J z S y C := by
  obtain ⟨p₁,p₂,p₃,p₄⟩ := read
  exact ⟨(same _ (by omega) (by omega)).trans p₁,(same _ (by omega) (by omega)).trans p₂,
    (same _ (by omega) (by omega)).trans p₃,(same _ (by omega) (by omega)).trans p₄⟩

end MSSC.RAM.Flow.StageK
