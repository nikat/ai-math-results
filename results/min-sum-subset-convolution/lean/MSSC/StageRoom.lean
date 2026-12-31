import MSSC.StageSeed

/-! One physical buffer serves splits at different root addresses.
For each root the proof chooses a header index whose lower boundary
lies in the three spare words after the common buffer. -/
namespace MSSC.RAM.Flow.StageK
open Covering Covering.Bundle ScoreK BundleK

variable {n β k q i j J V H W a b x y B L z : Nat} {f g h : Table n}
  {v : Mem} {R : Nat → Prop} {ls : List (Join.Label n)} (p : Part n)

def roomIndex (x y : Nat) := (x-y-6)/4

theorem roomIndex_spec (sep : y+3 ≤ x-offset J-3) :
    J < roomIndex x y ∧ y ≤ x-offset (roomIndex x y-1)-3 ∧
      x-offset (roomIndex x y-1)-3 ≤ y+3 := by
  unfold offset at sep
  unfold roomIndex offset
  omega

theorem allowed_of_gap (found : Located p β k f g h q i j H W R v x a b)
    (regs : ∀ l, fixed R l → l ≠ 46 ∧ (l < 50 ∨ 54 < l) ∧ (l < 58 ∨ 63 < l))
    (free : ∀ l, fixed R l → l < b ∨ y+3 ≤ l) (sep : y+3 ≤ x-offset J-3) :
    ∀ l, fixed R l → Exact.stable (familyRegion p.plan b x (roomIndex x y)) l := by
  intro l hl
  obtain ⟨stable,ne⟩ := found.protect l hl
  obtain ⟨mod,score,scan⟩ := regs l hl
  have off := free l hl
  have top := (roomIndex_spec sep).2.2
  exact ⟨⟨stable.1,by omega,mod,by omega,by omega,by omega⟩,scan⟩

theorem room_exists (found : Located p β k f g h q i j H W R v x a b)
    (regs : ∀ l, fixed R l → l ≠ 46 ∧ (l < 50 ∨ 54 < l) ∧ (l < 58 ∨ 63 < l))
    (free : ∀ l, fixed R l → l < b ∨ y+3 ≤ l)
    (space : PayK.reservedLimit n b (2^(p.maps i).bits) L B ≤ y)
    (sep : y+3 ≤ x-offset J-3) :
    ∃ I, J < I ∧ PayK.reservedLimit n b (2^(p.maps i).bits) L B ≤ x-offset (I-1)-3 ∧
      ∀ l, fixed R l → Exact.stable (familyRegion p.plan b x I) l := by
  obtain ⟨gap,low,_⟩ := roomIndex_spec sep
  exact ⟨roomIndex x y,gap,Nat.le_trans space low,allowed_of_gap p found regs free sep⟩

theorem room_exists_quiet
    (found : Located p β k f g h q i j H W (Exact.stable R) v x a b)
    (quiet : Quiet R)
    (free : ∀ l, fixed (Exact.stable R) l → l < b ∨ y+3 ≤ l)
    (space : PayK.reservedLimit n b (2^(p.maps i).bits) L B ≤ y)
    (sep : y+3 ≤ x-offset J-3) :
    ∃ I, J < I ∧ PayK.reservedLimit n b (2^(p.maps i).bits) L B ≤ x-offset (I-1)-3 ∧
      ∀ l, fixed (Exact.stable R) l → Exact.stable (familyRegion p.plan b x I) l := by
  apply room_exists p found _ free space sep
  intro l hl
  have hq := quiet l hl.1.1
  exact ⟨hq.2.1,by omega,hl.1.2⟩

theorem seed_of_room (found : Located p β k f g h q i j H W R v x a b)
    (keys : ls.Perm p.keys) (raw : QuotaK.Tape v z (packet p β k f g h i V b ls))
    (plan : params v x J z (2*ls.length) (PayK.payLabels n b (2^(p.maps i).bits) ls.length)
      (PayK.reservedTags n b (2^(p.maps i).bits) ls.length B))
    (cap : v (x-6) = (p.genuine β k f g h).cap)
    (low : 80 ≤ z) (mid : z+2*ls.length+8 ≤ b)
    (data : ∀ l, z ≤ l → l < z+2*ls.length+8 → fixed R l)
    (setup : ∀ l, x-offset J-3 ≤ l → l ≤ x-offset J → fixed R l)
    (limit : fixed R (x-6))
    (regs : ∀ l, fixed R l → l ≠ 46 ∧ (l < 50 ∨ 54 < l) ∧ (l < 58 ∨ 63 < l))
    (free : ∀ l, fixed R l → l < b ∨ y+3 ≤ l)
    (space : PayK.reservedLimit n b (2^(p.maps i).bits) ls.length B ≤ y)
    (sep : y+3 ≤ x-offset J-3) :
    Seed p β k f g h q i V B j J (roomIndex x y) H W R v x a b z ls := by
  obtain ⟨gap,bound,_⟩ := roomIndex_spec sep
  exact ⟨found,keys,raw,plan,cap,low,mid,gap,Nat.le_trans space bound,data,setup,limit,
    allowed_of_gap p found regs free sep⟩

/-- All parts can share the interval starting at b. Only the proof
index depends on their individual roots. -/
theorem shared_room (ps : List (Part n)) (root : Part n → Nat)
    (found : ∀ p ∈ ps, ∃ a, Located p β k f g h q i j H W R v (root p) a b)
    (regs : ∀ l, fixed R l → l ≠ 46 ∧ (l < 50 ∨ 54 < l) ∧ (l < 58 ∨ 63 < l))
    (free : ∀ l, fixed R l → l < b ∨ y+3 ≤ l)
    (space : ∀ p ∈ ps, PayK.reservedLimit n b (2^(p.maps i).bits) p.keys.length B ≤ y)
    (sep : ∀ p ∈ ps, y+3 ≤ root p-offset J-3) :
    ∃ I : Part n → Nat, ∀ p ∈ ps, J < I p ∧
      PayK.reservedLimit n b (2^(p.maps i).bits) p.keys.length B ≤ root p-offset (I p-1)-3 ∧
      ∀ l, fixed R l → Exact.stable (familyRegion p.plan b (root p) (I p)) l := by
  refine ⟨fun p => roomIndex (root p) y,?_⟩
  intro p hp
  obtain ⟨a,rd⟩ := found p hp
  obtain ⟨gap,bound,_⟩ := roomIndex_spec (sep p hp)
  exact ⟨gap,Nat.le_trans (space p hp) bound,allowed_of_gap p rd regs free (sep p hp)⟩

end MSSC.RAM.Flow.StageK
