import MSSC.ScoreWorkers
import MSSC.ScoreFamily

/-! The exact filter writes its stage counters in registers 58 to
63. All moving-reader inputs and the fixed score header can be
recovered from the part of the family region outside these registers. -/
namespace MSSC.RAM.Flow.ScoreK
open Covering Covering.Tier

variable {n β k q Q' b d H W T J D A G : Nat} {f g h : Table n} {v : Mem} {a : Nat → Nat}
  (s : Plan n) (F : Fin n → Bool) (opened : Join.Label n → Bool)
  (maps : Nat → MapSpec n)

theorem pinned_need {i : Nat}
    (lo : 135*2^n ≤ a i) (mid : a i+(maps i).bits ≤ b)
    (sep : b+2^(maps i).bits ≤ d-offset (J-1-i)-3) :
    ∀ x, required (s.stagePlan F maps i) (a i) d (J-1-i) x →
      Exact.stable (familyRegion s b d J) x := by
  have pow := Nat.two_pow_pos n
  have len := Nat.two_pow_pos (maps i).bits
  intro x hx
  refine ⟨familyRegion_need s F maps (a:=a) (i:=i) lo mid sep x hx,?_⟩
  unfold required at hx
  omega

theorem pinned_readers (sh : ShiftK.Shared s β k q Q' f g h v d)
    (store : Stored s F opened maps β k q f g h J W T v a b d)
    (hk : k ≤ β) (bits : AxisK.digits n β q+4 ≤ W) (far : Addr H W (KeyK.within s d))
    (space : ∀ i < J, b+2^(maps i).bits ≤ d-offset (J-1)-3) :
    ∀ Q, 0 < Q → Q ≤ 2^q →
      Readers fetch Q H W T (Exact.stable (familyRegion s b d J)) v
        (s.movers F opened maps β k f g h J) :=
  moving_readers s F opened maps sh store hk bits far
    (fun i hi => pinned_need s F maps (a:=a) (i:=i)
      (store.low _ hi) (store.mid _ hi) (store.sep _ hi))
    (fun i hi x hx => familyRegion_allow s F maps (i:=i) (space i hi) x hx.1)

theorem pinned_header (ptr : v 49 = d) (low : 100 ≤ b) (high : b ≤ d)
    (den : v (d-4) = D) (allow : v (d-5) = A) (cap : v (d-6) = G) :
    Fixed (Exact.stable (familyRegion s b d J)) v d D A G := by
  refine ⟨fun i hi => familyRegion_quiet s b d J i hi.1,fun _ hi => hi.2,?_,ptr,den,allow,cap⟩
  intro i hi
  unfold Exact.stable familyRegion ShiftK.stable KeyK.kept QuotaK.retained offset
  omega

theorem pinned_fixed (sh : ShiftK.Shared s β k q Q' f g h v d)
    (store : Stored s F opened maps β k q f g h J W T v a b d)
    (space : ∀ i < J, b+2^(maps i).bits ≤ d-offset (J-1)-3) (hj : 0 < J)
    (den : v (d-4) = D) (allow : v (d-5) = A) (cap : v (d-6) = G) :
    Fixed (Exact.stable (familyRegion s b d J)) v d D A G := by
  have pow := Nat.two_pow_pos n
  have len := Nat.two_pow_pos (maps 0).bits
  have lo := store.low 0 hj
  have mid := store.mid 0 hj
  have sep := space 0 hj
  exact pinned_header s sh.ptr (by omega) (by omega) den allow cap

end MSSC.RAM.Flow.ScoreK
