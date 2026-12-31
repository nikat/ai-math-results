import MSSC.ScoreMoving

/-! A score trial reads moving pools in increasing order. The
instruction at the head of a suffix indexes the map header by the
number of pools still to come. The input works for all trial moduli
within the chosen word budget. -/
namespace MSSC.RAM.Flow.ScoreK
open Covering Covering.Tier Joint ExactFilter

variable {n β k q Q' b d H W T J : Nat} {f g h : Table n} {v : Mem} {a : Nat → Nat}
  {R : Nat → Prop} (s : Plan n) (F : Fin n → Bool) (opened : Join.Label n → Bool)
  (maps : Nat → MapSpec n)

/-- The starting addresses of generator tapes may differ. Each
stage uses the same workspace at b and its own header at J-1-i. -/
structure Stored (β k q : Nat) (f g h : Table n) (J W T : Nat) (v : Mem)
    (a : Nat → Nat) (b d : Nat) : Prop where
  header : ∀ i < J, params v d (J-1-i) (a i) (maps i).bits b
    (Readout.moving s.r (s.encoder β k f g h) (s.probes F opened maps) i).cap
  tape : ∀ i < J, QuotaK.Tape v (a i) (ShiftK.basis (s.stageMap F maps i))
  capacity : ∀ i < J, Data W
    ((Readout.moving s.r (s.encoder β k f g h) (s.probes F opened maps) i).cap : Int)
  width : ∀ i < J, (maps i).bits+2*n+2 ≤ W
  price : ∀ i < J, 12+ShiftK.cost (s.stagePlan F maps i) (AxisK.digits n β q) ≤ T
  low : ∀ i < J, 135*2^n ≤ a i
  mid : ∀ i < J, a i+(maps i).bits ≤ b
  sep : ∀ i < J, b+2^(maps i).bits ≤ d-offset (J-1-i)-3

theorem moving_readers (sh : ShiftK.Shared s β k q Q' f g h v d)
    (store : Stored s F opened maps β k q f g h J W T v a b d)
    (hk : k ≤ β) (bits : AxisK.digits n β q+4 ≤ W) (far : Addr H W (KeyK.within s d))
    (need : ∀ i < J, ∀ x, required (s.stagePlan F maps i) (a i) d (J-1-i) x → R x)
    (allow : ∀ i < J, ∀ x, R x → region (s.stagePlan F maps i) b d x) :
    ∀ Q, 0 < Q → Q ≤ 2^q → Readers fetch Q H W T R v (s.movers F opened maps β k f g h J) := by
  intro Q pos fits
  have one (i : Nat) (hi : i < J) :
      Reader (fetch (J-1-i)) false
        (Readout.moving s.r (s.encoder β k f g h) (s.probes F opened maps) i) Q H W T R v := by
    have ready : ShiftK.Shared (s.stagePlan F maps i) β k q Q' f g h v d :=
      ⟨sh.ptr,sh.num,sh.first,sh.second,sh.prepared,sh.modulus⟩
    have room : 80+offset (J-1-i)+3 ≤ d := by
      have := store.low i hi
      have := store.mid i hi
      have := store.sep i hi
      have := Nat.two_pow_pos n
      have := Nat.two_pow_pos (maps i).bits
      omega
    exact moving_reader _ (s.stage_answer F opened maps i β k Q f g h) ready (store.header i hi)
      room (store.tape i hi) (store.capacity i hi) hk pos fits bits (store.width i hi)
      (store.low i hi) (store.mid i hi) (store.sep i hi) far (store.price i hi)
      (need i hi) (allow i hi)
  have suffix (t i : Nat) (len : i+t = J) :
      Readers fetch Q H W T R v (s.remaining F opened maps β k f g h i t) := by
    induction t generalizing i with
    | zero => trivial
    | succ t ih =>
      rw [s.remaining_cons,Readers]
      refine ⟨?_,ih (i+1) (by omega)⟩
      rw [show (s.remaining F opened maps β k f g h (i+1) t).length = J-1-i by
        rw [Plan.remaining,List.length_map,List.length_range]; omega]
      exact one i (by omega)
  rw [← s.remaining_zero]
  exact suffix J 0 (Nat.zero_add _)

/-- A single protected region works even when the maps have different
numbers of address bits. Reserve the workspace up to the lowest header. -/
def familyRegion (b d J x : Nat) :=
  ShiftK.stable s d x ∧ (x < b ∨ d-offset (J-1)-3 ≤ x) ∧
    x ≠ 46 ∧ x ≠ 62 ∧ x ≠ 63 ∧ (x < 50 ∨ 55 < x)

theorem familyRegion_quiet (b d J : Nat) : Quiet (familyRegion s b d J) := by
  intro i hi
  obtain ⟨stable,_,neq,off,away,ok⟩ := hi
  have good := stable.1.1
  unfold QuotaK.retained at good
  exact ⟨by omega,neq,ok,off,away⟩

theorem familyRegion_need {i : Nat}
    (lo : 135*2^n ≤ a i) (mid : a i+(maps i).bits ≤ b)
    (sep : b+2^(maps i).bits ≤ d-offset (J-1-i)-3) :
    ∀ x, required (s.stagePlan F maps i) (a i) d (J-1-i) x → familyRegion s b d J x := by
  intro x hx
  obtain ⟨⟨stable,_⟩,neq,off,away,ok⟩ :=
    required_region (s.stagePlan F maps i) lo mid sep x hx
  refine ⟨stable,?_,neq,off,away,ok⟩
  have le : a i+(s.stagePlan F maps i).D.bits ≤ b := mid
  have pow := Nat.two_pow_pos n
  unfold required offset at hx
  unfold offset
  omega

theorem familyRegion_allow {i : Nat} (space : b+2^(maps i).bits ≤ d-offset (J-1)-3) :
    ∀ x, familyRegion s b d J x → region (s.stagePlan F maps i) b d x := by
  rintro x ⟨stable,whereAt,neq,off,away,ok⟩
  refine ⟨⟨stable,?_⟩,neq,off,away,ok⟩
  exact whereAt.imp_right (Nat.le_trans space)

theorem family_readers (sh : ShiftK.Shared s β k q Q' f g h v d)
    (store : Stored s F opened maps β k q f g h J W T v a b d)
    (hk : k ≤ β) (bits : AxisK.digits n β q+4 ≤ W) (far : Addr H W (KeyK.within s d))
    (space : ∀ i < J, b+2^(maps i).bits ≤ d-offset (J-1)-3) :
    ∀ Q, 0 < Q → Q ≤ 2^q →
      Readers fetch Q H W T (familyRegion s b d J) v (s.movers F opened maps β k f g h J) :=
  moving_readers s F opened maps sh store hk bits far
    (fun i hi => familyRegion_need s F maps (a:=a) (i:=i)
      (store.low _ hi) (store.mid _ hi) (store.sep _ hi))
    (fun i hi => familyRegion_allow s F maps (i:=i) (space i hi))

end MSSC.RAM.Flow.ScoreK
