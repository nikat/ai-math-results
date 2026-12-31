import MSSC.ScoreFetch
import MSSC.ScoreTypes

/-! A moving trial can reload its parameters from the common score
input for each modulus. The score accumulator and the caller's loop
registers survive the entire moving count. -/
namespace MSSC.RAM.Flow.ScoreK
open Covering Covering.Tier Joint ExactFilter

variable {n β k q Q Q' a b d j H W T : Nat} {f g h : Table n} {v m : Mem}
  {P : Pool} {R : Nat → Prop} (s : Plan n)

def region (b d i : Nat) : Prop :=
  ShiftK.saved s b d i ∧ i ≠ 46 ∧ i ≠ 62 ∧ i ≠ 63 ∧ (i < 50 ∨ 55 < i)

theorem region_quiet (b d : Nat) : Quiet (region s b d) := by
  intro i hi
  obtain ⟨saved,neq,off,away,ok⟩ := hi
  have good := saved.1.1.1
  unfold QuotaK.retained at good
  exact ⟨by omega,neq,ok,off,away⟩

/-- Input needed by this map. The modulus is supplied by the caller. -/
def required (a d j i : Nat) : Prop :=
  i < 2 ∨ i = 8 ∨ i = 9 ∨ i = 32 ∨ 40 ≤ i ∧ i ≤ 42 ∨ i = 49 ∨
  64 ≤ i ∧ i < 135*2^n ∨ a ≤ i ∧ i < a+s.D.bits ∨
  d-offset j-3 ≤ i ∧ i ≤ d-offset j ∨ i = d+1 ∨ d+3 ≤ i ∧ i < ShapeK.base s d

theorem required_region (lo : 135*2^n ≤ a) (mid : a+s.D.bits ≤ b)
    (sep : b+2^s.D.bits ≤ d-offset j-3) :
    ∀ i, required s a d j i → region s b d i := by
  have pow := Nat.two_pow_pos n
  have len := Nat.two_pow_pos s.D.bits
  intro i hi
  unfold region ShiftK.saved ShiftK.stable KeyK.kept QuotaK.retained
  unfold required offset at hi
  unfold offset at sep
  omega

private theorem recover (sh : ShiftK.Shared s β k q Q' f g h v d)
    (src : params v d j a s.D.bits b P.cap) (read : QuotaK.Tape v a (ShiftK.basis s.D))
    (anchored : Anchor R v m) (modulus : m 46 = Q)
    (need : ∀ i, required s a d j i → R i) :
    ShiftK.Shared s β k q Q f g h m d ∧ params m d j a s.D.bits b P.cap ∧
      QuotaK.Tape m a (ShiftK.basis s.D) := by
  have same (i : Nat) (hi : required s a d j i) := anchored i (need i hi)
  have data (i : Nat) (hi : d+3 ≤ i) (top : i < ShapeK.base s d) :=
    same i (by unfold required; omega)
  have header (i : Nat) (hi : d-offset j-3 ≤ i) (top : i ≤ d-offset j) :=
    same i (by unfold required; omega)
  have base := ShapeK.base_eq (s:=s) (d:=d)
  refine ⟨⟨(same 49 (by unfold required; omega)).trans sh.ptr,
    (same (d+1) (by unfold required; omega)).trans sh.num,sh.first.change ?_,
    sh.second.change ?_,sh.prepared.transfer ?_,modulus⟩,?_,QuotaK.tape_congr read ?_⟩
  · intro i hi top
    rw [ShapeK.span_tp] at top
    unfold ShapeK.srcA at hi top
    exact data i (by omega) (by omega)
  · intro i hi top
    rw [ShapeK.span_jp] at top
    unfold ShapeK.srcC ShapeK.srcA at hi top
    exact data i (by omega) (by omega)
  · intro i hi
    exact same i (by unfold required; omega)
  · obtain ⟨x,y,z,c⟩ := src
    exact ⟨(header _ (by omega) (by omega)).trans x,
      (header _ (by omega) (by omega)).trans y,(header _ (by omega) (by omega)).trans z,
      (header _ (by omega) (by omega)).trans c⟩
  · intro i hi top
    rw [ShiftK.basis_length] at top
    exact same i (by unfold required; omega)

theorem moving_reader (eq : ShiftK.answer s β k Q f g h = count Q P)
    (sh : ShiftK.Shared s β k q Q' f g h v d) (src : params v d j a s.D.bits b P.cap)
    (room : 80+offset j+3 ≤ d) (read : QuotaK.Tape v a (ShiftK.basis s.D))
    (hc : Data W (P.cap : Int)) (hk : k ≤ β) (pos : 0 < Q) (fits : Q ≤ 2^q)
    (bits : AxisK.digits n β q+4 ≤ W) (width : s.D.bits+2*n+2 ≤ W)
    (lo : 135*2^n ≤ a) (mid : a+s.D.bits ≤ b) (sep : b+2^s.D.bits ≤ d-offset j-3)
    (far : Addr H W (KeyK.within s d))
    (price : 12+ShiftK.cost s (AxisK.digits n β q) ≤ T)
    (need : ∀ i, required s a d j i → R i) (allow : ∀ i, R i → region s b d i) :
    Reader (fetch j) false P Q H W T R v := by
  intro m anchor zero one modulus _
  obtain ⟨ready,header,tape⟩ := recover s sh src read anchor modulus need
  obtain ⟨t,l,time,run,z,o,out,cap,save⟩ :=
    fetch_eval s ready zero one header room tape hc hk pos fits bits width lo mid (by omega) far
  rw [eq] at out
  have pow := Nat.two_pow_pos n
  have reg (i : Nat) (hi : i = 46 ∨ 50 ≤ i ∧ i ≤ 54 ∨ 56 ≤ i ∧ i ≤ 63) : t i = m i :=
    save i (by unfold ShiftK.saved ShiftK.stable KeyK.kept QuotaK.retained; omega) (by omega)
  refine ⟨_,_,Nat.le_trans time price,run,z,o,out,cap,reg 54 (by decide),?_⟩
  intro i hi
  rcases hi with hi | hi
  · obtain ⟨ok,_,_,_,away⟩ := allow i hi
    exact save i ok (by omega)
  · exact reg i (by omega)

theorem moving_reader_region (eq : ShiftK.answer s β k Q f g h = count Q P)
    (sh : ShiftK.Shared s β k q Q' f g h v d) (src : params v d j a s.D.bits b P.cap)
    (room : 80+offset j+3 ≤ d) (read : QuotaK.Tape v a (ShiftK.basis s.D))
    (hc : Data W (P.cap : Int)) (hk : k ≤ β) (pos : 0 < Q) (fits : Q ≤ 2^q)
    (bits : AxisK.digits n β q+4 ≤ W) (width : s.D.bits+2*n+2 ≤ W)
    (lo : 135*2^n ≤ a) (mid : a+s.D.bits ≤ b) (sep : b+2^s.D.bits ≤ d-offset j-3)
    (far : Addr H W (KeyK.within s d))
    (price : 12+ShiftK.cost s (AxisK.digits n β q) ≤ T) :
    Reader (fetch j) false P Q H W T (region s b d) v :=
  moving_reader s eq sh src room read hc hk pos fits bits width lo mid sep far price
    (required_region s lo mid sep) (fun _ hi => hi)

end MSSC.RAM.Flow.ScoreK
