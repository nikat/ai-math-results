import ClockSpectra.EqualAffineInverse

/-! Normalize the inverse pair to a single source and the adding
machine. Both inverse actions have positive token spellings. -/
namespace ClockSpectra.EqualAffine
open Same Opposite AffineThree

def alpha (P : Rules) := pos P false false
def beta (P : Rules) := offset P false - alpha P
def gamma (P : Rules) := (alpha P + pos P false true + 1)/2
def eta (P : Rules) := offset P false - gamma P
def pre (P : Rules) := gamma P + beta P - bridge P false
def post (P : Rules) := eta P + alpha P - bridge P true
def period (P : Rules) := 1 + post P - pre P

def U (P : Rules) := T (alpha P) ⋆ act P 1 ⋆ T (beta P)
def V (P : Rules) := T (gamma P) ⋆ act P 2 ⋆ T (eta P)
def back (P : Rules) := T (bridge P false) ⋆ act P 2 ⋆ T (bridge P true)
def Uinv (P : Rules) := T (-beta P) ⋆ back P ⋆ T (-alpha P)

variable {P : Rules}

theorem Layout.params (h : Layout P) (hk : K P = 0) :
    pre P + post P = delta P ∧ 2*period P = err P := by
  have ha := h.odd_gap false
  have hb := h.bridge_cast hk false
  have hc := h.bridge_cast hk true
  unfold period pre post eta beta gamma alpha err delta
  unfold K D delta err at hk
  unfold distance at hb hc
  unfold gap at ha hk ⊢
  simp at hb hc
  omega

theorem Layout.machine (h : Layout P) : act P 0 = T 1 := by
  have step (x : Bool) : sweep P (true ^^ x) (P 0) = if x then P 0 else [] := by
    rw [h.copy];cases x <;> simp [sweep,h.copy]
  funext p i
  induction i generalizing p with
  | zero =>
    change (true ^^ ((true ^^ p 0) ^^ parity (P 0))) = _
    simp [h.copy,T,digit]
  | succ i ih =>
    obtain ⟨x,q,rfl⟩ := split_input p
    rw [act,op_step,step,T_step]
    cases x
    · change op P true [] q i = T 0 q i
      rw [op_nil,T_zero]
    · exact ih q

theorem Layout.inc (h : Layout P) (l : Nat) : inc P l = T l := by
  induction l with
  | zero => simp [EqualAffine.inc,shifts]
  | succ l ih =>
    unfold EqualAffine.inc at *
    rw [shifts_succ,op_append,show op P true (P 0) = T 1 from h.machine,ih,T_add]
    congr 1;omega

theorem Layout.unsplit (h : Layout P) (x : Bool) :
    bit P false x = (x ^^ digit (alpha P)) := by
  have he : bit P false false = digit (alpha P) := by
    unfold digit alpha pos
    cases hv : bit P false false <;> simp <;> omega
  cases x <;> simp [h.flip,he]

theorem Layout.normal (h : Layout P) : Sections (U P) false (U P) (V P) := by
  intro x p
  let y := bit P false x
  let z := y ^^ parity (row P false)
  have hy : (y.toNat : Int) = (x.toNat : Int) + alpha P - 2*Same.carry (alpha P) x := by
    unfold y;rw [h.unsplit];unfold digit Same.carry
    by_cases he : alpha P%2 = 1 <;> cases x <;> simp [he] <;> omega
  have hz : z = (x ^^ digit (beta P)) := by
    have ep : parity (row P false) = digit (offset P false) := by
      unfold parity digit offset
      simp;omega
    unfold z y
    rw [ep,h.unsplit]
    unfold digit beta
    by_cases ha : alpha P%2 = 1 <;> by_cases hb : offset P false%2 = 1 <;>
      cases x <;> simp [ha,hb] <;> omega
  have hz' : (x.toNat : Int) = (z.toNat : Int) + beta P - 2*Same.carry (beta P) z := by
    rw [hz];unfold digit Same.carry
    by_cases he : beta P%2 = 1 <;> cases x <;> simp [he] <;> omega
  have hl := h.len false x
  change pos P false x + 2*(right P false x:Int) + (z.toNat:Int) = _ at hl
  have hp : pos P false x = 2*(left P false x:Int)-y.toNat := rfl
  have hi : Same.carry (alpha P) x + left P false x = (if x then gamma P else alpha P) ∧
      (right P false x:Int) + Same.carry (beta P) z = (if x then eta P else beta P) := by
    unfold eta beta gamma alpha at *
    cases x <;> simp at * <;> omega
  change T (beta P) (act P (letter false) (T (alpha P) (prepend x p))) = _
  rw [T_step,← h.unsplit,h.step,T_step,h.inc,h.inc]
  change prepend (z ^^ digit (beta P))
      (T (Same.carry (beta P) z) (T (right P false x)
        (act P (letter x) (T (left P false x) (T (Same.carry (alpha P) x) p))))) = _
  rw [show (z ^^ digit (beta P)) = x by simp [hz],Bool.xor_false]
  have ht (a b : Int) (q : Mask) : T b (T a q) = T (a+b) q := congrFun (T_add a b) q
  rw [ht,ht,hi.1,hi.2]
  cases x <;> rfl

theorem Layout.inverse_pair (h : Layout P) (hk : K P = 0) :
    act P 1 ⋆ back P = id ∧ back P ⋆ act P 1 = id := by
  have ha := Singleton.identity_op (h.pair_id hk (w := pairWord P false 0 (bridge P true))
    ⟨false,0,_,rfl,by simp⟩)
  have hb := Singleton.identity_op (h.pair_id hk (w := pairWord P true (bridge P false) 0)
    ⟨true,_,0,rfl,by simp⟩)
  have hc (i : Nat) : op P true ((copies i).flatMap P) = T i := h.inc i
  simp only [pairWord,List.flatMap_append,List.flatMap_cons,op_append,hc,Int.ofNat_zero,
    T_zero,Same.left_id,Same.right_id] at ha hb
  exact ⟨ha,hb⟩

theorem Layout.inverse (h : Layout P) (hk : K P = 0) :
    U P ⋆ Uinv P = id ∧ Uinv P ⋆ U P = id := by
  have ht (i : Int) (f : Act) : T i ⋆ (T (-i) ⋆ f) = f := by
    rw [← Same.assoc,T_add,show i+ -i = 0 by omega,T_zero,Same.left_id]
  have ht' (i : Int) (f : Act) : T (-i) ⋆ (T i ⋆ f) = f := by
    rw [← Same.assoc,T_add,show -i+i = 0 by omega,T_zero,Same.left_id]
  obtain ⟨ha,hb⟩ := h.inverse_pair hk
  constructor
  · simp only [U,Uinv,Same.assoc,ht]
    rw [← Same.assoc (act P 1),ha,Same.left_id,T_add,show alpha P+ -alpha P=0 by omega,T_zero]
  · simp only [U,Uinv,Same.assoc,ht']
    rw [← Same.assoc (back P),hb,Same.left_id,T_add,show -beta P+beta P=0 by omega,T_zero]

theorem second (P : Rules) : T (pre P) ⋆ Uinv P ⋆ T (post P) = V P := by
  have ht (i j : Int) (f : Act) : T i ⋆ (T j ⋆ f) = T (i+j) ⋆ f := by
    rw [← Same.assoc,T_add]
  simp only [Uinv,back,V,Same.assoc,ht,T_add]
  rw [show pre P+(-beta P+bridge P false)=gamma P by unfold pre;omega,
    show (bridge P true:Int)+ -alpha P+post P=eta P by unfold post;omega]

end ClockSpectra.EqualAffine
