import ClockSpectra.RadixGeneralSame
import ClockSpectra.RadixGeneralSlope

/-! When the normalized gap vanishes, each generation doubles the
number of upper tokens on a suitable physical branch. -/
namespace ClockSpectra.RadixGeneral
open Profile

inductive Chain (d : D) : Nat → W → Prop
  | one : Chain d 0 [0]
  | pair {n : Nat} {w g v : W} (l : Chain d n w) (r : Chain d n v)
      (hg : 0 ∉ g) (eq : low g=d) : Chain d (n+1) (w++g++v)

variable {P : Rules} {z : Bool} {l m u v : W} {d : D} {n : Nat} {w : W}

theorem Chain.size (h : Chain d n w) : w.count 0=2^n := by
  induction h with
  | one => rfl
  | pair _ _ hg _ ih jh =>
    rw [List.count_append,List.count_append,List.count_eq_zero_of_not_mem hg,ih,jh,Nat.pow_succ]
    omega

def sectionW (P : Rules) (x : Bool) (w : W) := stripe x (w.flatMap P)
def rootW (P : Rules) (w : W) := parity (w.flatMap P)
theorem node_word (P : Rules) (w : W) :
    Node (applyW P w) (rootW P w) (fun x => applyW P (sectionW P x w)) := by
  exact ⟨rfl,by intro x xs; simp [applyW,feed,sweep_stripe,sectionW,rootW]⟩

theorem Shape.low_root (h : Shape P) {w : W} (hw : 0 ∉ w) :
    rootW P w = bit (low w) := by
  have hh := node_word P w
  rw [h.T_low _ hw] at hh
  exact (hh.unique (nodeT _)).1

theorem Shape.low_section (h : Shape P) {w : W} (hw : 0 ∉ w) (x : Bool) :
    0 ∉ sectionW P x w ∧ low (sectionW P x w) = carry x (low w) := by
  have hz : 0 ∉ w.flatMap P := by
    intro he
    obtain ⟨i,hi,hj⟩ := List.mem_flatMap.mp he
    match i with
    | 0 => contradiction
    | 1 => simp [h.left] at hj
    | 2 => simp [h.right] at hj
  have hs : 0 ∉ sectionW P x w := by
    intro hs
    have hq := Binary.count_stripe 0 (w.flatMap P)
    have ho := List.count_pos_iff.mpr hs
    rw [List.count_eq_zero_of_not_mem hz] at hq
    unfold sectionW at ho
    cases x <;> omega
  have hh := node_word P w
  rw [h.T_low _ hw] at hh
  have he := congrFun (hh.unique (nodeT _)).2 x
  change applyW P (sectionW P x w) = T (carry x (low w)) at he
  rw [h.T_low _ hs] at he
  exact ⟨hs,T_unique he⟩

theorem gap_zero (z s : Bool) (l u : W) :
    let g := leftEnd z l + rightEnd s u
    bit g=(z ^^ s) ∧ low u+carry s g+low l=g := by
  intro g
  have h : bit g=(z ^^ s) := by
    unfold g
    cases z <;> cases s <;> simp [bit,leftEnd,rightEnd,digit] <;> omega
  refine ⟨h,?_⟩
  apply D.ext <;> simp only [carry,h] <;> unfold g <;>
    cases z <;> cases s <;> simp [leftEnd,rightEnd,digit] <;> omega

theorem section_append (P : Rules) (x : Bool) (w v : W) :
    sectionW P x (w++v) = sectionW P x w ++ sectionW P (x ^^ rootW P w) v := by
  simp only [sectionW,rootW,List.flatMap_append,Trace.stripe_append]
theorem root_append (P : Rules) (w v : W) :
    rootW P (w++v) = (rootW P w ^^ rootW P v) := by
  simp only [rootW,List.flatMap_append,parity_append]

theorem Same.step (h : Same P z l m u v)
    (hd : low m = leftEnd z l+rightEnd (z ^^ parity (P 0)) u)
    (hc : Chain (low m) n w) :
    rootW P w=parity (P 0) ∧ ∃ b, Chain (low m) (n+1) b ∧ sectionW P z w=l++b++u := by
  have hz := gap_zero z (z ^^ parity (P 0)) l u
  dsimp only at hz
  rw [←hd] at hz
  have hb : bit (low m) = parity (P 0) := by simpa using hz.1
  induction hc with
  | one =>
    refine ⟨by simp [rootW],_,Chain.pair Chain.one Chain.one h.hm rfl,?_⟩
    simp [sectionW,h.active]
  | @pair n w g t _ _ hg he ih jh =>
    obtain ⟨hr,b,hb',eb⟩ := ih
    obtain ⟨hs,c,hc',ec⟩ := jh
    have hrg := h.toShape.low_root hg
    rw [he,hb] at hrg
    constructor
    · rw [root_append,root_append,hr,hs,hrg];simp
    · let g' := sectionW P (z ^^ parity (P 0)) g
      obtain ⟨hg',he'⟩ := h.toShape.low_section hg (z ^^ parity (P 0))
      have hu : 0 ∉ u++g'++l := by simp [h.hu,h.hl,g',hg']
      have heq : low (u++g'++l)=low m := by
        rw [low_append,low_append,show low g'=_ from he',he]
        exact hz.2
      refine ⟨_,Chain.pair hb' hc' hu heq,?_⟩
      rw [section_append,section_append,root_append,hr,hrg,eb]
      simp [ec,g']


theorem Shape.lower_bound (h : Shape P) (w : W) : w.count 0 ≤ (w.flatMap P).length := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons i w ih =>
    rw [List.count_cons,List.flatMap_cons,List.length_append]
    have hp := h.pos
    by_cases hi : i=0
    · subst i;simp [-List.length_flatMap];omega
    · simp [hi,-List.length_flatMap];omega

theorem Same.grow (h : Same P z l m u v)
    (hd : low m = leftEnd z l+rightEnd (z ^^ parity (P 0)) u)
    (hc : Chain (low m) n w) (k : Nat) :
    ∃ xs, 2^(n+k) ≤ (run P (w.flatMap P) xs).length := by
  induction k generalizing n w with
  | zero =>
    exact ⟨[],by rw [Nat.add_zero,←hc.size,run];exact h.toShape.lower_bound _⟩
  | succ k ih =>
    obtain ⟨b,hb,eb⟩ := (h.step hd hc).2
    obtain ⟨ys,hy⟩ := ih hb
    obtain ⟨xs,hx⟩ := feed_surjective P (l.flatMap P) ys
    refine ⟨z::xs,?_⟩
    rw [run,sweep_stripe,show stripe z (w.flatMap P)=_ from eb,
      List.flatMap_append,List.flatMap_append,run_append,run_append,hx,
      List.length_append,List.length_append,show n+k.succ=n+1+k by omega]
    omega

theorem Same.zero_class (h : Same P z l m u v)
    (hd : low m = leftEnd z l+rightEnd (z ^^ parity (P 0)) u) :
    HasClass P .I := by
  apply Binary.classI
  intro hp
  obtain ⟨n,_,w,hw,he⟩ := (pulse_iff_consecutive P).mp hp
  have hz := nontrivial h.toShape he (by intro e;subst w;simp at hw)
  obtain ⟨i,j,hh⟩ := List.append_of_mem (List.count_pos_iff.mp hz)
  have hb := he.1
  rw [hh,List.flatMap_append,List.flatMap_cons] at hb
  obtain ⟨b,hb'⟩ := (bounded_append.mp (bounded_append.mp hb).2).1
  obtain ⟨xs,hx⟩ := h.grow hd Chain.one b
  simp only [Nat.zero_add,List.flatMap_cons,List.flatMap_nil,List.append_nil] at hx
  exact (Nat.not_le_of_gt (Nat.lt_two_pow_self (n:=b))) (Nat.le_trans hx (hb' xs))

end ClockSpectra.RadixGeneral
