import MSSC.RadixRead
import MSSC.RadixBounds
import MSSC.RadixScan

/-! At each address only the two count cells of its record can
change. The prefix minimum remains readable throughout the scan. -/
namespace MSSC.RAM.Flow.Radix
open Butterfly
variable {n β k H W src : Nat} {m t : Mem} {f g : Table n}

def report (β k : Nat) (f g : Table n) (m : Mem) : Spec n where
  cells a j := ∃ b : Nat, b ≤ 1 ∧ j = recordAddr n (offset a)+1+b
  val a j := let ptr := recordAddr n (offset a)
             digit n (target k a (m ptr) (j-(ptr+1))) ((products β k f g).atMask a)
  far := by
    rintro a j ⟨b,h,rfl⟩
    unfold recordAddr
    omega
  disjoint := by
    rintro a c j ⟨b,h,rfl⟩ ⟨d,hd,eq⟩
    unfold recordAddr at eq
    omega

theorem report_miss (β k : Nat) (f g : Table n) (m : Mem) {j : Nat}
    (away : j < recordAddr n 0 ∨ recordAddr n (2^n) ≤ j ∨
      ∃ i : Nat, j = recordAddr n i) : ∀ a, ¬(report β k f g m).cells a j := by
  rintro a ⟨b,hb,eq⟩
  have lt := offset_lt a
  rcases away with h|h|⟨i,h⟩ <;> unfold recordAddr at * <;> omega

theorem read_action (cur : Scale.Scaled β k f g m)
    (prod : Holds m src (products β k f g))
    (far : recordAddr n (2^n) ≤ src) (last : Addr H W (src+2^n))
    (high : 256*2^n ≤ H) (bits : 3*n+2*payload n k+14 ≤ W) :
    Action (report β k f g m) read k src (recordAddr n 0) H W (48*n+16*k+192) m := by
  intro a u cursor num old
  have eq := old (src+offset a) (by unfold recordAddr at far; omega)
    (report_miss β k f g m (.inr (.inl (by omega))))
  have back := old (recordAddr n (offset a)) (by unfold recordAddr; omega)
    (report_miss β k f g m (.inr (.inr ⟨_,rfl⟩)))
  have lo : 0 ≤ m (recordAddr n (offset a)) := by
    obtain ⟨i,_,h⟩ := (cur.minima (ix a)).1
    change Refine.pref β k f i + Refine.pref β k g (other (ix a) i) =
      m (recordAddr n (offset a)) at h
    rw [←h]
    exact Int.add_nonneg (Refine.pref_bound ..).1 (Refine.pref_bound ..).1
  have fit : Data W ((products β k f g).atMask a) :=
    Nat.le_trans (Kron.width_of_pow (products_small β k f g a)) (by omega)
  obtain ⟨v,l,cap,ev,out,keep,base⟩ := read_eval a cursor.toBase cursor.src cursor.dst num
    (eq.trans (prod a)) back lo (target_lt cur a 0 (by decide))
    (products_nonneg β k f g a) fit far last high bits
  have big : 64 ≤ recordAddr n (offset a) := by unfold recordAddr; omega
  refine ⟨_,_,cap,ev,(keep 26 (by omega) (by omega) (by omega) (by omega)).trans num,?_,?_⟩
  · rintro j ⟨b,hb,rfl⟩
    simp only [report,Nat.add_sub_cancel_left]
    exact out b hb
  · intro j stable miss
    by_cases e : j = 32
    · subst j; exact base
    · exact keep _ (by unfold Stable at stable; omega) stable.2
        (fun h => miss ⟨0,by decide,h⟩) (fun h => miss ⟨1,by decide,h⟩)

theorem report_counts (cur : Scale.Scaled β k f g m) (bits : 2*n+3 ≤ W)
    (out : ∀ a j, (report β k f g m).cells a j → t j = (report β k f g m).val a j)
    (keep : ∀ j, Saved j → (∀ a, ¬(report β k f g m).cells a j) → t j = m j) :
    Refine.Counts W β k f g t := by
  have room := Pack.base_room n
  have eq (j : Nat) (hj : j < 2 ∨ j = 8 ∨ j = 9 ∨ Pack.base n ≤ j) : t j = m j :=
    keep _ (by unfold Saved Stable; omega) (report_miss _ _ _ _ _
      (by unfold recordAddr; omega))
  have same (i : Index n) : t (recordAddr n i.val) = m (recordAddr n i.val) :=
    keep _ (by unfold Saved Stable recordAddr; omega)
      (report_miss _ _ _ _ _ (Or.inr (.inr ⟨i.val,rfl⟩)))
  have current : Refine.Current β k f g t := by
    refine ⟨cur.arrays.frame (fun j hj => eq j (by unfold Copy.Protected at hj; omega)),
      (eq 8 (by omega)).trans cur.left,(eq 9 (by omega)).trans cur.level,?_⟩
    intro i
    change MinimumOn _ _ (t (recordAddr n i.val))
    rw [same]
    exact cur.minima i
  have readAt (i : Index n) (b : Nat) (hb : b ≤ 1) :
      let v := t (recordAddr n i.val+1+b)
      (0 < v ↔ Refine.Tag β k f g i (t (recordAddr n i.val)) b) ∧ 0 ≤ v ∧ Data W v := by
    obtain ⟨a,rfl⟩ := ix_surjective i
    have value := out a (recordAddr n (offset a)+1+b) ⟨b,hb,rfl⟩
    simp only [report,Nat.add_sub_cancel_left] at value
    dsimp only
    rw [same,show (ix a).val = offset a from rfl,value]
    exact ⟨products_tag cur a b hb,digit_fit n _ _ bits⟩
  have zero (i : Index n) := readAt i 0 (by decide)
  have one (i : Index n) := readAt i 1 (by decide)
  exact ⟨current,fun i => (zero i).1,fun i => (one i).1,
    fun i => ⟨(zero i).2.1,(one i).2.1⟩,fun i => ⟨(zero i).2.2,(one i).2.2⟩⟩

end MSSC.RAM.Flow.Radix
