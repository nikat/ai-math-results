import MSSC.ExactSequence
import MSSC.JointFilter

/-! Use the product of the selected multipliers as the only modulus
for the entire round. Repeat on the cells still containing a false hit. -/
namespace MSSC.ExactFilter
open Cells Mixed

variable {α : Type} {r : α → Int} {K B J : Nat} {ps : List Joint.Pool} {cs : Groups α}

structure Ready (r : α → Int) (B K J : Nat) (ps : List Joint.Pool) (cs : Groups α) : Prop where
  stagesPos : 0 < J
  bitsPos : 0 < B
  widthPos : 0 < K
  width : ∀ c ∈ cs, c.length ≤ K
  bound : ∀ i ∈ cs.flatten, (r i).natAbs < 2^B
  size : ps.length = J
  fits : ∀ P ∈ ps, P.events.length ≤ P.cap
  small : Joint.SmallPools B ps
  moving : ∀ P ∈ ps, Joint.Moving P

theorem Ready.pending (h : Ready r B K J ps cs) (t : Trial r) :
    Ready r B K J ps (Cells.pending t cs) := by
  refine { h with
    width := fun c hc => h.width c (List.mem_filter.mp hc).1
    bound := ?_ }
  intro i hi
  obtain ⟨c,hc,hi⟩ := List.mem_flatten.mp hi
  exact h.bound i (List.mem_flatten.mpr ⟨c,(List.mem_filter.mp hc).1,hi⟩)

def trial (r : α → Int) (Q : Nat) : Trial r where
  keep i := hit Q (r i)
  preserves := by intro i hi; simp [hit,hi]

def selected (w : Form r) (B K J : Nat) (ps : List Joint.Pool) (cs : Groups α) :=
  moduli B K J (Joint.genuine w K cs) ps

def round (w : Form r) (_h : Ready r B K J ps cs) : Trial r :=
  trial r (selected w B K J ps cs).prod

theorem round_spec (w : Form r) (h : Ready r B K J ps cs) :
    Caps (J+1) B (2^bitWidth J K) 1 1 ps (selected w B K J ps cs) ∧
      2 * falseHits (round w h) cs ≤ cs.length := by
  have spec := moduli_spec (g:=Joint.genuine w K cs) (N:=cs.length)
    h.stagesPos h.bitsPos h.widthPos rfl (by
      intro P hp
      rcases List.mem_cons.mp hp with rfl|hm
      · simp only [Joint.genuine,List.length_map]; exact Joint.capacity h.width
      exact h.fits _ hm) (by
      intro P hp e he
      rcases List.mem_cons.mp hp with rfl|hm
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
        simp only [Greedy.encode,w.eq]
        exact h.bound x hx
      exact h.small _ hm e he) h.size h.moving
  refine ⟨spec.1,?_⟩
  have k := spec.2
  simp only [Joint.genuine,List.filter_map,List.filter_filter,List.length_map,
    Function.comp_def,Joint.bad,Greedy.encode,w.eq,falseHits,round,trial,selected,keep,
    Bool.and_comm] at k ⊢
  exact k

theorem modulus_bound {n β : Nat} (w : Form r) (h : Ready r B K J ps cs)
    (hk : K ≤ 2^n) (hb : B ≤ n+β+10) :
    let rs := selected w B K J ps cs
    rs.length = J ∧ 0 < rs.prod ∧ rs.prod ≤ (n+β+2)^(24*J+1) * 2^n := by
  obtain ⟨len,pos,le⟩ := (round_spec w h).1.prod
  rw [h.size] at le len
  exact ⟨len,pos,Nat.le_trans le (schedule_bound hk hb)⟩

def retry (w : Form r) {cs : Groups α} (h : Ready r B K J ps cs) : Nat → List (Trial r)
  | 0 => []
  | k+1 =>
    let t := round w h
    t :: retry w (h.pending t) k

theorem retry_budget (w : Form r) (h : Ready r B K J ps cs) (k : Nat) :
    Budget (retry w h k) cs ∧ (retry w h k).length = k := by
  induction k generalizing cs with
  | zero => exact ⟨trivial,rfl⟩
  | succ k ih =>
    obtain ⟨ok,len⟩ := ih (h.pending (round w h))
    exact ⟨⟨(round_spec w h).2,ok⟩,congrArg Nat.succ len⟩

def trials (w : Form r) (h : Ready r B K J ps cs) :=
  retry w h (cs.length.log2+1)

theorem complete (w : Form r) (h : Ready r B K J ps cs) :
    (passes (trials w h) cs).2 = [] ∧
    finish (trials w h) cs = (passes (trials w h) cs).1 := by
  unfold trials
  obtain ⟨ok,len⟩ := retry_budget w h (cs.length.log2+1)
  exact no_fallback ok (by rw [len]; exact Nat.lt_log2_self)

end MSSC.ExactFilter
