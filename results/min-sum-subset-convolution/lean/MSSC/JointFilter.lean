import MSSC.JointSequence

/-!
Combine the joint coordinate selector with the first-moment retry loop.
The genuine pool uses only open cells. All moving pools are reused in
full at the start of every round.
-/
namespace MSSC.Joint
open Select Cells Mixed

variable {α : Type} {r : α → Int} {K B : Nat} {ps : List Pool} {cs : Groups α}

def genuine (w : Form r) (K : Nat) (cs : Groups α) : Pool :=
  ⟨K*cs.length,cs.flatten.map (Greedy.encode w)⟩

structure Ready (r : α → Int) (B K : Nat) (ps : List Pool) (cs : Groups α) : Prop where
  bitsPos : 0 < B
  widthPos : 0 < K
  width : ∀ c ∈ cs, c.length ≤ K
  bound : ∀ i ∈ cs.flatten, (r i).natAbs < 2^B
  size : ps.length = (bits K).length
  fits : ∀ P ∈ ps, P.events.length ≤ P.cap
  small : SmallPools B ps
  moving : ∀ P ∈ ps, Moving P

theorem Ready.pending (h : Ready r B K ps cs) (t : Trial r) :
    Ready r B K ps (Cells.pending t cs) := by
  refine { h with
    width := fun c hc => h.width c (List.mem_filter.mp hc).1
    bound := ?_ }
  intro i hi
  obtain ⟨c,hc,hi⟩ := List.mem_flatten.mp hi
  exact h.bound i (List.mem_flatten.mpr ⟨c,(List.mem_filter.mp hc).1,hi⟩)

theorem capacity (h : ∀ c ∈ cs, c.length ≤ K) :
    cs.flatten.length ≤ K * cs.length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.flatten_cons,List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add (ih (fun d hd => h _ (List.mem_cons_of_mem _ hd)))
      (h c List.mem_cons_self)

def digits (w : Form r) (B K : Nat) (ps : List Pool) (cs : Groups α) :=
  coordinates B K (genuine w K cs) ps

theorem digits_spec (w : Form r) (h : Ready r B K ps cs) :
    let ds := digits w B K ps cs
    Safe ds ∧ Caps (ps.length+1) B 1 ps (bits K) ds ∧
      2 * mistakes (genuine w K cs) ds ≤ cs.length := by
  refine coordinates_spec (N:=cs.length) h.bitsPos h.widthPos rfl ?_ ?_ h.size h.moving
  · intro P hp
    rcases List.mem_cons.mp hp with rfl|hm
    · simp only [genuine,List.length_map]; exact capacity h.width
    exact h.fits _ hm
  · intro P hp e he
    rcases List.mem_cons.mp hp with rfl|hm
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
      simp only [Greedy.encode,w.eq]
      exact h.bound x hx
    exact h.small _ hm e he

def trial (w : Form r) (ds : List Digit) (ok : Safe ds) : Trial r where
  keep i := survive ds (Greedy.encode w i)
  preserves := by
    intro i hi
    apply List.all_eq_true.mpr
    intro d hd
    obtain ⟨hp,hq⟩ := ok d hd
    have e := w.eq i
    apply decide_eq_true
    exact Filter.noFalseNegative (by omega) (by omega)
      (show w.x i + w.y i = w.z i by omega)

theorem mistakes_eq (w : Form r) (K : Nat) (cs : Groups α) (ds : List Digit) (ok : Safe ds) :
    mistakes (genuine w K cs) ds = falseHits (trial w ds ok) cs := by
  simp only [mistakes,genuine,List.filter_map,List.filter_filter,List.length_map,
    Function.comp_def,bad,Greedy.encode,w.eq,falseHits,trial,Bool.and_comm]

def round (w : Form r) (h : Ready r B K ps cs) : Trial r :=
  trial w (digits w B K ps cs) (digits_spec w h).1

theorem round_half (w : Form r) (h : Ready r B K ps cs) :
    2 * falseHits (round w h) cs ≤ cs.length := by
  rw [round,←mistakes_eq w K]
  exact (digits_spec w h).2.2

def retry (w : Form r) {cs : Groups α} (h : Ready r B K ps cs) : Nat → List (Trial r)
  | 0 => []
  | k+1 =>
    let t := round w h
    t :: retry w (h.pending t) k

theorem retry_budget (w : Form r) (h : Ready r B K ps cs) (k : Nat) :
    Budget (retry w h k) cs ∧ (retry w h k).length = k := by
  induction k generalizing cs with
  | zero => exact ⟨trivial,rfl⟩
  | succ k ih =>
    obtain ⟨ok,len⟩ := ih (h.pending (round w h))
    exact ⟨⟨round_half w h,ok⟩,congrArg Nat.succ len⟩

def trials (w : Form r) (h : Ready r B K ps cs) : List (Trial r) :=
  retry w h (cs.length.log2+1)

theorem complete (w : Form r) (h : Ready r B K ps cs) :
    (passes (trials w h) cs).2 = [] ∧
    finish (trials w h) cs = (passes (trials w h) cs).1 := by
  unfold trials
  obtain ⟨ok,len⟩ := retry_budget w h (cs.length.log2+1)
  exact no_fallback ok (by rw [len]; exact Nat.lt_log2_self)

end MSSC.Joint
