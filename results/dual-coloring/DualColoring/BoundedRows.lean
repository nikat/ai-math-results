import DualColoring.BoundedCore
import DualColoring.UniformRows

/-!
# Execution of elementary rows by bounded loops

These loop identities work on the numerical algorithm itself. In a
right-to-left traversal a pivot sees the suffix of later points and
the rows already computed there. The continuation in schedule becomes
one final append. Applying the generated rows uses a single right fold.
-/

namespace DualColoring.Uniform.Bounded
open Square Convolution

theorem chain_fold (T : Ops) (z1 a b : Nat) :
    (chain T z1 a b).val =
      (List.range b).foldr (fun _ p => alu T true (alu T true p p) a) z1 := by
  induction b with
  | zero => rfl
  | succ b ih => simp only [chain, ih, List.range_succ_eq_map, List.foldr_cons, List.foldr_map]

theorem near_map (z1 a i n : Nat) :
    near z1 a i n = (List.range n).map (fun j => Move.mk (i+j) (i+j+1) z1 a) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [near, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Function.comp_def, Nat.add_zero, Nat.add_right_comm i 1, Nat.add_succ]

private def pivotBody (T : Ops) (z0 z1 : Nat) (d : Bool) (a j last u : Nat)
    (ms : List (Move Nat)) : List (Move Nat) :=
  let i := last - (ms.length+1)
  let sum := alu T false a u
  let c := if d then (invert T z0 z1 sum).val else sum
  Move.mk i j c (if d then c else z1) :: ms

private theorem pivot_fold (T : Ops) (z0 z1 : Nat) (d : Bool) (a j i : Nat)
    (us : List Nat) :
    (pivotRows T z0 z1 d a j i us).val =
      us.foldr (pivotBody T z0 z1 d a j (i + us.length)) [] ∧
    (pivotRows T z0 z1 d a j i us).val.length = us.length := by
  induction us generalizing i with
  | nil => exact ⟨rfl,rfl⟩
  | cons u us ih =>
    obtain ⟨eq,len⟩ := ih (i+1)
    have h : i + (us.length+1) = i+1 + us.length := by omega
    rw [List.length_cons,h,List.foldr_cons,←eq,pivotBody]
    simp only [len, show i+1 + us.length - (us.length+1) = i by omega]
    cases d <;> simp [pivotRows,len]

private theorem pivot_size (T : Ops) (z0 z1 : Nat) (d : Bool) (a j last : Nat)
    (us : List Nat) :
    (us.foldr (pivotBody T z0 z1 d a j last) []).length = us.length := by
  induction us <;> simp [pivotBody, *]

private theorem schedule_tail (T : Ops) (z0 z1 : Nat) (d : Bool) (i : Nat)
    (us : List Nat) (tail : List (Move Nat)) :
    (schedule T z0 z1 d i us tail).val = (schedule T z0 z1 d i us []).val ++ tail := by
  induction us generalizing i tail with
  | nil => rfl
  | cons a us ih =>
    simp only [schedule,List.append_nil]
    conv => rhs; rw [ih _ _]
    rw [ih (i+1) (_ ++ tail), List.append_assoc, List.append_assoc]

private def scheduleBody (T : Ops) (z0 z1 : Nat) (d : Bool) (last a : Nat)
    (st : List Nat × List (Move Nat)) : List Nat × List (Move Nat) :=
  let us := st.1
  let i := last - (us.length+1)
  let p := (pivotRows T z0 z1 d a i (i+1) us).val
  let n := near z1 a i us.length
  let before := if d then p else n.reverse
  let after := if d then n else p
  (a :: us, before ++ (st.2 ++ after))

private theorem schedule_fold (T : Ops) (z0 z1 : Nat) (d : Bool) (i : Nat)
    (us : List Nat) :
    us.foldr (scheduleBody T z0 z1 d (i + us.length)) ([],[]) =
      (us, (schedule T z0 z1 d i us []).val) := by
  induction us generalizing i with
  | nil => rfl
  | cons a us ih =>
    rw [List.length_cons,show i + (us.length+1) = i+1 + us.length by omega,
      List.foldr_cons,ih (i+1),scheduleBody]
    simp only [show i+1 + us.length - (us.length+1) = i by omega]
    conv => rhs; rw [schedule]
    simp only [List.append_nil]
    conv => rhs; rw [schedule_tail]

private theorem schedule_size (T : Ops) (z0 z1 : Nat) (d : Bool) (last : Nat)
    (us : List Nat) :
    let st := us.foldr (scheduleBody T z0 z1 d last) ([],[])
    st.1 = us ∧ st.2.length = us.length * (us.length - 1) := by
  induction us with
  | nil => exact ⟨rfl, rfl⟩
  | cons a us ih =>
    have e : us.length * (us.length-1) + us.length = us.length * us.length := by
      cases us.length <;> simp [Nat.mul_succ]
    have pv (i j : Nat) := (pivot_fold T z0 z1 d a j i us).2
    have ne (i : Nat) : (near z1 a i us.length).length = us.length := by
      rw [near_map,List.length_map,List.length_range]
    obtain ⟨first,len⟩ := ih
    simp only [List.foldr_cons,scheduleBody,first]
    refine ⟨trivial,?_⟩
    split <;> simp only [List.length_append, pv, ne, len, List.length_cons,
      List.length_reverse, Nat.add_sub_cancel, Nat.succ_mul] <;> omega

theorem rowLoop_fold (T : Ops) (z0 t : Nat) (X : Vec) (ms : List (Move Nat)) :
    (rowLoop T z0 t X ms).val = ms.foldr (fun m Y => (rowStep T z0 t m Y).val) X := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp only [rowLoop,bind_val,tick_val,List.foldr_cons,ih]

end DualColoring.Uniform.Bounded

namespace DualColoring.Uniform.Bounded
open Binary RAM RAM.Word Square Convolution

namespace Real

variable {Γ : Ctx} {W : Γ.X → CodeField} {t i j a b last : Γ.X → Nat}
    {d : Γ.X → Bool} {us : Γ.X → List Nat} {m : Γ.X → Move Nat} {X : Γ.X → Vec}

private theorem chainReady (hw : P Γ W) (ha : P Γ a) (hb : P Γ b) (sb : Small Γ b) :
    P Γ (fun x => (chain (direct (W x)).tab (W x).one (a x) (b x)).val) := by
  simp only [chain_fold]
  have sr : Small Γ (fun x => (List.range (b x)).length) :=
    sb.mono (by intro x; simp)
  refine (Real.range hb sb).foldr sr hw.one (fun x _ y =>
    Uniform.alu (direct (W x)).tab true (Uniform.alu (direct (W x)).tab true y y) (a x)) ?_
  intro Δ p _ y _ hy _
  have sq := Real.alu (hw.lift p) (Real.bool Δ true) hy hy
  exact Real.alu (hw.lift p) (Real.bool Δ true) sq (ha.lift p)

private theorem invertReady (hw : P Γ W) (hq : Small Γ (fun x => (W x).tab.q))
    (ha : P Γ a) :
    P Γ (fun x => (invert (direct (W x)).tab (W x).zero (W x).one (a x)).val) := by
  have steps : Small Γ (fun x => (W x).tab.q.log2 - 1) :=
    hq.mono (fun _ => Nat.le_trans (Nat.sub_le _ _) (Nat.log2_le_self _))
  have r := chainReady hw ha (hw.order.log.sub (Real.num Γ 1)) steps
  have s := Real.alu hw (Real.bool Γ true) r r
  have ans := (hw.order.lt (Real.num Γ 2)).cond hw.zero
    ((ha.beq hw.zero).cond hw.zero s)
  refine ans.eq fun x => ?_
  simp [invert,direct]
  split <;> rename_i h <;> first | (erw [ite_eq_left h]; rfl) | erw [ite_eq_right h]

private theorem nearReady (hw : P Γ W) (ha : P Γ a) (hi : P Γ i) (si : Small Γ i)
    (ht : P Γ t) (st : Small Γ t) :
    P Γ (fun x => near (W x).one (a x) (i x) (t x)) := by
  simp only [near_map]
  have sr : Small Γ (fun x => (List.range (t x)).length) :=
    st.mono (by intro x; simp)
  refine (Real.range ht st).map sr (fun x j =>
    Move.mk (i x + j) (i x + j + 1) (W x).one (a x)) ?_
  intro Δ p j hj mem
  have sj : Small Δ j := (st.lift p).mono fun y => Nat.le_of_lt (List.mem_range.mp (mem y))
  have sij := (si.lift p).add sj
  have ij := (hi.lift p).add hj sij
  exact Real.move ij (ij.add (Real.num Δ 1) sij.succ) (hw.one.lift p) (ha.lift p)

private theorem pivotReady (hw : P Γ W) (hq : Small Γ (fun x => (W x).tab.q))
    (hd : P Γ d) (ha : P Γ a) (hj : P Γ j) (hi : P Γ i) (si : Small Γ i) (hu : P Γ us)
    (su : Small Γ (fun x => (us x).length)) :
    P Γ (fun x => (pivotRows (direct (W x)).tab (W x).zero (W x).one
      (d x) (a x) (j x) (i x) (us x)).val) := by
  let body := fun x => pivotBody (direct (W x)).tab (W x).zero (W x).one
    (d x) (a x) (j x) (i x + (us x).length)
  have fold : P Γ (fun x => (us x).foldr (body x) []) := by
    refine hu.foldrFull su (Real.nil Γ) body ?_
    intro Δ p u ms hv hm _ suffix
    have sm : Small Δ (fun y => (ms y).length) := by
      refine (su.lift p).mono fun y => ?_
      obtain ⟨l,le,eq⟩ := suffix y
      rw [eq]
      unfold body
      rw [pivot_size]
      exact le.length_le
    have idx := ((hi.add hu.length (si.add su)).lift p).sub
      (hm.length.add (Real.num Δ 1) sm.succ)
    have sum := Real.alu (hw.lift p) (Real.bool Δ false) (ha.lift p) hv
    have inv := invertReady (hw.lift p) (hq.lift p) sum
    have c := (hd.lift p).cond inv sum
    have e := (hd.lift p).cond c (hw.one.lift p)
    exact (Real.move idx (hj.lift p) c e).cons hm sm
  exact fold.eq (fun _ => (pivot_fold _ _ _ _ _ _ _ _).1.symm)

private theorem scheduleReady (hw : P Γ W) (hq : Small Γ (fun x => (W x).tab.q))
    (hd : P Γ d) (hu : P Γ us) (su : Small Γ (fun x => (us x).length)) :
    P Γ (fun x => (schedule (direct (W x)).tab (W x).zero (W x).one
      (d x) 0 (us x) []).val) := by
  let body := fun x => scheduleBody (direct (W x)).tab (W x).zero (W x).one
    (d x) (0 + (us x).length)
  have fold : P Γ (fun x => (us x).foldr (body x) ([],[])) := by
    refine hu.foldrFull su ((Real.nil Γ).pair (Real.nil Γ)) body ?_
    intro Δ p a st ha hs _ suffix
    let n := fun y => (us (p.get y)).length
    have sizes (y : Δ.X) :
        (st y).1.length ≤ n y ∧ (st y).2.length ≤ n y * n y := by
      obtain ⟨l,hsub,eq⟩ := suffix y
      have le := hsub.length_le
      obtain ⟨first,len⟩ := schedule_size (direct (W (p.get y))).tab
        (W (p.get y)).zero (W (p.get y)).one (d (p.get y)) (0 + n y) l
      rw [eq]
      unfold body
      simp only [n] at first len
      rw [first,len]
      exact ⟨le,Nat.mul_le_mul le (Nat.le_trans (Nat.sub_le _ _) le)⟩
    have sn := su.lift p
    have sl : Small Δ (fun y => (st y).1.length) := sn.mono (fun y => (sizes y).1)
    have sm : Small Δ (fun y => (st y).2.length) := (sn.mul sn).mono (fun y => (sizes y).2)
    let idx := fun y => 0 + n y - ((st y).1.length+1)
    have hi : P Δ idx :=
      ((Real.num Δ 0).add (hu.length.lift p) ((Small.const Δ 0).add sn)).sub
        (hs.fst.length.add (Real.num Δ 1) sl.succ)
    have si : Small Δ idx := sn.mono fun y => by
      simp only [idx,n,Nat.zero_add]
      exact Nat.sub_le _ _
    have piv := pivotReady (hw.lift p) (hq.lift p) (hd.lift p) ha hi
      (hi.add (Real.num Δ 1) si.succ) si.succ hs.fst sl
    have adj := nearReady (hw.lift p) ha hi si hs.fst.length sl
    have sa : Small Δ (fun y => (near (W (p.get y)).one (a y) (idx y) (st y).1.length).length) :=
      sl.mono (by intro y; simp [near_map])
    have before := (hd.lift p).cond piv (adj.reverse sa)
    have after := (hd.lift p).cond adj piv
    have hb := hs.snd.append after sm (sl.mono (by
      intro y
      split
      · simp [near_map]
      · exact Nat.le_of_eq (pivot_fold _ _ _ _ _ _ _ _).2))
    refine (ha.cons hs.fst sl).pair (before.append hb (sl.mono ?_) ((sm.add sl).mono ?_))
    · intro y
      split
      · exact Nat.le_of_eq (pivot_fold _ _ _ _ _ _ _ _).2
      · simp [near_map]
    · intro y
      rw [List.length_append]
      apply Nat.add_le_add_left
      split
      · simp [near_map]
      · exact Nat.le_of_eq (pivot_fold _ _ _ _ _ _ _ _).2
  exact fold.snd.eq (fun x => congrArg Prod.snd
    (schedule_fold (direct (W x)).tab (W x).zero (W x).one (d x) 0 (us x)))

private theorem sliceReady {s : Γ.X → Mask} (hw : P Γ W) (ht : P Γ t) (st : Small Γ t)
    (hi : P Γ i) (useBit : Bool) (hx : P Γ X) (hs : P Γ s)
    (ss : Small Γ (fun x => (s x).length)) :
    P Γ (fun x => rowSlice (W x).zero (t x) (i x) useBit (X x) (s x)) := by
  let j := fun x => t x - 1 - i x
  have hj : P Γ j := (ht.sub (Real.num Γ 1)).sub hi
  have hmem := hj.mem hs ss
  cases useBit with
  | false =>
    refine (hmem.cond hw.zero (hx.read hs ss)).eq fun x => ?_
    simp [rowSlice,j]
  | true =>
    have bitMask := Real.setBit ht hj hs st ss
    have bound : Small Γ (fun x => (Square.setBit (t x) (j x) (s x)).length) :=
      st.mono (fun _ => mask_le (mem_setBit _ _ _))
    refine (hmem.cond hw.zero (hx.read bitMask bound)).eq fun x => ?_
    simp [rowSlice,j]

private theorem termReady {s : Γ.X → Mask} (hw : P Γ W) (ht : P Γ t) (st : Small Γ t)
    (hi : P Γ i) (hj : P Γ j) (hc : P Γ a) (hx : P Γ X)
    (hs : P Γ s) (ss : Small Γ (fun x => (s x).length)) :
    P Γ (fun x => rowTerm (direct (W x)).tab (W x).zero
      (t x) (i x) (j x) (a x) (X x) (s x)) := by
  let k := fun x => t x - 1 - j x
  have hk : P Γ k := (ht.sub (Real.num Γ 1)).sub hj
  have slice := sliceReady hw ht st hi true hx (hs.erase hk ss)
    (ss.mono (fun _ => List.erase_sublist.length_le))
  have scaled := Real.alu hw (Real.bool Γ true) hc slice
  refine ((hk.mem hs ss).cond scaled hw.zero).eq fun x => ?_
  simp [rowTerm,k]

private theorem rowReady (hw : P Γ W) (ht : P Γ t) (hk : ∀ x, t x ≤ Γ.k x)
    (hm : P Γ m) (hx : P Γ X) :
    D Γ (fun x => (rowStep (direct (W x)).tab (W x).zero (t x) (m x) (X x)).val) := by
  let f := fun (x : Γ.X) (s : Mask) =>
    let T := (direct (W x)).tab
    let z := (W x).zero
    let i := (m x).i
    tick (256*(t x+1)^2)
      (Uniform.alu T false (rowSlice z (t x) i false (X x) s)
        (Uniform.alu T false (rowTerm T z (t x) i i (m x).c (X x) s)
          (rowTerm T z (t x) i (m x).j (m x).d (X x) s)))
  refine Real.tab ht hk f ?_
  intro Δ p s hs hmem
  have st : Small Γ t := (Small.n Γ).mono (fun x => Nat.le_trans (hk x) (Γ.hk x))
  have ss : Small Δ (fun y => (s y).length) :=
    (st.lift p).mono (fun y => mask_le (hmem y))
  have w := hw.lift p
  have bound := st.lift p
  have rank := ht.lift p
  have y := hx.lift p
  have u := hm.lift p
  have lo := sliceReady w rank bound u.mi false y hs ss
  have left := termReady w rank bound u.mi u.mi u.mc y hs ss
  have right := termReady w rank bound u.mi u.mj u.md y hs ss
  exact Real.alu w (Real.bool Δ false) lo (Real.alu w (Real.bool Δ false) left right)

/-- All data-dependent row operands are computed by polynomial loops.
Each generated row then needs one dense tabulation with a polynomial body. -/
theorem change (hw : P Γ W) (hq : Small Γ (fun x => (W x).tab.q))
    (ht : P Γ t) (hk : ∀ x, t x ≤ Γ.k x)
    (hd : P Γ d) (hu : P Γ us) (hlen : ∀ x, (us x).length = t x)
    (ha : P Γ X) :
    D Γ (fun x => (Uniform.change (direct (W x)).tab (W x).zero (W x).one
      (t x) (d x) (us x) (X x)).val) := by
  have st : Small Γ t := (Small.n Γ).mono (fun x => Nat.le_trans (hk x) (Γ.hk x))
  have su : Small Γ (fun x => (us x).length) := st.mono (fun x => Nat.le_of_eq (hlen x))
  have program := scheduleReady hw hq hd hu su
  have size : Small Γ (fun x => (schedule (direct (W x)).tab (W x).zero (W x).one
      (d x) 0 (us x) []).val.length) :=
    (su.mul su).mono (by
      intro x
      rw [schedule_length,List.length_nil,Nat.add_zero]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  simp only [Uniform.change,bind_val,rowLoop_fold]
  refine program.foldr size ha.big (fun x m y =>
    (rowStep (direct (W x)).tab (W x).zero (t x) m y).val) ?_
  intro Δ p m y hm hy _
  exact rowReady (hw.lift p) (ht.lift p) (fun u => by rw [p.k u]; exact hk _) hm hy

end Real
end DualColoring.Uniform.Bounded
