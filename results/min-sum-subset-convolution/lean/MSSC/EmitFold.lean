import MSSC.EmitBody

/-! An output-sensitive traversal. We charge each client invocation
to one new report and the remaining steps to input records. -/
namespace MSSC.RAM.Flow.OrderK
open List

variable {H W w a b c r i j N T : Nat} {m s t : Mem}
  {act : Cmd} {ds expected : List Report} {ps : List Int} {x y : Int}
  {R : Mem → List Report → Prop} {work : Nat → Prop}

variable {u : EmitState} {xs ys : List Entry}

theorem emit_prefix (u : EmitState) (xs : List Entry) :
    u.output <+: (xs.foldl emitStep u).output := by
  induction xs generalizing u with
  | nil => exact List.prefix_refl _
  | cons x xs ih =>
    exact List.IsPrefix.trans ⟨_,rfl⟩ (ih (emitStep u x))

def traverse (act : Cmd) := Cmd.loop 22 2 (.seq fetch (handle act))

theorem traverse_eval (v : Visitor act H W T b N work R expected)
    (h : R m u.output) (state : Stacked m b W u)
    (done : Emitted ys u) (low : ∀ e ∈ xs, u.lastKey ≤ e.1)
    (prior : ∀ d ∈ ys, ∀ e ∈ xs, tagsFirst d e)
    (sorted : xs.Pairwise emitOrder) (want : (xs.foldl emitStep u).output = expected)
    (zero : m 2 = 0) (one : m 3 = 1) (base : m 33 = b) (src : m 20 = a)
    (size : m 22 = xs.length) (tape : Tape m a xs)
    (lo : 80 ≤ a) (hi : 80 ≤ b) (last : Addr H W (a+2*xs.length)) (far : Addr H W (b+N))
    (sep : ∀ j, a ≤ j → j < a+2*xs.length → Away b N j ∧ ¬work j)
    (total : ys.length+xs.length ≤ N) (fit : Fit w xs) (bits : w+4 ≤ W) :
    ∃ t l, l + u.output.length*(T+5) ≤ 23*xs.length+1+expected.length*(T+5) ∧
      Eval H W (traverse act) m t l ∧ R t expected ∧ Preserved work b N m t := by
  have reg := last.down (j:=22) (by omega)
  induction xs generalizing m a ys u with
  | nil =>
    change u.output = expected at want
    exact ⟨_,1,by rw [want]; simp,.done reg (by rw [size]; simp),want ▸ h,fun _ _ _ _ => rfl⟩
  | cons e xs ih =>
    obtain ⟨key,val⟩ := e
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    have next : u.lastKey ≤ key := low _ List.mem_cons_self
    have done' := done.push (x:=(key,val)) next (fun _ h => prior _ h _ List.mem_cons_self)
    have tags (d : Entry) (hd : d ∈ ys ++ [(key,val)]) (e : Entry) (he : e ∈ xs) : tagsFirst d e := by
      rcases List.mem_append.mp hd with old | last
      · exact prior _ old e (List.mem_cons_of_mem _ he)
      · rw [List.mem_singleton.mp last]
        exact (first e he).2
    obtain ⟨hk,hv⟩ := fit (key,val) List.mem_cons_self
    obtain ⟨idx,payload,tail⟩ := tape
    rw [List.length_cons] at size last total sep ⊢
    obtain ⟨s,read,k,p,ptr,rem,fr⟩ := fetch_eval src size one idx payload lo last hk hv bits
    have same (j : Nat) (hj : j < 13 ∨ 22 < j) : s j = m j :=
      fr j (by omega) (by omega) (by omega) (by omega)
    have fresh := v.stable h (t:=s) (fun j hj _ => same j (by omega))
    have old : Stacked s b W u :=
      ⟨(same _ (by decide)).trans state.key,(same _ (by decide)).trans state.ptr,
       (same _ (by decide)).trans state.len,
       stack_congr state.contents (fun j hj _ => same j (by omega)),state.fit⟩
    let u' := emitStep u (key,val)
    change (xs.foldl emitStep u').output = expected at want
    have pre : u'.output <+: expected := want ▸ emit_prefix u' xs
    have small := done.bounds.1
    obtain ⟨z,l,time,run,out,stack,keep⟩ := handle_eval v fresh old pre
      ((same _ (by decide)).trans zero) ((same _ (by decide)).trans one) k p
      ((same _ (by decide)).trans base) next hi far (by omega) hk
      (Nat.le_trans (Kron.width_of_pow hv) (by omega)) bits
    have frame : Preserved work b N m z :=
      fun j hj away nw => (keep j (by omega) away nw).trans (same j (by omega))
    have eq (j : Nat) (hj : j < 13 ∨ 26 < j) (low : j ≤ 33) :=
      frame j hj (.inl (by omega)) (v.low low)
    have zero' := (eq 2 (by decide) (by decide)).trans zero
    have tape' : Tape z (a+2) xs := by
      apply tape_congr tail
      intro j hj top
      obtain ⟨away,nw⟩ := sep j (by omega) (by omega)
      exact frame j (by omega) away nw
    obtain ⟨t,d,cost,ev,ans,save⟩ := ih out stack done' (fun e he => (first e he).1) tags rest want
      zero' ((eq 3 (by decide) (by decide)).trans one) ((eq 33 (by decide) (by decide)).trans base)
      ((keep 20 (by decide) (.inl (by omega)) (v.low (by decide))).trans ptr)
      ((keep 22 (by decide) (.inl (by omega)) (v.low (by decide))).trans rem)
      tape' (by omega) (last.down (by omega)) (fun j hj top => sep j (by omega) (by omega))
      (by rw [List.length_append,List.length_singleton]; omega)
      (fun e he => fit _ (List.mem_cons_of_mem _ he))
    refine ⟨_,_,?_,.again reg (by omega) (read.seq run)
      (reg.down (by decide)) (Int.le_of_eq zero') ev,ans,frame.trans save⟩
    simp only [emitStep,List.length_append,Nat.add_mul] at cost
    omega

end MSSC.RAM.Flow.OrderK
