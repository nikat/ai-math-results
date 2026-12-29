import HeapBounds.HeldVisit

/-!
# The saving in the actual program, including its construction prefix

The decision to use a held pair may be any function of the staged
state. On the other paths the two procedures use the same fallback.
We partition by the exact transcript of the build. This avoids any
independence assumption on observations used to make the choice.
-/
namespace HeapBounds.HeldVisit
open HeapBounds.Shuffle HeapBounds.Shuffle.Early HeapBounds.Seven
open HeapBounds.EarlyProgram HeapBounds.MarkedBuild Finset
open scoped Classical
noncomputable section

def stop {A : Type} (_ : A) := Prog.pure Tree.nil

def history (i : Inventory31) (σ : Ranks 31) := trace (i.make stop) (value σ)

theorem trace_stop {A : Type} {q : Cmd A} {a : A} {h : Log} {v : Val}
    (e : Executes q v h a) (f : A → Tree) :
    trace (q (fun x => .pure (f x))) v = h := by
  rw [e.log,trace,List.append_nil]

/-- A command which admits these continuation specifications cannot
return two different labels on the same observed transcript. -/
theorem unique_return {A : Type} {q : Cmd A} {a b : A} {h g : Log} {v w : Val}
    (e : Executes q v h a) (f : Executes q w g b) (pre : h <+: g) : h = g ∧ a = b := by
  let mark : A → Tree := fun i => if i = a then .nil else leaf 0
  have s := trace_stop e mark
  have t := trace_stop f mark
  have ok := full_trace (s.symm ▸ (show h <+: trace (q (fun x => .pure (mark x))) w by
    rw [t]; exact pre) :
      trace (q (fun x => .pure (mark x))) v <+: trace (q (fun x => .pure (mark x))) w)
  refine ⟨s.symm.trans (ok.1.trans t),?_⟩
  have eq := ok.2.1
  rw [e.out,f.out,Prog.run,Prog.run] at eq
  by_contra ne
  simp [mark,Ne.symm ne,leaf] at eq

variable {i : Inventory31} (lab : i.labels.Perm (List.range 31))

include lab in
theorem replay_build {σ τ : Ranks 31} {h : Log} {z : Staged}
    (e : Executes i.make (value σ) h z) (ht : τ ∈ paths 31 (i.make stop) h) :
    Executes i.make (value τ) h z := by
  obtain ⟨b,g,f,_⟩ := staged_build i (value τ) lab
  have p := (mem_paths τ).mp ht
  rw [f.log,stop,trace,List.append_nil] at p
  obtain ⟨rfl,rfl⟩ := unique_return e f p
  exact f

theorem histories {σ : Ranks 31} {h : Log} {z : Staged}
    (e : Executes i.make (value σ) h z) :
    (univ.filter fun τ => history i τ = history i σ) = paths 31 (i.make stop) h := by
  have eh : history i σ = h := trace_stop e (fun _ => .nil)
  ext τ
  rw [mem_filter,mem_paths,eh,and_iff_right (mem_univ _)]
  exact ⟨fun eq => by rw [← eq]; exact List.prefix_refl _,fun pf =>
    (full_trace (p := i.make stop) (u := value σ) (v := value τ)
      (show history i σ <+: history i τ by rw [eh]; exact pf)).1.symm.trans eh⟩

/-- Both trees use the same selected sites and the same fallback. -/
structure Policy where
  pick : Staged → Bool
  skip : Staged → Prog
  insert : Staged → Next

namespace Policy

variable (P : Policy)

def reference (i : Inventory31) :=
  i.make fun z => if P.pick z then z.ordinary (P.insert z) else P.skip z

def result (i : Inventory31) :=
  i.make fun z => if P.pick z then z.changed (P.insert z) else P.skip z

def chosen (i : Inventory31) (σ : Ranks 31) : Prop :=
  (i.make (fun z => .pure (if P.pick z then leaf 0 else .nil))).run (value σ) = leaf 0

theorem chosen_iff {σ : Ranks 31} {h : Log} {z : Staged}
    (e : Executes i.make (value σ) h z) : P.chosen i σ ↔ P.pick z = true := by
  unfold chosen
  rw [e.out,Prog.run]
  cases hp : P.pick z <;> simp [leaf]

include lab in
theorem output (σ : Ranks 31) :
    (P.reference i).run (value σ) = (P.result i).run (value σ) := by
  obtain ⟨z,h,e,u,_⟩ := staged_build i (value σ) lab
  have s := reach e u stop
  have mem : σ ∈ paths 31 (i.make stop) h := by
    rw [← histories e]
    simp
  rw [reference,result,e.out,e.out]
  split
  · exact u.output s _ mem
  · rfl

def diff (i : Inventory31) (σ : Ranks 31) : ℝ :=
  ((P.reference i).cost (value σ) : ℝ) - (P.result i).cost (value σ)

include lab in
theorem cut_sum (σ : Ranks 31) :
    (∑ τ with history i τ = history i σ, P.diff i τ) =
      ∑ τ with history i τ = history i σ, if P.chosen i τ then (1/58 : ℝ) else 0 := by
  obtain ⟨z,h,e,u,_⟩ := staged_build i (value σ) lab
  rw [histories e]
  let S := paths 31 (i.make stop) h
  have eq (τ : Ranks 31) (ht : τ ∈ S) :
      P.diff i τ = if P.pick z then
        (((z.ordinary (P.insert z)).cost (value τ) : ℝ) - (z.changed (P.insert z)).cost (value τ))
        else 0 := by
    have f := replay_build lab e ht
    rw [diff,reference,result,f.cost,f.cost,Nat.cast_add,Nat.cast_add,add_sub_add_left_eq_sub]
    split <;> simp
  have ev (τ : Ranks 31) (ht : τ ∈ S) :
      (if P.chosen i τ then (1/58 : ℝ) else 0) =
        if P.pick z then (1/58 : ℝ) else 0 := by
    simp only [P.chosen_iff (replay_build lab e ht)]
  rw [sum_congr rfl eq,sum_congr rfl ev]
  by_cases yes : P.pick z
  · simp only [yes,ite_true,sum_const,nsmul_eq_mul]
    have pos : 0 < S.card := card_pos.mpr ⟨σ,by unfold S; rw [← histories e]; simp⟩
    have r := u.saved (reach e u stop) (P.insert z)
    rw [mul_comm]
    exact (div_eq_iff (by exact_mod_cast pos.ne' : (S.card : ℝ) ≠ 0)).mp r
  · simp [yes]

include lab in
/-- On the full unconditioned sample, the mean saving is exactly
the selection probability divided by 58. -/
theorem gain :
    mean 31 (P.reference i) - mean 31 (P.result i) =
      ((((univ.filter (P.chosen i)).card : ℝ) / 58) /
       (Fintype.card (Ranks 31) : ℝ)) := by
  have split (f : Ranks 31 → ℝ) :
      (∑ h ∈ univ.image (history i), ∑ σ with history i σ = h, f σ) = ∑ σ, f σ :=
    sum_fiberwise_of_maps_to (fun _ => mem_image_of_mem (history i)) _
  have eq : (∑ σ, P.diff i σ) = ∑ σ, if P.chosen i σ then (1/58 : ℝ) else 0 := by
    rw [← split,← split (fun σ => if P.chosen i σ then (1/58 : ℝ) else 0)]
    apply sum_congr rfl
    intro h hh
    obtain ⟨σ,_,rfl⟩ := mem_image.mp hh
    exact P.cut_sum lab σ
  rw [mean,mean,← sub_div,← sum_sub_distrib]
  unfold diff at eq
  rw [eq,← sum_filter,sum_const,nsmul_eq_mul]
  ring

end Policy

/-- A concrete test on the two retained seven-key types.
The fallback is supplied by the allocation pass. -/
def typePair (fallback : Staged → Prog) (k : Heap → Prog) : Policy where
  pick := fun z => (kind z.held.win == 2 && kind z.held.alt == 2)
  skip := fallback
  insert := fun z => attach z k

theorem chosen_pair (i : Inventory31) (fallback : Staged → Prog) (k : Heap → Prog)
    (σ : Ranks 31) :
    (typePair fallback k).chosen i σ ↔ i.picked (value σ) := by
  obtain ⟨d,l,f,_,_,p⟩ := orientTwo_build i.a i.b (value σ)
  obtain ⟨u,r,g,_⟩ := i.partner.build (value σ)
  let cont := fun (m : Duo) (t : Staged → Prog) =>
    i.partner.make (fun y => t ⟨i.x,i.y,m,y⟩)
  have e : Executes (cont d) (value σ) r ⟨i.x,i.y,d,u⟩ :=
    ⟨fun j => g.out (fun y => j ⟨i.x,i.y,d,y⟩),fun j => g.log (fun y => j ⟨i.x,i.y,d,y⟩)⟩
  have st : Executes i.make (value σ) (l++r) ⟨i.x,i.y,d,u⟩ := by
    change Executes (fun t => orientTwo i.a i.b (fun m => cont m t)) _ _ _
    exact f.seq (f := cont) e
  rw [Policy.chosen_iff _ st]
  simp only [typePair,Bool.and_eq_true,beq_iff_eq,Inventory31.picked]
  have iff_types {a b c d : ℕ} (q : [a,b].Perm [c,d]) (cc : c = 2 ∧ d = 2) :
      a = 2 ∧ b = 2 := by
    have f (j : ℕ) (h : j ∈ [a,b]) : j = 2 := by simpa [cc.1,cc.2] using q.mem_iff.mp h
    exact ⟨f _ List.mem_cons_self,f _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  exact ⟨iff_types p.symm,iff_types p⟩

include lab in
theorem pair_gain (fallback : Staged → Prog) (k : Heap → Prog) :
    mean 31 ((typePair fallback k).reference i) - mean 31 ((typePair fallback k).result i) =
      (((univ.filter (fun σ : Ranks 31 => i.picked (value σ))).card : ℝ) / 58) /
        (Fintype.card (Ranks 31) : ℝ) := by
  rw [Policy.gain lab]
  have eq : univ.filter ((typePair fallback k).chosen i) =
      univ.filter (fun σ : Ranks 31 => i.picked (value σ)) :=
    filter_congr fun σ _ => chosen_pair i fallback k σ
  rw [eq]

end
end HeapBounds.HeldVisit
#print axioms HeapBounds.HeldVisit.Policy.gain
#print axioms HeapBounds.HeldVisit.Policy.output
#print axioms HeapBounds.HeldVisit.pair_gain
