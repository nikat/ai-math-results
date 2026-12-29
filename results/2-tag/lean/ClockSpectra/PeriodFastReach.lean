import ClockSpectra.PeriodMachine

/-!
# Reachability and cached graph elimination

Use the full state enumeration only to prove termination. Reachable
vertices are discovered by following edges from the current list.
-/
namespace ClockSpectra.Linear.Machine
variable {A Q ι : Type} [DecidableEq Q] (M : Machine A Q ι)

def closed (L : List Q) := ∀ q ∈ L, ∀ a, M.next q a ∈ L

def fresh (L : List Q) : Option Q :=
  L.findSome? fun q => (M.letters.all.map (M.next q)).find? fun r => decide (r ∉ L)

theorem fresh_none {L : List Q} (h : M.fresh L = none) : M.closed L := by
  intro q hq a
  have no := List.findSome?_eq_none_iff.mp h q hq
  have ht := List.find?_eq_none.mp no _ (List.mem_map.mpr ⟨a,M.letters.covers a,rfl⟩)
  simpa using ht

theorem fresh_some {L : List Q} {r : Q} (h : M.fresh L = some r) :
    r ∉ L ∧ ∃ q ∈ L, ∃ a, M.next q a = r := by
  obtain ⟨l,q,t,he,hf,_⟩ := List.findSome?_eq_some_iff.mp h
  have hn := List.find?_some hf
  obtain ⟨a,_,ha⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hf)
  exact ⟨of_decide_eq_true hn,q,by rw [he];simp,a,ha⟩

omit [DecidableEq Q] in
theorem run_last (q : Q) (l : List A) (a : A) :
    M.run q (l++[a]) = M.next (M.run q l) a := by
  induction l generalizing q with
  | nil => rfl
  | cons b l ih => exact ih _

def reachable (x : Q) (L : List Q) := ∀ q ∈ L, ∃ w, M.run x w = q

def closeAux (x : Q) (L : List Q) (hL : L.Nodup) (hx : x ∈ L) (hr : M.reachable x L) :
    {S : List Q // x ∈ S ∧ M.closed S ∧ M.reachable x S} :=
  match h : M.fresh L with
  | none => ⟨L,hx,M.fresh_none h,hr⟩
  | some r =>
    have he := M.fresh_some h
    closeAux x (r::L) (List.nodup_cons.mpr ⟨he.1,hL⟩) (List.mem_cons_of_mem _ hx)
      (by
        intro p hp
        rcases List.mem_cons.mp hp with rfl|hp
        · obtain ⟨q,hq,a,ha⟩ := he.2
          obtain ⟨w,hw⟩ := hr q hq
          exact ⟨w++[a],by rw [run_last,hw,ha]⟩
        · exact hr p hp)
termination_by (M.states ()).all.length - L.length
decreasing_by
  have hs : r::L ⊆ (M.states ()).all := fun q _ => (M.states ()).covers q
  have := (List.nodup_cons.mpr ⟨(M.fresh_some h).1,hL⟩).length_le_of_subset hs
  rw [List.length_cons] at this ⊢
  omega

def reach (x : Q) := M.closeAux x [x] (by simp) (by simp)
  (by intro q hq; exact ⟨[],(List.mem_singleton.mp hq).symm⟩)

omit [DecidableEq Q] in
theorem run_closed {L : List Q} (h : M.closed L) {x : Q} (hx : x ∈ L)
    (w : List A) : M.run x w ∈ L := by
  induction w generalizing x with
  | nil => exact hx
  | cons a w ih => exact ih (h x hx a)

theorem mem_reach (x y : Q) : y ∈ (M.reach x).val ↔ ∃ w, M.run x w = y := by
  obtain ⟨hx,hc,hr⟩ := (M.reach x).property
  exact ⟨hr y,by rintro ⟨w,rfl⟩; exact M.run_closed hc hx w⟩

theorem path_run_any {S : List Q} {x y : Q} {v : V ι} (h : Path M.edges S x y v) :
    ∃ w, M.run x w = y ∧ M.total x w = v := by
  induction h with
  | one e =>
    obtain ⟨a,rfl,rfl⟩ := M.hit_edge.mp e
    exact ⟨[a],rfl,plus_zero _⟩
  | step e _ _ ih =>
    obtain ⟨a,rfl,rfl⟩ := M.hit_edge.mp e
    obtain ⟨w,rfl,rfl⟩ := ih
    exact ⟨a::w,rfl,rfl⟩

theorem run_path_closed {S : List Q} {x : Q} (hc : M.closed S) (hx : x ∈ S)
    (w : List A) (hne : w ≠ []) : Path M.edges S x (M.run x w) (M.total x w) := by
  induction w generalizing x with
  | nil => contradiction
  | cons a w ih =>
    have e := (M.hit_edge (x:=x)).mpr ⟨a,rfl,rfl⟩
    cases w with
    | nil => rw [total,total,plus_zero]; exact .one e
    | cons b l => exact .step e (hc x hx a) (ih (hc x hx a) (by simp))

end ClockSpectra.Linear.Machine

