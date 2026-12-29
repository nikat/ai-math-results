import HeapBounds.UniqueEdges
import HeapBounds.ReduceDerive

/-! The repeated high operation has a constant increment after its
first occurrence. Shorter words are looked up at the same source. -/
namespace HeapBounds.Truncation.Concrete.Count.Unique
open TermCheck.Payload TermCheck.PrefixData Boundary Execute Reduce
set_option maxRecDepth 120000
set_option maxHeartbeats 12000000
set_option Elab.async false

def bits (e : Demand) := e.word.map letter
def keep (e : Demand) := (cut (bits e)).isNone
def rows := distinct.filter keep

def lookup (t : List Demand) (i : Source) (w : Routing.Word) :=
  t.find? fun e => decide (e.source = i) && bits e == w

def step (t : List Demand) (e : Demand) : Bool :=
  match cut (bits e) with
  | none => true
  | some (a,b) =>
    match lookup t e.source (a ++ true::b), lookup t e.source (a ++ true::true::b) with
    | some x, some y => aligned x.expected y.expected e.expected
    | _, _ => false

theorem find_ok {t : List Demand} {i : Source} {w : Routing.Word} {e : Demand}
    (h : lookup t i w = some e) : e ∈ t ∧ e.source = i ∧ bits e = w := by
  unfold lookup at h
  have q := List.find?_some h
  obtain ⟨hi,hw⟩ := Bool.and_eq_true _ _ |>.mp q
  exact ⟨List.mem_of_find?_eq_some h,of_decide_eq_true hi,eq_of_beq hw⟩

theorem links {t : List Demand} {e : Demand} {a b : Routing.Word}
    (h : step t e = true) (c : cut (bits e) = some (a,b)) :
    ∃ x ∈ t, ∃ y ∈ t, x.source = e.source ∧ y.source = e.source ∧
      bits x = a ++ true::b ∧ bits y = a ++ true::true::b ∧
      aligned x.expected y.expected e.expected = true := by
  simp only [step,c] at h
  cases hx : lookup t e.source (a ++ true::b) with
  | none => rw [hx] at h; contradiction
  | some x =>
    cases hy : lookup t e.source (a ++ true::true::b) with
    | none => rw [hx,hy] at h; contradiction
    | some y =>
      rw [hx,hy] at h
      obtain ⟨mx,sx,wx⟩ := find_ok hx
      obtain ⟨my,sy,wy⟩ := find_ok hy
      exact ⟨x,mx,y,my,sx,sy,wx,wy,h⟩

theorem word_of_bits (e : Demand) : Concrete.letters (bits e) = e.word := by
  unfold bits Concrete.letters
  rw [List.map_map]
  have h : (fun x => if x = true then Guard.Letter.H else Guard.Letter.L) ∘ letter = id := by
    funext x
    cases x <;> rfl
  rw [h,List.map_id]

noncomputable section

theorem to_price {e : Demand} (h : test e = true) :
    plainCost (inputs e.source) (Concrete.letters (bits e)) = e.expected.real := by
  rw [word_of_bits]
  exact match_value (entry _ _) _ h

theorem propagate {t : List Demand} (steps : t.all (step t) = true)
    (small : (t.filter keep).all test = true) : t.all test = true := by
  apply List.all_eq_true.mpr
  suffices ∀ n : ℕ, ∀ e ∈ t, (bits e).length = n → test e = true from
    fun e he => this _ e he rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro e he hn
    cases hc : cut (bits e) with
    | none => exact List.all_eq_true.mp small e (List.mem_filter.mpr ⟨he,by simp [keep,hc]⟩)
    | some z =>
      obtain ⟨a,b⟩ := z
      have hw := recover_cut hc
      obtain ⟨x,mx,y,my,sx,sy,wx,wy,h⟩ := links (List.all_eq_true.mp steps e he) hc
      have ex := to_price (ih _ (by
        simp only [wx,← hn,hw,List.length_append,List.length_cons]
        omega) x mx rfl)
      have ey := to_price (ih _ (by
        simp only [wy,← hn,hw,List.length_append,List.length_cons]
        omega) y my rfl)
      rw [sx,wx] at ex
      rw [sy,wy] at ey
      apply agree_of_price (entry e.source e.word) _ (of_decide_eq_true h).2.2.1
      change plainCost (inputs e.source) e.word = _
      rw [← word_of_bits e,hw,Reduce.triple,ex,ey,aligned_price h]
end

theorem sizes : all.length = 582 ∧ distinct.length = 178 ∧ rows.length = 97 := by
  decide +kernel

theorem checked_links : distinct.all (step distinct) = true := by decide +kernel

theorem enough (h : rows.all test = true) : mergesCheck = true ∧ visitsCheck = true :=
  two.mp (propagate checked_links h)

end HeapBounds.Truncation.Concrete.Count.Unique

#print axioms HeapBounds.Truncation.Concrete.Count.Unique.enough
