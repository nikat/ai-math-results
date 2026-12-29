import ClockSpectra.Pump
import ClockSpectra.FiniteAction

/-! Finite certificates for a lower mask and forbidden token masks, with
no restriction on the third rule. -/
namespace ClockSpectra.Pump
open Profile Window
abbrev Graph := List (W × Code)
def down (v : Code) : Code := (v.2.b,next v.2)

theorem down_spec (v : Code) : shift (read v) = read (down v) :=
  (read_sample (stable_shift (stable_read v))).symm

def closed (P : Rules) (S : Graph) := S.all fun q =>
  decide (parity q.1 = q.2.1 ∧ (sweep P false q.1,down q.2) ∈ S ∧
    (sweep P true q.1,down q.2) ∈ S)

theorem witness {P : Rules} {S : Graph} (h : closed P S = true)
    {w : W} {v : Code} (hw : (w,v) ∈ S) : Realizes P w (read v) := by
  simp only [closed,List.all_eq_true,decide_eq_true_eq] at h
  let N := (S.map (fun e => e.1.length)).sum
  have both (xs) : (run P w xs).length ≤ N ∧ parity (run P w xs) = read v xs.length := by
    induction xs generalizing w v with
    | nil =>
      refine ⟨?_,(h _ hw).1⟩
      have bound {u : Nat} {l : List Nat} (hu : u ∈ l) : u ≤ l.sum := by
        induction l with
        | nil => contradiction
        | cons a l ih =>
          rw [List.sum_cons]
          rcases List.mem_cons.mp hu with rfl|hh
          · omega
          · have := ih hh; omega
      exact bound (List.mem_map.mpr ⟨(w,v),hw,rfl⟩)
    | cons x xs ih =>
      have he : (sweep P x w,down v) ∈ S := by
        cases x
        · exact (h _ hw).2.1
        · exact (h _ hw).2.2
      have e := ih he
      rw [← down_spec] at e
      exact e
  exact ⟨⟨N,fun xs => (both xs).1⟩,fun xs => (both xs).2⟩

def closedGroup (P : Rules) (G : Orbit) : Bool :=
  let M := bitmap G.nodes
  M.testBit 0 && (Prune.letters 3).all fun i =>
    let a := act P G.depth (P i)
    G.nodes.all fun x => M.testBit (compose G.depth a x)

theorem group_sound {P : Rules} {G : Orbit} (h : closedGroup P G = true)
    {t : Tail} (ht : translation G.depth t ∉ G.nodes) : Missing P t := by
  simp only [closedGroup,Bool.and_eq_true,bitmap_spec,List.all_eq_true] at h
  have gen (w : W) : act P G.depth (w.flatMap P) ∈ G.nodes := by
    induction w with
    | nil => rw [List.flatMap_nil,act_nil]; exact h.1
    | cons i w ih =>
      rw [List.flatMap_cons,act_append]
      exact h.2 i (Prune.mem_letters i) _ ih
  rintro ⟨_,w,_,hw⟩
  exact ht ((act_realized hw G.depth) ▸ gen w)

def probe : Label → Code
  | .II => (true,nul)
  | .III => (false,one)
  | .V => (false,two)
  | .VII => (false,odd)
  | _ => (false,nul)

theorem pin {P : Rules} {c : Label} (hc : c ∈ [Label.II,.III,.V,.VII])
    (lo : spectrum P (read (probe c))) (no : ∀ t ∈ probes c, Missing P t) :
    HasClass P c := by
  obtain ⟨b,hb,_⟩ := classification_three P
  have test := (space_read _ _).mp ((hb _).mp lo)
  have ne : b ≠ .I := by
    intro he
    subst b
    cases c <;> first | contradiction | revert hc test; decide
  have miss : (probes c).all (fun t => decide (t ∉ tails b)) = true := by
    apply List.all_eq_true.mpr
    intro t ht
    apply decide_eq_true
    intro hm
    have hx := (hb _).mpr ((space_read _ _).mpr
      ((mem_codes ..).mp ((codes_iff ne false t).mpr hm)))
    exact no t ht ((suffix_member_iff ..).mp ⟨_,hx,rfl⟩)
  have sep (a d : Label) : a ∈ [Label.II,.III,.V,.VII] →
      fits d (probe a) = true →
      (probes a).all (fun t => decide (t ∉ tails d)) = true → a = d := by
    cases a <;> cases d <;> decide
  rw [sep _ _ hc test miss]
  exact hb

end ClockSpectra.Pump
