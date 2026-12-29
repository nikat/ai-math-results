import HeapBounds.EarlyProgram

/-!
# Transfer the early comparison to a selected set of ambient labels

The cut may be adaptive. We only use separation at the observed cut
and equality of the projected local order family, up to a relabelling.
Other groups are permitted arbitrary internal comparison histories.
-/
namespace HeapBounds.EarlyProgram
open HeapBounds.Shuffle HeapBounds.Shuffle.Early Finset
open scoped Classical
noncomputable section

theorem pool_left_mean {s : Side} {m n : ℕ} {A B : Finset Word}
    (a : Family s true m A) (b : Family s false n B) (hb : B.Nonempty) (f : Word → ℝ) :
    (∑ w ∈ pool A B, f (left s w)) / (pool A B).card =
    (∑ w ∈ A, f w) / A.card := by
  let c : ℝ := (B.card : ℝ) * (m+n).choose m
  have cp : 0 < c := mul_pos (by exact_mod_cast card_pos.mpr hb)
    (by exact_mod_cast Nat.choose_pos (Nat.le_add_right m n))
  have eq (u : Word) (hu : u ∈ A) :
      (∑ v ∈ B, ∑ w ∈ weaves u v, f (left s w)) = f u * c := by
    have each (v : Word) (hv : v ∈ B) :
        (∑ w ∈ weaves u v, f (left s w)) = ((m+n).choose m : ℝ) * f u := by
      rw [← (a u hu).2,← (b v hv).2,← card_weaves (a u hu).1 (b v hv).1,
        ← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun w hw =>
        congrArg f ((mem_weaves (a u hu).1 (b v hv).1 w).mp hw).1
    rw [sum_congr rfl each,sum_const,nsmul_eq_mul]
    unfold c
    ring
  rw [sum_pool a b,sum_congr rfl eq,← sum_mul,card_pool a b,Nat.cast_mul,Nat.cast_mul,mul_assoc]
  exact mul_div_mul_right _ _ cp.ne'

/-- No condition is imposed on how the label embedding was selected. -/
structure Site (m : ℕ) (p : Prog) (h : List Obs) (n : ℕ) (q : Prog) (r : List Obs) where
  rename : ℕ ↪ ℕ
  side : Side
  seen : Seen n q r
  sep : Internal side r
  support : (fibre n q r).image (left side) = (fibre m p h).image (List.map rename)

namespace Site
variable {m n : ℕ} {p q : Prog} {h r : List Obs} (U : Site m p h n q r)

def selected (w : Word) := (left U.side w).map (Function.invFun U.rename)

theorem cancel (E : ℕ ↪ ℕ) (w : Word) :
    (w.map E).map (Function.invFun E) = w := by
  simp [Function.leftInverse_invFun E.injective |>.comp_eq_id]

theorem project_mean (f : Word → ℝ) :
    (∑ σ ∈ paths n q r, f (U.selected (word σ))) / (paths n q r).card =
    (∑ τ ∈ paths m p h, f (word τ)) / (paths m p h).card := by
  rw [conditional_word_average n q r (fun w => f (U.selected w)),conditional_word_average,
    U.seen.factor U.sep]
  have hb : ((fibre n q r).image (right U.side)).Nonempty := U.seen.nonempty.image _
  unfold selected
  rw [pool_left_mean (U.seen.left_family U.side) (U.seen.right_family U.side) hb
    (fun w => f (w.map (Function.invFun U.rename))),U.support]
  have inj := List.map_injective_iff.mpr U.rename.injective
  rw [card_image_of_injective _ inj,sum_image inj.injOn]
  simp only [cancel]

theorem mapped {σ : Ranks n} (hs : σ ∈ paths n q r) :
    ∃ τ ∈ paths m p h, (word τ).map U.rename = left U.side (word σ) := by
  have mem : left U.side (word σ) ∈ (fibre m p h).image (List.map U.rename) := by
    rw [← U.support]
    exact mem_image_of_mem _ (mem_image_of_mem _ hs)
  obtain ⟨w,hw,e⟩ := mem_image.mp mem
  obtain ⟨τ,ht,rfl⟩ := mem_image.mp hw
  exact ⟨τ,ht,e⟩

theorem idx_map (E : ℕ ↪ ℕ) (i : ℕ) (w : Word) :
    (w.map E).idxOf (E i) = w.idxOf i := by
  induction w with
  | nil => simp
  | cons j w ih =>
    by_cases e : j = i
    · subst j; simp
    · simp [e,ih]

theorem transfer {σ : Ranks n} {τ : Ranks m}
    (e : (word τ).map U.rename = left U.side (word σ))
    (a : Prog) (safe : a.Uses (value τ) (List.range m)) :
    (a.relabel U.rename).run (value σ) = (a.run (value τ)).relabel U.rename ∧
    (a.relabel U.rename).cost (value σ) = a.cost (value τ) ∧
    (a.relabel U.rename).Uses (value σ) (List.range n) := by
  have keys (i : ℕ) (hi : i ∈ List.range m) :
      U.rename i ∈ List.range n ∧ U.side (U.rename i) = true := by
    have a : U.rename i ∈ left U.side (word σ) := by
      rw [← e]
      exact List.mem_map_of_mem ((word_perm τ).mem_iff.mpr hi)
    obtain ⟨u,v⟩ := List.mem_filter.mp a
    exact ⟨(word_perm σ).mem_iff.mp u,v⟩
  apply Prog.relabel_path _ safe (fun i hi => (keys i hi).1)
  intro i hi j hj
  have a' := keys i hi
  have b' := keys j hj
  change value τ j ≥ value τ i ↔ value σ (U.rename j) ≥ value σ (U.rename i)
  rw [← word_order τ (List.mem_range.mp hj) (List.mem_range.mp hi),
    ← word_order σ (List.mem_range.mp b'.1) (List.mem_range.mp a'.1),
    ← position_filter b'.2 a'.2]
  unfold left at e
  rw [← e,idx_map,idx_map]

/-- The expected comparison count is unchanged by placing an adaptive
local program in the ambient state at this cut. -/
theorem cost_transfer (a : Prog)
    (safe : ∀ τ ∈ paths m p h, a.Uses (value τ) (List.range m)) :
    (∑ σ ∈ paths n q r, ((a.relabel U.rename).cost (value σ) : ℝ)) /
      (paths n q r).card =
    (∑ τ ∈ paths m p h, (a.cost (value τ) : ℝ)) / (paths m p h).card := by
  let f : Word → ℝ := fun w =>
    (a.cost (value (Function.invFun (@word m) w)) : ℝ)
  have ev (τ : Ranks m) : f (word τ) = a.cost (value τ) := by
    unfold f
    rw [Function.leftInverse_invFun (word_injective m) τ]
  have avg := U.project_mean f
  simp only [ev] at avg
  rw [← avg]
  congr 1
  apply sum_congr rfl
  intro σ hs
  obtain ⟨τ,ht,e⟩ := U.mapped hs
  rw [(U.transfer e a (safe τ ht)).2.1,selected,← e,cancel,ev]

end Site

variable {n : ℕ} {p q : Prog} {h r : List Obs} (D : Frame p h) (G : Groups D) (k : Next)
    (U : Site 31 p h n q r)

/-- For each ambient assignment the substitution preserves the complete
output, including the result of any attached local continuation. -/
theorem ambient_output
    (safe : ∀ τ ∈ paths 31 p h, (baseline D G k).Uses (value τ) (List.range 31))
    {σ : Ranks n} (hs : σ ∈ paths n q r) :
    ((baseline D G k).relabel U.rename).run (value σ) =
      ((modified D G k).relabel U.rename).run (value σ) ∧
    ((modified D G k).relabel U.rename).Uses (value σ) (List.range n) := by
  obtain ⟨τ,ht,e⟩ := U.mapped hs
  have c := pointwise D G k ht
  have l := U.transfer e _ (safe τ ht)
  have m := U.transfer e _ (c.uses.mp (safe τ ht))
  exact ⟨by rw [l.1,m.1,c.output],m.2.2⟩

/-- Exact saving on the rank space of the enclosing program. No
independence of the selected set from previous comparisons is assumed. -/
theorem ambient_gain
    (safe : ∀ τ ∈ paths 31 p h, (baseline D G k).Uses (value τ) (List.range 31)) :
    (∑ σ ∈ paths n q r,
      ((((baseline D G k).relabel U.rename).cost (value σ) : ℝ) -
        ((modified D G k).relabel U.rename).cost (value σ))) /
          (paths n q r).card = 1/58 := by
  have m : ∀ τ ∈ paths 31 p h, (modified D G k).Uses (value τ) (List.range 31) :=
    fun τ ht => (pointwise D G k ht).uses.mp (safe τ ht)
  rw [sum_sub_distrib,sub_div,U.cost_transfer _ safe,U.cost_transfer _ m,
    ← sub_div,← sum_sub_distrib]
  exact program_gain D G k

namespace Site
variable {m n : ℕ} {p q : Prog} {h r : List Obs}

def renameTest (E : ℕ ↪ ℕ) (a : Obs) : Obs := ⟨E a.left,E a.right,a.answer⟩

theorem renamed (E : ℕ ↪ ℕ) (w : Word) :
    Compatible (w.map E) (h.map (renameTest E)) ↔ Compatible w h := by
  have eq (a : Obs) : Accepts (w.map E) (renameTest E a) ↔ Accepts w a := by
    simp only [Accepts,renameTest,idx_map]
  simp only [Compatible,List.forall_mem_map,eq]

theorem project_support (seen : Seen n q r) {s : Side} (sep : Internal s r) (w : Word) :
    w ∈ (fibre n q r).image (left s) ↔
      w.Perm (left s (List.range n)) ∧ Compatible w (withinSide s r) := by
  constructor
  · intro hw
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    obtain ⟨perm,tests⟩ := (seen.mem_fibre u).mp hu
    exact ⟨perm.filter s,((restrict_compatible sep u).mp tests).1⟩
  · rintro ⟨perm,tests⟩
    obtain ⟨v,hv⟩ := seen.nonempty
    obtain ⟨pv,cv⟩ := (seen.mem_fibre v).mp hv
    have a : Shuffle.Pure s true w :=
      fun i hi => (List.mem_filter.mp (perm.mem_iff.mp hi)).2
    have b : Shuffle.Pure s false (right s v) :=
      (seen.right_family s _ (mem_image_of_mem _ hv)).1
    have leftEq : left s (w ++ right s v) = w := by
      have f : (right s v).filter s = [] :=
        List.filter_eq_nil_iff.mpr fun i hi => by simp [b i hi]
      simp [left,List.filter_eq_self.mpr a,f]
    have rightEq : right s (w ++ right s v) = right s v := by
      have f : w.filter (opposite s) = [] :=
        List.filter_eq_nil_iff.mpr fun i hi => by simp [opposite,a i hi]
      have g : (right s v).filter (opposite s) = right s v :=
        List.filter_eq_self.mpr fun i hi => by simp [opposite,b i hi]
      change (w ++ right s v).filter (opposite s) = _
      rw [List.filter_append,f,g,List.nil_append]
    refine mem_image.mpr ⟨w ++ right s v,(seen.mem_fibre _).mpr ⟨?_,?_⟩,leftEq⟩
    · exact (perm.append (pv.filter (fun i => !s i))).trans (List.filter_append_perm _ _)
    · rw [restrict_compatible sep,leftEq,rightEq]
      exact ⟨tests,((restrict_compatible sep v).mp cv).2⟩

theorem cancel_permuted {E : ℕ ↪ ℕ} {w u : Word} (lp : w.Perm (u.map E)) :
    (w.map (Function.invFun E)).map E = w := by
  rw [List.map_map]
  apply (List.map_congr_left (g := id) ?_).trans (List.map_id _)
  intro i hi
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp (lp.mem_iff.mp hi)
  exact congrArg E (Function.leftInverse_invFun E.injective j)

/-- A checkable constructor using only the observed labels and comparisons.
The required identity of the local order support follows from those checks. -/
def ofPrefix (E : ℕ ↪ ℕ) (s : Side) (localSeen : Seen m p h) (seen : Seen n q r)
    (sep : Internal s r) (labels : (left s (List.range n)).Perm ((List.range m).map E))
    (tests : withinSide s r = h.map (renameTest E)) : Site m p h n q r where
  rename := E
  side := s
  seen := seen
  sep := sep
  support := by
    ext w
    rw [project_support seen sep,tests,mem_image]
    constructor
    · rintro ⟨pw,cw⟩
      have lp := pw.trans labels
      have cancelW := cancel_permuted lp
      refine ⟨_,(localSeen.mem_fibre _).mpr ⟨?_,?_⟩,cancelW⟩
      · have t := lp.map (Function.invFun E)
        rw [cancel] at t
        exact t
      · rw [← renamed E,cancelW]
        exact cw
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨perm,tests'⟩ := (localSeen.mem_fibre _).mp hz
      exact ⟨(perm.map E).trans labels.symm,(renamed E z).mpr tests'⟩

end Site

namespace Site
variable {m n : ℕ} {q : Prog} {h r : List Obs}

/-- Replay a list of local questions without needing the original
ambient control state. Only its reachable answer prefix will be used. -/
def script : List Obs → Prog
  | [] => .pure .nil
  | a :: l => .cmp a.left a.right (script l) (script l)

theorem script_ok (τ : Ranks m) (bounds : ∀ a ∈ h, a.left < m ∧ a.right < m)
    (ok : Compatible (word τ) h) : trace (script h) (value τ) = h := by
  induction h with
  | nil => rfl
  | cons a l ih =>
    have ha := bounds a List.mem_cons_self
    have ans := ok a List.mem_cons_self
    simp only [Accepts,word_order τ ha.1 ha.2] at ans
    have eq : test (value τ) a.left a.right = a := by
      unfold test
      rw [← ans]
    have rest := ih (fun i hi => bounds i (List.mem_cons_of_mem _ hi))
      (fun i hi => ok i (List.mem_cons_of_mem _ hi))
    simp only [script,trace,eq,ite_self,rest]

/-- A separated part of a reachable transcript is itself reachable
on the compressed rank space. This supplies the local Seen field
without assuming a second experiment. -/
theorem local_seen (E : ℕ ↪ ℕ) (s : Side) (seen : Seen n q r)
    (sep : Internal s r) (labels : (left s (List.range n)).Perm ((List.range m).map E))
    (tests : withinSide s r = h.map (renameTest E))
    (bounds : ∀ a ∈ h, a.left < m ∧ a.right < m) : Seen m (script h) h := by
  obtain ⟨w,hw⟩ := seen.nonempty
  have proj := (project_support seen sep (left s w)).mp (mem_image_of_mem _ hw)
  have lp := proj.1.trans labels
  have perm := lp.map (Function.invFun E)
  rw [cancel] at perm
  obtain ⟨τ,ht⟩ := word_surjective perm
  have eq : (word τ).map E = left s w := by
    rw [ht]
    exact cancel_permuted lp
  have localOk : Compatible (word τ) h := by
    rw [← renamed E,eq,← tests]
    exact proj.2
  refine ⟨τ,?_,bounds⟩
  rw [script_ok τ bounds localOk]

theorem bounds_of_prefix (E : ℕ ↪ ℕ) (s : Side) (seen : Seen n q r)
    (sep : Internal s r) (labels : (left s (List.range n)).Perm ((List.range m).map E))
    (tests : withinSide s r = h.map (renameTest E)) :
    ∀ a ∈ h, a.left < m ∧ a.right < m := by
  obtain ⟨_,_,bounds⟩ := seen
  have small (i : ℕ) (hi : E i < n) (si : s (E i) = true) : i < m := by
    have mem : E i ∈ left s (List.range n) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hi,si⟩
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp (labels.mem_iff.mp mem)
    exact E.injective eq ▸ List.mem_range.mp hj
  intro a ha
  have mem : renameTest E a ∈ withinSide s r := by
    rw [tests]
    exact List.mem_map_of_mem ha
  obtain ⟨hr,sl⟩ := List.mem_filter.mp mem
  have b := bounds _ hr
  exact ⟨small _ b.1 sl,small _ b.2 ((sep _ hr).symm.trans sl)⟩

def fromAmbient (E : ℕ ↪ ℕ) (s : Side) (seen : Seen n q r)
    (sep : Internal s r) (labels : (left s (List.range n)).Perm ((List.range m).map E))
    (tests : withinSide s r = h.map (renameTest E)) : Site m (script h) h n q r :=
  ofPrefix E s (local_seen E s seen sep labels tests
    (bounds_of_prefix E s seen sep labels tests)) seen sep labels tests

end Site

end
end HeapBounds.EarlyProgram

#print axioms HeapBounds.EarlyProgram.Site.cost_transfer
#print axioms HeapBounds.EarlyProgram.ambient_output
#print axioms HeapBounds.EarlyProgram.ambient_gain
#print axioms HeapBounds.EarlyProgram.Site.fromAmbient
