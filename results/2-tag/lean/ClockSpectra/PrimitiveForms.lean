import ClockSpectra.PrimitiveSpectrum
import ClockSpectra.LiveStripe

/-! Equality in the four-label lemma. Name each of the four letters by
    its label. The only remaining data are whether A is marked, which
    stripe then holds B, and the positions of erasing letters. -/
namespace ClockSpectra.ThreeCycle
open Primitive
abbrev Letter := Bool × Bool
abbrev E : Letter := (false,false)
abbrev A : Letter := (false,true)
abbrev B : Letter := (true,true)
abbrev C : Letter := (true,false)

def trim (w : List Letter) := w.filter fun i => i != E

def flip (b : Bool) (i : Letter) := i.1 || (b && i == A)

def row (b z : Bool) (i : Letter) (x : Bool) : List Letter :=
  match i with
  | (false,false) => []
  | (false,true) => if !b || (z ^^ x) then [B] else []
  | (true,true) => [C]
  | (true,false) => if b then [A,A] else [A]

structure Form (P : Table Letter) (b z : Bool) : Prop where
  erase : P E = []
  root : ∀ i, parity (P i) = flip b i
  stripes : ∀ i x, trim (stripe x (P i)) = row b z i x

variable {P : Table Letter} {b z t : Bool}

private theorem expand_trim (he : P E = []) (u : List Letter) :
    (trim u).flatMap P = u.flatMap P := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    by_cases h : i = E <;> simp [trim,h,he] at ih ⊢ <;> exact ih

private def spell (b : Bool) (i : Letter) :=
  if i = E then [] else if b && i == A then [i,i] else [i]

/-- A nontrivial stripe becomes one unmarked letter or two copies of A. -/
private theorem spell_stripe (g : Shape P t) (names : ∀ i, label P i = i)
    (eq : ∀ i, mass (cost P) (P i) = 2 * cost P i) (i : Letter) (x : Bool) :
    trim (stripe x (P i)) =
      spell (shear P (P A)) (Flat.sig P (sweep P x (P i))) := by
  have asA (j) (h : shear P (P j) = true) : j = A := by
    simpa [label,tag,h,A] using (names j).symm
  have trim_eq : trim (stripe x (P i)) = live P (stripe x (P i)) :=
    (live_as_filter (E := E) (fun j => by rw [names]) _).symm
  rw [trim_eq]
  rcases live_stripe g eq i x with ⟨h,hv⟩ | ⟨hn,j,h,hb,hv⟩ | ⟨h,j,k,hj,hk,hv⟩
  · rw [h,hv]; rfl
  · rw [names] at h
    rw [← h] at hn ⊢
    have he : j ≠ E := hn
    have m : (shear P (P A) && j == A) = false := by
      by_cases ha : j = A
      · simp [ha] at hb ⊢; exact hb
      · simp [ha]
    simp [hv,spell,he,m]
  · have ha := asA j hj
    have hc := asA k hk
    rw [ha] at hj
    rw [hv,h,ha,hc,hj]
    rfl

/-- On the four named letters, both ordered stripes are forced after
    eraser deletion. For marked A the first flip is forced by the AA
    product in a stripe of C. -/
theorem forced (names : ∀ i, label P i = i) (g : Shape P t) {w : List Letter}
    (hb : Bounded P w) (hp : 0 < mass (cost P) w) :
    Form P (shear P (P A)) (second P (P A)) := by
  obtain ⟨e,he⟩ := eraser g hb hp
  have erase : P E = [] := by
    have h : e = E := by simpa [he,label,tag,second,shear,sweep,E] using (names e).symm
    rwa [← h]
  have eq (i) : mass (cost P) (P i) = 2 * cost P i := by
    obtain ⟨j,_,hj,h⟩ := saturated_labels g hb hp i
    rw [names] at hj
    exact hj ▸ h
  have atMark (i) (h : shear P (P i) = true) : i = A := by
    simpa [label,tag,h,A] using (names i).symm
  have stripes (i x) : trim (stripe x (P i)) = row (shear P (P A)) (second P (P A)) i x := by
    rw [spell_stripe g names eq,child_sig g]
    have rel (h : shear P (P i) = true) :
        shear P (P A) = true ∧ second P (P i) = second P (P A) ∧ parity (P i) = t :=
      ⟨(atMark i h) ▸ h,congrArg (fun k => second P (P k)) (atMark i h),
       ((balance g i).2 (eq i)).1 h⟩
    have self (h : label P i = A) : shear P (P i) = shear P (P A) :=
      congrArg (fun k => shear P (P k)) ((names i).symm.trans h)
    conv => rhs; rw [← names i]
    exact (by decide : ∀ a b c t x m z : Bool,
      (b = true → m = true ∧ c = z ∧ a = t) →
      (tag a b c = A → b = m) → spell m (target true a b c t x) = row m z (tag a b c) x)
      _ _ _ _ _ _ _ rel self
  refine ⟨erase,?_,stripes⟩
  have rootA (ha : shear P (P A) = true) : parity (P A) = true := by
    have hc : Flat.sig P (sweep P false (P C)) = A := by
      rw [child_sig g]
      exact (by decide : ∀ a b c s : Bool, tag a b c = C → target true a b c s false = A)
        _ _ _ _ (names C)
    have pair : sweep P false (P C) = P A ++ P A := by
      rw [sweep_stripe,← expand_trim erase,stripes]
      simp [row,ha]
    have h := congrArg Prod.snd hc
    simpa [pair,Flat.sig,second_mul,ha,A] using h
  intro i
  cases hs : shear P (P i)
  · have h : (parity (P i),second P (P i)) = i := by simpa [label,tag,hs] using names i
    by_cases hi : i = A
    · subst i; simpa [flip,hs] using congrArg Prod.fst h
    · have e : (i == A) = false := by simpa using hi
      simpa [flip,e] using congrArg Prod.fst h
  · have hi := atMark i hs
    subst i
    simp [flip,hs,rootA hs]

private def out (b : Bool) : List Letter → Bool
  | [] => false
  | i :: u => flip b i ^^ out b u

private def next (b z : Bool) (x : Bool) : List Letter → List Letter
  | [] => []
  | i :: u => row b z i x ++ next b z (x ^^ flip b i) u

private theorem expanded (f : Form P b z) (u : List Letter) :
    parity (u.flatMap P) = out b u := by
  induction u with
  | nil => rfl
  | cons i u ih => rw [List.flatMap_cons,parity_append,f.root,ih,out]

private theorem evolves (f : Form P b z) (u : List Letter) (x : Bool) :
    sweep P x (u.flatMap P) = (next b z x u).flatMap P := by
  induction u generalizing x with
  | nil => rfl
  | cons i u ih =>
    rw [List.flatMap_cons,sweep_append,f.root,ih,sweep_stripe,← expand_trim f.erase,
      f.stripes,next,List.flatMap_append]

theorem Form.names (f : Form P b z) (i : Letter) : label P i = i := by
  unfold label shear second
  rw [show P i = [i].flatMap P by simp]
  simp only [evolves f,expanded f]
  rcases i with ⟨a,c⟩
  clear f; revert a c b z
  decide

theorem Form.shape (f : Form P b z) : Shape P b := by
  constructor <;> rintro ⟨a,c⟩ x <;>
    rw [show P (a,c) = [(a,c)].flatMap P by simp] <;>
    simp only [second,shear,evolves f,expanded f] <;> clear f <;> revert a c b z x <;> decide

/-- Three bounded product words, with AA representing 01 in the marked case. -/
private def ring (b : Bool) (i : Letter) : List Letter :=
  if b && i == A then [A,A] else [i]

private theorem orbit (f : Form P b z) (i : Letter) (hi : i ≠ E) (x : Bool) :
    sweep P x ((ring b i).flatMap P) = (ring b (rotate i)).flatMap P := by
  rw [evolves f]
  have turn : ∀ a c b z x : Bool, (a,c) ≠ E →
      next b z x (ring b (a,c)) = ring b (rotate (a,c)) := by decide
  rw [turn i.1 i.2 b z x hi]

theorem Form.witness (f : Form P b z) :
    ∃ w, Bounded P w ∧ 0 < mass (cost P) w := by
  let N := 2 * (P A).length + (P B).length + (P C).length
  have bound (i : Letter) (hi : i ≠ E) (xs) :
      (run P ((ring b i).flatMap P) xs).length ≤ N := by
    induction xs generalizing i with
    | nil =>
      rcases i with ⟨a,c⟩
      cases a <;> cases c <;> cases b <;> simp [ring,E,A,B,C,run,N] at * <;> omega
    | cons x xs ih =>
      rw [run,orbit f _ hi]
      exact ih _ ((by decide : ∀ a c : Bool, (a,c) ≠ E → rotate (a,c) ≠ E) _ _ hi)
  refine ⟨[B],⟨N+1,?_⟩,?_⟩
  · rintro (_|⟨x,xs⟩)
    · change 1 ≤ N + 1; omega
    · cases x
      · have h := bound B (by decide) xs
        simpa [run,sweep,ring,A,B] using Nat.le_succ_of_le h
      · simp [run,sweep]
  · simp only [mass_cons,mass_nil,Nat.add_zero,Nat.pos_iff_ne_zero,Ne,zero_iff,f.names]
    decide

/-- Exact normal forms after naming the letters by their labels. The
    parameters and all eraser placements are unrestricted except for Form. -/
theorem normal_forms (P : Table Letter) :
    ((∀ i, label P i = i) ∧ (∃ t, Shape P t) ∧
      ∃ w, Bounded P w ∧ 0 < mass (cost P) w) ↔ ∃ b z, Form P b z := by
  constructor
  · rintro ⟨names,⟨_,g⟩,⟨_,hb,hp⟩⟩
    exact ⟨_,_,forced names g hb hp⟩
  · rintro ⟨b,z,f⟩
    exact ⟨f.names,⟨b,f.shape⟩,f.witness⟩

theorem Form.marked (f : Form P b z) : shear P (P A) = b := by
  rw [show P A = [A].flatMap P by simp]
  simp only [shear,evolves f,expanded f]
  clear f; revert b z
  decide

theorem Form.direct (f : Form P b z) : Direct01 P ↔ b = false := by
  constructor
  · rintro ⟨i,_,hs,ha,hc⟩
    have hi : i = A := by simpa [label,tag,hs,ha,hc] using (f.names i).symm
    rwa [hi,f.marked] at hs
  · intro h
    obtain ⟨_,hb,hp⟩ := f.witness
    obtain ⟨i,hi,hl,_⟩ := saturated_labels f.shape hb hp A
    rw [f.names] at hl
    subst i
    have hs := f.marked.trans h
    have hh := f.names A
    simp [label,tag,hs,A] at hh
    exact ⟨A,by simpa [run,sweep] using bounded_run hi [false],hs,hh⟩

theorem Form.minimum (f : Form P b z) (a : Bool) (u : Mask) (h : Solves u) :
    Minimum (ProgramLength P (prepend a u))
      (a.toNat + 2 * (if u 0 then 1 else if u 1 then 1 + b.toNat else 0)) := by
  classical
  obtain ⟨_,hb,hp⟩ := f.witness
  have opt := Primitive.minimum_length f.shape hb hp a u h
  cases b <;> simpa [price,f.direct] using opt

section Names
variable {α β : Type}

/-- These conditions only use lengths of finite histories and addition
of the weights read at a token. A change of alphabet transports both. -/
def Active (T : Table α) :=
  (∃ t, Shape T t) ∧ ∃ w, Bounded T w ∧ 0 < mass (cost T) w

private theorem rename {T : Table α} {U : Table β} (f : α → β)
    (onto : ∀ j, ∃ i, f i = j) (h : ∀ i, (T i).map f = U (f i)) (g : Active T) :
    Active U ∧ ∀ i, label U (f i) = label T i := by
  have cat (u : List α) (x : Bool) : sweep U x (u.map f) = (sweep T x u).map f :=
    (run_map f h u [x]).symm
  have q (i) : cost U (f i) = cost T i := by
    simp only [cost,← h,second,shear,cat,parity,List.length_map]
  obtain ⟨⟨t,hg⟩,w,hb,hp⟩ := g
  refine ⟨⟨⟨t,?_,?_⟩,w.map f,?_,?_⟩,?_⟩
  · intro j x
    obtain ⟨i,rfl⟩ := onto j
    simpa only [← h,shear,cat,parity,List.length_map] using hg.flat i x
  · intro j x
    obtain ⟨i,rfl⟩ := onto j
    simpa only [← h,second,shear,cat,parity,List.length_map] using hg.next i x
  · simpa only [Bounded,← run_map f h,List.length_map] using hb
  · simpa only [mass,List.map_map, Function.comp_def,q] using hp
  · intro i; simp only [label,← h,second,shear,cat,parity,List.length_map]

/-- Any alphabet enumerated by at most four letters. The conclusion
    includes a bijection carrying each entire row to a normal form. -/
theorem up_to_renaming (T : Table α) (L : List α) (cover : ∀ i, i ∈ L)
    (size : L.length ≤ 4) :
    Active T ↔ ∃ (f : α → Letter) (g : Letter → α) (U : Table Letter),
      (∀ i, g (f i) = i) ∧ (∀ j, f (g j) = j) ∧
      (∀ i, (T i).map f = U (f i)) ∧ ∃ b z, Form U b z := by
  constructor
  · intro h
    obtain ⟨_,hs⟩ := h.1
    obtain ⟨_,hb,hp⟩ := h.2
    let f := label T
    have all := four_labels hs hb hp
    let g (j : Letter) := Classical.choose (all j)
    have fg (j) : f (g j) = j := Classical.choose_spec (all j)
    have inj (j k) : g j = g k ↔ j = k :=
      ⟨fun e => by simpa only [fg] using congrArg f e,congrArg g⟩
    have gf (i) : g (f i) = i := by
      have hit : i ∈ [g E,g A,g B,g C] := by
        apply Classical.byContradiction
        intro hn
        have nd : (i :: [g E,g A,g B,g C]).Nodup := by
          rw [List.nodup_cons]
          exact ⟨hn,by simp [inj,E,A,B,C]⟩
        have := nd.length_le_of_subset (show _ ⊆ L from fun j _ => cover j)
        simp only [List.length_cons,List.length_nil] at this
        omega
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
      rcases hit with rfl|rfl|rfl|rfl <;> rw [fg]
    let U : Table Letter := fun j => (T (g j)).map f
    have map (i) : (T i).map f = U (f i) := by simp [U,gf]
    obtain ⟨act,names⟩ := rename f all map h
    have self (j) : label U j = j := by
      simpa only [show label T = f from rfl,fg] using names (g j)
    exact ⟨f,g,U,gf,fg,map,(normal_forms U).mp ⟨self,act⟩⟩
  · rintro ⟨f,g,U,gf,fg,h,b,z,hz⟩
    have map (j) : (U j).map g = T (g j) := by
      rw [← fg j,← h,List.map_map]
      simp [Function.comp_def,gf,fg]
    exact (rename g (fun i => ⟨f i,gf i⟩) map ⟨⟨b,hz.shape⟩,hz.witness⟩).1

end Names

end ClockSpectra.ThreeCycle
