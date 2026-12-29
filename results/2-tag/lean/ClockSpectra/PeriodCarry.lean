import ClockSpectra.PeriodSpan
/-!
# Exact reachability of zero carry

A branch stops at a repeated carry. The size of the finite box supplies
fuel, while the enumeration of the box itself occurs only in the proof.
-/
namespace ClockSpectra.Linear
variable {ι : Type} {xs : List (V ι)} {v w d : V ι} {B b : Nat}

structure Index (ι : Type) where
  all : List ι
  covers : ∀ i, i ∈ all

def Box (B : Nat) (v : V ι) := ∀ i, (v i).natAbs ≤ B

theorem equation.bound (he : equation v d w) (a : Box B v) (b : Box B d) : Box B w := by
  intro i
  specialize he i
  specialize a i
  specialize b i
  omega

theorem equation.unique (he : equation v d w) : half v d = w := by
  funext i
  specialize he i
  unfold half
  omega

def codes (B : Nat) : Nat → List (List Int)
  | 0 => [[]]
  | n+1 => (List.range (2*B+1)).flatMap fun (k:Nat) =>
      (codes B n).map (fun l => ((k:Int)-B)::l)

theorem codes_length (B n : Nat) : (codes B n).length = (2*B+1)^n := by
  induction n with
  | zero => simp [codes]
  | succ n ih =>
    rw [codes,Nat.pow_succ]
    have helper (l : List Nat) :
        (l.flatMap fun (k:Nat) => (codes B n).map (fun t => ((k:Int)-B)::t)).length =
          (2*B+1)^n*l.length := by
      induction l with
      | nil => simp
      | cons k l h =>
        simp only [List.flatMap_cons,List.length_append,List.length_map,
          List.length_cons,h,ih,Nat.mul_succ]
        omega
    rw [helper,List.length_range]

theorem code_mem (is : List ι) (h : Box B v) : is.map v ∈ codes B is.length := by
  induction is with
  | nil => simp [codes]
  | cons i is ih =>
    have e := h i
    refine List.mem_flatMap.mpr ⟨(v i + B).toNat,List.mem_range.mpr (by omega),?_⟩
    exact List.mem_map.mpr ⟨_,ih,by simp only [List.map_cons,List.cons.injEq]; exact ⟨by omega,trivial⟩⟩

variable (I : Index ι)
def zeroTest (v : V ι) := I.all.all (fun i => v i == 0)
def stepTest (v d : V ι) := I.all.all (fun i => v i == d i + 2 * half v d i)

theorem zeroTest_iff : zeroTest I v = true ↔ v = nilV := by
  simp only [zeroTest,List.all_eq_true,beq_iff_eq]
  exact ⟨fun h => funext fun i => h i (I.covers i),by rintro rfl; simp [nilV]⟩

theorem stepTest_iff : stepTest I v d = true ↔ equation v d (half v d) := by
  simp only [stepTest,List.all_eq_true,beq_iff_eq]
  exact ⟨fun h i => h i (I.covers i),fun h i _ => h i⟩

def go (xs : List (V ι)) : Nat → List (List Int) → V ι → Bool
  | 0, _, _ => false
  | n+1, seen, v =>
    if I.all.map v ∈ seen then false else
      zeroTest I v || (digits xs).any fun d =>
        stepTest I v d && go xs n (I.all.map v::seen) (half v d)

theorem go_sound {n seen} (h : go I xs n seen v = true) : Span xs v := by
  induction n generalizing seen v with
  | zero => simp [go] at h
  | succ n ih =>
    rw [go] at h
    split at h
    · contradiction
    simp only [Bool.or_eq_true,zeroTest_iff,List.any_eq_true,Bool.and_eq_true,stepTest_iff] at h
    rcases h with rfl|⟨d,hd,e,r⟩
    · exact span_zero _
    · exact e.combine hd (ih r)

/-- If the search missed a solution, a discarded carry was already solvable
with coefficients at most as large. A repeated initial carry gives a strictly
smaller solution and can be eliminated by induction. -/
theorem go_missed (bd : ∀ d ∈ digits xs, Box B d)
    (hb : Comb b xs v) (hv : Box B v) {seen : List (List Int)}
    {n : Nat} {S : List (List Int)}
    (card : S.length ≤ n)
    (covers : ∀ u, Box B u → I.all.map u ∉ seen → I.all.map u ∈ S)
    (h : go I xs n seen v ≠ true) :
    ∃ u, I.all.map u ∈ seen ∧ Comb b xs u := by
  induction b using Nat.strongRecOn generalizing v n seen S with
  | ind b ih =>
    by_cases hm : I.all.map v ∈ seen
    · exact ⟨_,hm,hb⟩
    have hs := covers _ hv hm
    cases n with
    | zero => have := List.length_pos_of_mem hs; omega
    | succ n =>
      have h0 := h
      rw [go] at h
      simp only [hm,↓reduceIte] at h
      simp only [Ne,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,zeroTest_iff,stepTest_iff] at h
      have hn : v ≠ nilV := fun he => h (.inl he)
      have hb0 : b ≠ 0 := by rintro rfl; exact hn hb.zero
      obtain ⟨d,hd,w,e,hw⟩ := hb.split
      have hn' : go I xs n (I.all.map v::seen) w ≠ true := by
        intro hr
        apply h
        refine .inr ⟨d,hd,?_,?_⟩
        · rw [e.unique]; exact e
        · rw [e.unique]; exact hr
      have card' : (S.erase (I.all.map v)).length ≤ n := by
        rw [List.length_erase_of_mem hs];omega
      have covers' : ∀ u, Box B u → I.all.map u ∉ I.all.map v::seen →
          I.all.map u ∈ S.erase (I.all.map v) := by
        intro u hu hne
        simp only [List.mem_cons,not_or] at hne
        exact (List.mem_erase_of_ne hne.1).mpr (covers _ hu hne.2)
      obtain ⟨u,hum,hu⟩ := ih (b/2) (by omega) hw (e.bound hv (bd d hd)) card' covers' hn'
      rcases List.mem_cons.mp hum with he|he
      · have eu : u = v := funext fun i => List.map_eq_map_iff.mp he i (I.covers i)
        subst u
        obtain ⟨t,ht,ct⟩ := ih (b/2) (by omega) hu hv card covers h0
        exact ⟨_,ht,ct.mono (by omega)⟩
      · exact ⟨_,he,hu.mono (by omega)⟩

def radius (vs : List (V ι)) : Nat :=
  (vs.map fun v => (I.all.map fun i => (v i).natAbs).sum).sum

private theorem sumBound {t : Nat} {l : List Nat} (h : t ∈ l) : t ≤ l.sum := by
  induction l with
  | nil => contradiction
  | cons u l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · specialize ih h; omega

theorem radius_ok {vs : List (V ι)} (h : v ∈ vs) : Box (radius I vs) v := by
  intro i
  have hc := List.mem_map_of_mem (f:=fun j => (v j).natAbs) (I.covers i)
  exact Nat.le_trans (sumBound hc) (sumBound (List.mem_map.mpr ⟨v,h,rfl⟩))

def check (xs : List (V ι)) (v : V ι) : Bool :=
  go I xs ((2 * radius I (v::digits xs) + 1)^I.all.length) [] v

theorem check_iff : check I xs v = true ↔ Span xs v := by
  refine ⟨go_sound I,?_⟩
  rintro ⟨b,hb⟩
  let B := radius I (v::digits xs)
  have bd : ∀ d ∈ digits xs, Box B d := fun d hd =>
    radius_ok I (List.mem_cons_of_mem _ hd)
  have hv : Box B v := radius_ok I (List.mem_cons_self ..)
  apply Classical.byContradiction
  intro h
  obtain ⟨u,hu,_⟩ := go_missed I bd hb hv (Nat.le_of_eq (codes_length B I.all.length))
    (fun _ hv _ => code_mem _ hv) (seen:=[]) h
  contradiction
end ClockSpectra.Linear
