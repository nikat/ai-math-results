import Std

/-! Reindex a join by passing occurrences. Keys and payloads can repeat.
Uniqueness is required only of the labels identifying the occurrences
in the two inputs and the output. -/
namespace MSSC.Covering.Join

variable {X Y Z T : Type} {xs : List X} {ys : List Y} {zs : List Z}
  {pass : X → Y → Bool} {keep : Z → Bool}

def pairs (xs : List X) (ys : List Y) (pass : X → Y → Bool) : List (X × Y) :=
  xs.flatMap fun x => (ys.filter (pass x)).map (Prod.mk x)

theorem mem_pairs {x : X} {y : Y} :
    (x,y) ∈ pairs xs ys pass ↔ x ∈ xs ∧ y ∈ ys ∧ pass x y = true := by
  simp [pairs]

theorem pairs_length (xs : List X) (ys : List Y) (pass : X → Y → Bool) :
    (pairs xs ys pass).length = (xs.map fun x => ys.countP (pass x)).sum := by
  simp only [pairs,List.length_flatMap,List.length_map,List.countP_eq_length_filter]

theorem pairs_nodup (hx : xs.Nodup) (hy : ys.Nodup) : (pairs xs ys pass).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp hx
    rw [pairs,List.flatMap_cons,List.nodup_append]
    refine ⟨?_,ih tail,?_⟩
    · exact List.Pairwise.map _ (fun _ _ ne h => ne (Prod.mk.inj h).2)
        (List.filter_sublist.nodup hy)
    · intro a ha b hb eq
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp ha
      subst b
      exact absent (mem_pairs.mp hb).1

private theorem count_one [DecidableEq X] {x : X} (nd : xs.Nodup) (h : x ∈ xs) :
    xs.count x = 1 := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    by_cases eq : a = x
    · subst a
      rw [List.count_cons_self,List.count_eq_zero_of_not_mem absent]
    · rw [List.count_cons_of_ne eq]
      exact ih tail ((List.mem_cons.mp h).resolve_left (Ne.symm eq))

theorem perm_of_nodup (hx : xs.Nodup) {us : List X} (hu : us.Nodup)
    (eq : ∀ x, x ∈ xs ↔ x ∈ us) : xs.Perm us := by
  classical
  apply List.perm_iff_count.mpr
  intro x
  by_cases h : x ∈ xs
  · rw [count_one hx h,count_one hu ((eq x).mp h)]
  · rw [List.count_eq_zero_of_not_mem h,
      List.count_eq_zero_of_not_mem (mt (eq x).mpr h)]

/-- One structural pair for each retained event, with exact image and
no collisions among retained labels. -/
structure Exact (xs : List X) (ys : List Y) (zs : List Z)
    (pass : X → Y → Bool) (keep : Z → Bool) (encode : Z → X × Y) : Prop where
  image : ∀ x y, (x ∈ xs ∧ y ∈ ys ∧ pass x y = true) ↔
    ∃ z ∈ zs, keep z = true ∧ encode z = (x,y)
  unique : ∀ z ∈ zs, keep z = true → ∀ z' ∈ zs, keep z' = true →
    encode z = encode z' → z = z'

variable {encode : Z → X × Y}

theorem Exact.perm (e : Exact xs ys zs pass keep encode)
    (hx : xs.Nodup) (hy : ys.Nodup) (hz : zs.Nodup) :
    (pairs xs ys pass).Perm ((zs.filter keep).map encode) := by
  apply perm_of_nodup (pairs_nodup hx hy)
  · rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply (List.filter_sublist.nodup hz).imp_of_mem
    intro z t h g ne eq
    obtain ⟨z₁,z₂⟩ := List.mem_filter.mp h
    obtain ⟨t₁,t₂⟩ := List.mem_filter.mp g
    exact ne (e.unique z z₁ z₂ t t₁ t₂ eq)
  · rintro ⟨x,y⟩
    rw [mem_pairs,e.image]
    simp only [List.mem_map,List.mem_filter,and_assoc]

theorem Exact.count (e : Exact xs ys zs pass keep encode)
    (hx : xs.Nodup) (hy : ys.Nodup) (hz : zs.Nodup) :
    (xs.map fun x => ys.countP (pass x)).sum = zs.countP keep := by
  have len := (e.perm hx hy hz).length_eq
  rwa [pairs_length,List.length_map,←List.countP_eq_length_filter] at len

/-- Projecting labels can merge values. This preserves the multiplicity
of every projected record, including an arbitrary payload. -/
theorem Exact.project (e : Exact xs ys zs pass keep encode)
    (hx : xs.Nodup) (hy : ys.Nodup) (hz : zs.Nodup)
    (f : X → Y → T) (g : Z → T)
    (same : ∀ z ∈ zs, keep z = true → f (encode z).1 (encode z).2 = g z) :
    ((pairs xs ys pass).map fun xy => f xy.1 xy.2).Perm ((zs.filter keep).map g) := by
  have h := (e.perm hx hy hz).map (fun xy => f xy.1 xy.2)
  rw [List.map_map] at h
  have eq : ((zs.filter keep).map fun z => f (encode z).1 (encode z).2) =
      (zs.filter keep).map g := List.map_congr_left fun z hz =>
    same z (List.mem_filter.mp hz).1 (List.mem_filter.mp hz).2
  rw [←eq]
  exact h

/-- The inverse only needs to be defined on passing pairs. -/
theorem exact_of_inverse
    (decode : ∀ x ∈ xs, ∀ y ∈ ys, pass x y = true → Z)
    (forward : ∀ x (hx : x ∈ xs) y (hy : y ∈ ys) (hp : pass x y = true),
      let z := decode x hx y hy hp
      z ∈ zs ∧ keep z = true ∧ encode z = (x,y))
    (back : ∀ z ∈ zs, keep z = true →
      ∃ (hx : (encode z).1 ∈ xs) (hy : (encode z).2 ∈ ys)
        (hp : pass (encode z).1 (encode z).2 = true),
        decode (encode z).1 hx (encode z).2 hy hp = z) :
    Exact xs ys zs pass keep encode := by
  constructor
  · intro x y
    constructor
    · rintro ⟨hx,hy,hp⟩
      exact ⟨_,forward x hx y hy hp⟩
    · rintro ⟨z,hz,hk,h⟩
      have result := back z hz hk
      rw [h] at result
      obtain ⟨hx,hy,hp,_⟩ := result
      exact ⟨hx,hy,hp⟩
  · intro z hz hk z' hz' hk' eq
    have result := back z hz hk
    rw [eq] at result
    obtain ⟨_,_,_,left⟩ := result
    obtain ⟨_,_,_,right⟩ := back z' hz' hk'
    exact left.symm.trans right

theorem index_map (xs : List X) : (List.finRange xs.length).map xs.get = xs := by
  rw [List.finRange,List.map_ofFn]
  exact List.ofFn_getElem

/-- Use positions as labels when the lists themselves have repetitions. -/
theorem count_occurrences
    {tag : Fin zs.length → Fin xs.length × Fin ys.length}
    (e : Exact (List.finRange xs.length) (List.finRange ys.length) (List.finRange zs.length)
      (fun i j => pass (xs.get i) (ys.get j)) (fun k => keep (zs.get k)) tag) :
    (xs.map fun x => ys.countP (pass x)).sum = zs.countP keep := by
  have hits := e.count (List.nodup_finRange _) (List.nodup_finRange _) (List.nodup_finRange _)
  have key (x : X) :
      (List.finRange ys.length).countP (fun j => pass x (ys.get j)) = ys.countP (pass x) := by
    simpa only [List.countP_map,Function.comp_def] using
      congrArg (List.countP (pass x)) (index_map ys)
  have out : (List.finRange zs.length).countP (fun k => keep (zs.get k)) = zs.countP keep := by
    simpa only [List.countP_map,Function.comp_def] using
      congrArg (List.countP keep) (index_map zs)
  simp only [key,out] at hits
  rw [←index_map xs,List.map_map]
  exact hits

variable {Addr : Z → Type} {addresses : ∀ z, List (Addr z)} {test : ∀ z, Addr z → Bool}

/-- Retain both a cell and its address. The address type can depend
on the cell, for instance when the masks have different lengths. -/
def events (zs : List Z) (addresses : ∀ z, List (Addr z)) (test : ∀ z, Addr z → Bool) :
    List (Sigma Addr) :=
  zs.flatMap fun z => ((addresses z).filter (test z)).map (Sigma.mk z)

theorem events_length (zs : List Z) (addresses : ∀ z, List (Addr z))
    (test : ∀ z, Addr z → Bool) :
    (events zs addresses test).length =
      (zs.map fun z => (addresses z).countP (test z)).sum := by
  simp only [events,List.length_flatMap,List.length_map,List.countP_eq_length_filter]

theorem mem_events {z : Z} {a : Addr z} :
    ⟨z,a⟩ ∈ events zs addresses test ↔
      z ∈ zs ∧ a ∈ addresses z ∧ test z a = true := by
  rw [events,List.mem_flatMap]
  constructor
  · rintro ⟨u,hu,he⟩
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp he
    cases eq
    exact ⟨hu,List.mem_filter.mp hb⟩
  · rintro ⟨hz,ha,hp⟩
    exact ⟨z,hz,List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨ha,hp⟩,rfl⟩⟩

theorem events_nodup (hz : zs.Nodup)
    (ha : ∀ z ∈ zs, (addresses z).Nodup) : (events zs addresses test).Nodup := by
  induction zs with
  | nil => exact List.nodup_nil
  | cons z zs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp hz
    rw [events,List.flatMap_cons,List.nodup_append]
    refine ⟨?_,ih tail (fun u hu => ha u (List.mem_cons_of_mem _ hu)),?_⟩
    · exact List.Pairwise.map _ (fun _ _ ne h => ne (eq_of_heq (Sigma.mk.inj h).2))
        (List.filter_sublist.nodup (ha z List.mem_cons_self))
    · intro a ha b hb eq
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
      subst b
      exact absent (mem_events.mp hb).1

/-- Count passing pairs by cells and their locally admissible addresses.
The same donor may occur at several distinct addresses. -/
theorem count_events (hx : xs.Nodup) (hy : ys.Nodup) (hz : zs.Nodup)
    (ha : ∀ z ∈ zs, (addresses z).Nodup)
    (tag : ∀ z, Addr z → X × Y)
    (image : ∀ x y, (x ∈ xs ∧ y ∈ ys ∧ pass x y = true) ↔
      ∃ z ∈ zs, ∃ a ∈ addresses z, test z a = true ∧ tag z a = (x,y))
    (unique : ∀ z ∈ zs, ∀ a ∈ addresses z, test z a = true →
      ∀ t ∈ zs, ∀ b ∈ addresses t, test t b = true →
      tag z a = tag t b → (⟨z,a⟩ : Sigma Addr) = ⟨t,b⟩) :
    (xs.map fun x => ys.countP (pass x)).sum =
      (zs.map fun z => (addresses z).countP (test z)).sum := by
  have exactness : Exact xs ys (events zs addresses test) pass (fun _ => true)
      (fun e => tag e.1 e.2) := by
    constructor
    · intro x y
      rw [image]
      constructor
      · rintro ⟨z,hz,a,ha,hp,eq⟩
        exact ⟨⟨z,a⟩,mem_events.mpr ⟨hz,ha,hp⟩,rfl,eq⟩
      · rintro ⟨⟨z,a⟩,he,_,eq⟩
        obtain ⟨hz,ha,hp⟩ := mem_events.mp he
        exact ⟨z,hz,a,ha,hp,eq⟩
    · rintro ⟨z,a⟩ he _ ⟨t,b⟩ hf _ eq
      obtain ⟨hz,ha,hp⟩ := mem_events.mp he
      obtain ⟨ht,hb,hq⟩ := mem_events.mp hf
      exact unique _ hz _ ha hp _ ht _ hb hq eq
  rw [exactness.count hx hy (events_nodup hz ha),List.countP_eq_length_filter,
    List.filter_eq_self.mpr (fun _ _ => rfl),events_length]

/-- A structural bijection can be reused for a changing numerical
test, such as a new modulus in the same trial stage. -/
theorem Exact.restrict (e : Exact xs ys zs pass keep encode)
    (pairTest : X → Y → Bool) (eventTest : Z → Bool)
    (same : ∀ z ∈ zs, keep z = true →
      pairTest (encode z).1 (encode z).2 = eventTest z) :
    Exact xs ys zs (fun x y => pass x y && pairTest x y)
      (fun z => keep z && eventTest z) encode := by
  constructor
  · intro x y
    constructor
    · rintro ⟨hx,hy,hp⟩
      obtain ⟨ok,hit⟩ := Bool.and_eq_true_iff.mp hp
      obtain ⟨z,hz,hk,eq⟩ := (e.image x y).mp ⟨hx,hy,ok⟩
      refine ⟨z,hz,Bool.and_eq_true_iff.mpr ⟨hk,?_⟩,eq⟩
      rw [←same z hz hk,eq]
      exact hit
    · rintro ⟨z,hz,hk,eq⟩
      obtain ⟨ok,hit⟩ := Bool.and_eq_true_iff.mp hk
      obtain ⟨hx,hy,hp⟩ := (e.image x y).mpr ⟨z,hz,ok,eq⟩
      rw [←same z hz ok,eq] at hit
      exact ⟨hx,hy,Bool.and_eq_true_iff.mpr ⟨hp,hit⟩⟩
  · intro z hz hk t ht hl
    exact e.unique z hz (Bool.and_eq_true_iff.mp hk).1 t ht (Bool.and_eq_true_iff.mp hl).1

end MSSC.Covering.Join
