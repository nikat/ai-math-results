import ClockSpectra.PeriodFastReach

/-!
# Finite elimination on reachable states

A loop carrying a single vector needs just one nonnegative ray.
Store each intermediate edge table before eliminating another vertex.
The equality for cached functions applies to every input, including
keys outside the table.
-/
namespace ClockSpectra.Linear
variable {A Q ι : Type}

def fastRepeat (p : Piece ι) : Family ι :=
  match p.rays with
  | [] => [⟨nilV,[p.base]⟩]
  | _::_ => repeatPiece p

theorem fastRepeat_iff {p : Piece ι} {v : V ι} :
    Hit (fastRepeat p) v ↔ Many (Point p) v := by
  rw [←repeat_iff]
  cases p with
  | mk b R =>
    cases R with
    | cons => rfl
    | nil =>
      simp only [fastRepeat,repeatPiece,hit_union,hit_single,hit_cons,hit_nil,or_false,
        Point,span_cons,span_nil,zero_plus]
      constructor
      · rintro ⟨_,⟨n,_,rfl,rfl⟩,rfl⟩
        cases n with
        | zero => left; funext i; simp [plus,scale,nilV]
        | succ n =>
          right
          exact ⟨_,⟨n,_,rfl,rfl⟩,by funext i; simp [plus,scale,Int.add_mul,nilV];omega⟩
      · rintro (rfl|⟨_,⟨n,_,rfl,rfl⟩,rfl⟩)
        · exact ⟨_,⟨0,_,rfl,rfl⟩,by funext i;simp [plus,scale,nilV]⟩
        · exact ⟨_,⟨n+1,_,rfl,rfl⟩,by funext i;simp [plus,scale,Int.add_mul,nilV];omega⟩

def fastStar : Family ι → Family ι
  | [] => single nilV
  | p::R => prod (fastRepeat p) (fastStar R)

theorem fastStar_iff {L : Family ι} {v : V ι} :
    Hit (fastStar L) v ↔ Many (Hit L) v := by
  induction L generalizing v with
  | nil => exact hit_star (L:=[])
  | cons p L ih => simp only [fastStar,hit_prod,fastRepeat_iff,ih,many_cons]

variable {E : Graph Q ι} {S : List Q} {x y z k : Q} {v : V ι}

def link (t : Family ι) (a b : Family ι) : Family ι :=
  match a,b with
  | [],_ | _,[] => []
  | _,_ => prod a (prod t b)

theorem link_eq (t a b : Family ι) : link t a b = prod a (prod t b) := by
  have aux (L : Family ι) : prod L [] = [] := by simp [prod]
  cases a <;> cases b <;> simp [link,aux] <;> rfl

def fastBypass (E : Graph Q ι) (k : Q) : Graph Q ι :=
  let loop := fastStar (E k k)
  fun x y => E x y ++ link loop (E x k) (E k y)

theorem fastBypass_iff : Hit (fastBypass E k x y) v ↔ Hit (bypass E k x y) v := by
  simp only [fastBypass,link_eq,bypass,hit_union,hit_prod,fastStar_iff,hit_star]

theorem path_replace {F : Graph Q ι} (he : ∀ a b t, Hit (E a b) t → Hit (F a b) t)
    (h : Path E S x y v) : Path F S x y v := by
  induction h with
  | one e => exact .one (he _ _ _ e)
  | step e m _ ih => exact .step (he _ _ _ e) m ih

theorem fastBypass_path : Path (fastBypass E k) S x y v ↔ Path E (k::S) x y v := by
  rw [←bypass_path]
  exact ⟨path_replace (fun _ _ _ => fastBypass_iff.mp),
    path_replace (fun _ _ _ => fastBypass_iff.mpr)⟩

variable [DecidableEq Q]

structure Cache (Q B : Type) where
  fn : Q → B
  table : List (Q × B)

def Cache.get {B : Type} (c : Cache Q B) (i : Q) :=
  match c.table.find? (fun t => decide (t.1=i)) with
  | some t => t.2
  | none => c.fn i

@[noinline] def cached {B : Type} (f : Q → B) (keys : List Q) : Cache Q B :=
  ⟨f,keys.map (fun k => (k,f k))⟩

theorem cached_eq {B : Type} (f : Q → B) (keys : List Q) : (cached f keys).get = f := by
  funext i
  unfold Cache.get cached
  split
  next e =>
    have he := List.find?_some e
    obtain ⟨k,_,hk⟩ := List.mem_map.mp (List.mem_of_find?_eq_some e)
    subst_vars
    simp at he
    rw [←he]
  next => rfl

@[noinline] def cacheGraph (E : Graph Q ι) (xs ys : List Q) : Cache Q (Cache Q (Family ι)) :=
  cached (fun x => cached (E x) ys) xs

def Cache.graph (c : Cache Q (Cache Q (Family ι))) : Graph Q ι :=
  fun x y => (c.get x).get y

theorem cacheGraph_eq (E : Graph Q ι) (xs ys : List Q) : (cacheGraph E xs ys).graph = E := by
  funext x y
  simp [Cache.graph,cacheGraph,cached_eq]

/- The initial state is eliminated last. Its loops can be starred
directly, avoiding a final product with two further copies of the
entire loop family. -/
def Walk (E : Graph Q ι) (S : List Q) (x y : Q) (v : V ι) :=
  (x = y ∧ v = nilV) ∨ Path E S x y v

omit [DecidableEq Q] in
theorem Walk.loop {u : V ι} (h : Many (Hit (E x x)) u) (g : Walk E [x] x y v) :
    Walk E [x] x y (plus u v) := by
  induction h with
  | nil => simpa using g
  | step e _ ih =>
    rw [plus_assoc]
    rcases ih with ⟨rfl,hz⟩|hp
    · rw [hz,plus_zero]
      exact .inr (.one e)
    · exact .inr (.step e (by simp) hp)

omit [DecidableEq Q] in
theorem at_last (h : Path E [x] x y v) :
    ∃ a b, Many (Hit (E x x)) a ∧ Hit (E x y) b ∧ v = plus a b := by
  suffices ∀ {z u}, Path E [x] z y u → z = x →
      ∃ a b, Many (Hit (E x x)) a ∧ Hit (E x y) b ∧ u = plus a b from
    this h rfl
  clear h
  intro z u hu
  induction hu with
  | one e => intro he; subst_vars; exact ⟨_,_,.nil,e,by simp⟩
  | step e m _ ih =>
    intro he
    obtain ⟨a,b,ha,hb,hv⟩ := ih (List.mem_singleton.mp m)
    have := List.mem_singleton.mp m
    subst_vars
    exact ⟨_,_,.step e ha,hb,by simp [plus_assoc]⟩

def lastEdge (E : Graph Q ι) (x y : Q) :=
  let loop := fastStar (E x x)
  if x=y then loop else prod loop (E x y)

theorem lastEdge_iff : Hit (lastEdge E x y) v ↔ Walk E [x] x y v := by
  unfold lastEdge
  dsimp only
  split
  next he =>
    subst y
    rw [fastStar_iff]
    constructor
    · intro h
      simpa using Walk.loop h (show Walk E [x] x x nilV from .inl ⟨rfl,rfl⟩)
    · rintro (⟨_,rfl⟩|h)
      · exact .nil
      · obtain ⟨_,_,ha,hb,rfl⟩ := at_last h
        exact ha.add (by simpa using Many.step hb .nil)
  next he =>
    rw [hit_prod]
    constructor
    · rintro ⟨a,b,ha,hb,rfl⟩
      exact Walk.loop (fastStar_iff.mp ha) (.inr (.one hb))
    · rintro (⟨h,_⟩|h)
      · contradiction
      · obtain ⟨_,_,ha,hb,rfl⟩ := at_last h
        exact ⟨_,_,fastStar_iff.mpr ha,hb,rfl⟩

def finish (E : Graph Q ι) (x y : Q) : List Q → Family ι
  | [] => lastEdge E x y
  | k::ks =>
    let next := cacheGraph (fastBypass E k) (x::ks).eraseDups (y::ks).eraseDups
    finish next.graph x y ks

theorem hit_finish : Hit (finish E x y S) v ↔ Walk E (S++[x]) x y v := by
  induction S generalizing E with
  | nil => exact lastEdge_iff
  | cons k ks ih =>
    simp only [finish,cacheGraph_eq,ih,Walk,fastBypass_path]
    rfl

namespace Machine
variable (M : Machine A Q ι)

def fastImage (x y : Q) : Family ι :=
  let R := (M.reach x).val
  if y ∈ R then
    finish (cacheGraph M.edges R R).graph x y (R.erase x)
  else []

theorem fastImage_iff : Hit (M.fastImage x y) v ↔ ∃ w, M.run x w = y ∧ M.total x w = v := by
  unfold fastImage
  dsimp only
  split
  next =>
    rw [cacheGraph_eq,hit_finish,Walk]
    constructor
    · rintro (h|h)
      · exact ⟨[],h.1,h.2.symm⟩
      · exact M.path_run_any h
    · rintro ⟨w,rfl,rfl⟩
      by_cases h : w = []
      · subst w; left; simp [run,total]
      · have hx : x ∈ (M.reach x).val.erase x ++ [x] := by simp
        have hc : M.closed ((M.reach x).val.erase x ++ [x]) := by
          intro p hp a
          have hm : p ∈ (M.reach x).val := by
            rcases List.mem_append.mp hp with hp|hp
            · exact List.mem_of_mem_erase hp
            · rw [List.mem_singleton.mp hp]
              exact (M.reach x).property.1
          have hn := (M.reach x).property.2.1 p hm a
          by_cases h : M.next p a = x
          · simp [h]
          · exact List.mem_append_left _ ((List.mem_erase_of_ne h).mpr hn)
        exact .inr (M.run_path_closed hc hx w h)
  next h =>
    exact ⟨fun he => (hit_nil he).elim,
      fun ⟨w,hw,_⟩ => (h ((M.mem_reach x y).mpr ⟨w,hw⟩)).elim⟩

end Machine
end ClockSpectra.Linear

