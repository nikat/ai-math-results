import ClockSpectra.PeriodFamily
/-! Finite graph elimination with semilinear edge labels. -/
namespace ClockSpectra.Linear
abbrev Graph (Q ι : Type) := Q → Q → Family ι
variable {Q ι : Type}

inductive Path (E : Graph Q ι) (S : List Q) : Q → Q → V ι → Prop where
  | one {x y v} : Hit (E x y) v → Path E S x y v
  | step {x y z v w} : Hit (E x y) v → y ∈ S → Path E S y z w →
      Path E S x z (plus v w)

variable {E : Graph Q ι} {S : List Q} {x y z k : Q} {v w : V ι}

theorem Path.join (h : Path E S x y v) (hy : y ∈ S) (g : Path E S y z w) :
    Path E S x z (plus v w) := by
  induction h with
  | one e => exact .step e hy g
  | step e t _ ih => rw [plus_assoc]; exact .step e t (ih hy g)

def bypass (E : Graph Q ι) (k : Q) (x y : Q) : Family ι :=
  E x y ++ prod (E x k) (prod (star (E k k)) (E k y))

theorem bypass_iff : Hit (bypass E k x y) v ↔ Hit (E x y) v ∨
    ∃ a r b, Hit (E x k) a ∧ Many (Hit (E k k)) r ∧ Hit (E k y) b ∧
      v = plus a (plus r b) := by
  simp only [bypass,hit_union,hit_prod,hit_star]
  refine or_congr_right ?_
  constructor
  · rintro ⟨a,t,ha,⟨r,b,hr,hb,rfl⟩,rfl⟩
    exact ⟨_,_,_,ha,hr,hb,rfl⟩
  · rintro ⟨a,r,b,ha,hr,hb,rfl⟩
    exact ⟨_,_,ha,⟨_,_,hr,hb,rfl⟩,rfl⟩

theorem expand (h : Hit (bypass E k x y) v) : Path E (k::S) x y v := by
  rcases bypass_iff.mp h with e|⟨a,r,b,ha,hr,hb,rfl⟩
  · exact .one e
  refine .step ha (by simp) ?_
  clear h
  induction hr with
  | nil => rw [zero_plus];exact .one hb
  | step e _ ih => rw [plus_assoc]; exact .step e (by simp) ih

theorem prependEdge (a : Hit (E x k) v) (b : Hit (bypass E k k y) w) :
    Hit (bypass E k x y) (plus v w) := by
  apply bypass_iff.mpr
  right
  rcases bypass_iff.mp b with e|⟨u,r,t,hu,hr,ht,rfl⟩
  · exact ⟨_,_,_,a,.nil,e,by simp⟩
  · exact ⟨_,_,_,a,.step hu hr,ht,by simp [plus_assoc]⟩

theorem prependPath (a : Hit (E x k) v) (b : Path (bypass E k) S k y w) :
    Path (bypass E k) S x y (plus v w) := by
  cases b with
  | one e => exact .one (prependEdge a e)
  | step e hs g => rw [← plus_assoc];exact .step (prependEdge a e) hs g

theorem bypass_path : Path (bypass E k) S x y v ↔ Path E (k::S) x y v := by
  constructor
  · intro h
    induction h with
    | one e => exact expand e
    | step e hs _ ih => exact (expand e).join (List.mem_cons_of_mem _ hs) ih
  · intro h
    induction h with
    | one e => exact .one (bypass_iff.mpr (.inl e))
    | step e hs _ ih =>
      rcases List.mem_cons.mp hs with rfl|hs
      · exact prependPath e ih
      · exact .step (bypass_iff.mpr (.inl e)) hs ih

def paths (E : Graph Q ι) : List Q → Graph Q ι
  | [] => E
  | k::ks => paths (bypass E k) ks

theorem hit_paths : Hit (paths E S x y) v ↔ Path E S x y v := by
  induction S generalizing E with
  | nil =>
    refine ⟨Path.one,?_⟩
    intro h
    cases h with
    | one e => exact e
    | step _ hm _ => contradiction
  | cons k ks ih => rw [paths,ih,bypass_path]

end ClockSpectra.Linear
