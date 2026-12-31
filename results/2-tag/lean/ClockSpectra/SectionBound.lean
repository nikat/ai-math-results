import ClockSpectra.SectionLaw
import ClockSpectra.Interleaving
import ClockSpectra.Restricted
import ClockSpectra.SumSearch

/-!
# Boundedness under a quadratic section law

Three bits specify a token product on the entire input tree, whether its
production length is bounded or not. Tag each token by the action of its
predecessors. The length of the descendant is then a finite sum system
with eight states per letter.
-/
namespace ClockSpectra.SectionLaw
variable {α : Type} {P : Table α} {r s t : Bool}
abbrev Bits := Bool × Bool × Bool

def sig (P : Table α) (w : List α) : Bits := (parity w,shear P w,second P w)
def mul (p q : Bits) : Bits :=
  (p.1 ^^ q.1,p.2.1 ^^ q.2.1,p.2.2 ^^ q.2.2 ^^ (p.1 && q.2.1))
private def child (r s t : Bool) (q : Bits) (x : Bool) : Bits :=
  let y := q.2.2 ^^ (x && q.2.1)
  (y,false,(s && y) ^^ (r && q.1) ^^ (t && q.2.1))

private def act (r s t : Bool) (q : Bits) : List Bool → List Bool
  | [] => []
  | x::xs => (x ^^ q.1) :: act r s t (child r s t q x) xs

private theorem unit (r s t : Bool) (xs : List Bool) : act r s t (false,false,false) xs = xs := by
  induction xs <;> simp_all [act,child]

private theorem compose (r s t : Bool) (p q : Bits) (x : Bool) :
    mul (child r s t p x) (child r s t q (x ^^ p.1)) = child r s t (mul p q) x := by
  rcases p with ⟨a,b,c⟩
  rcases q with ⟨d,e,f⟩
  revert a b c d e f r s t x
  set_option maxRecDepth 4096 in decide

private theorem feed_act (g : SectionLaw P r s t) (u : List α) (q : Bits) (xs : List Bool) :
    feed P (u.flatMap P) (act r s t q xs) = act r s t (mul q (sig P (u.flatMap P))) xs := by
  induction xs generalizing u q with
  | nil => rfl
  | cons x xs ih =>
    let y := x ^^ q.1
    have eq : sig P ((stripe y (u.flatMap P)).flatMap P) =
        child r s t (sig P (u.flatMap P)) y := by
      obtain ⟨a,b⟩ := g.product u y
      have c : parity (sweep P y (u.flatMap P)) =
          (second P (u.flatMap P) ^^ (y && shear P (u.flatMap P))) := by
        cases y <;> simp [second,shear]
      simp only [← sweep_stripe,sig,child,a,b,c]
    rw [act,feed,act,sweep_stripe,ih,eq,compose]
    simp [sig,mul]

/-- In particular, equal triples yield identical actions on whole histories. -/
theorem token_action (g : SectionLaw P r s t) {u v : List α}
    (e : sig P (u.flatMap P) = sig P (v.flatMap P)) :
    feed P (u.flatMap P) = feed P (v.flatMap P) := by
  funext xs
  have h := g.feed_act u (false,false,false) xs
  rw [e] at h
  simpa only [unit] using h.trans (g.feed_act v (false,false,false) xs).symm

private def value (P : Table α) (r s t : Bool) (w : List Bool) (u : α × Bits) :=
  (run P (P u.1) (act r s t u.2 w)).length

/-- Scan the selected stripe, recording the action of the earlier factors. -/
def decorate (P : Table α) (q : Bits) : List α → List (α × Bits)
  | [] => []
  | i::u => (i,q) :: decorate P (mul q (sig P (P i))) u

private theorem split (g : SectionLaw P r s t) (u : List α) (q : Bits) :
    (decorate P q u).length = u.length ∧ ∀ w,
      (run P (u.flatMap P) (act r s t q w)).length = mass (value P r s t w) (decorate P q u) := by
  induction u generalizing q with
  | nil => exact ⟨rfl,by simp [run_nil_word,decorate]⟩
  | cons i u ih =>
    obtain ⟨hl,h⟩ := ih (mul q (sig P (P i)))
    refine ⟨by simp [decorate,hl],fun w => ?_⟩
    have eq : feed P (P i) (act r s t q w) = act r s t (mul q (sig P (P i))) w := by
      simpa using feed_act g [i] q w
    rw [List.flatMap_cons,run_append,List.length_append,eq,h,decorate,mass_cons]
    rfl

private def bits : List Bits :=
  [false,true].flatMap fun a => [false,true].flatMap fun b => [false,true].map fun c => (a,b,c)

private def states (L : List α) := L.flatMap fun i => bits.map (i,·)
private def row (P : Table α) (r s t : Bool) (u : α × Bits) (x : Bool) :=
  decorate P (child r s t u.2 x) (stripe (x ^^ u.2.1) (P u.1))

/-- Eight types per letter suffice, including products that are not bounded. -/
def system (g : SectionLaw P r s t) (L : List α) (cover : ∀ i, i ∈ L)
    {D : Nat} (limit : ∀ i, (P i).length ≤ D) : SumSystem (α × Bits) D where
  states := states L
  cover s := by
    have all : ∀ q : Bits, q ∈ bits := by
      rintro ⟨a,b,c⟩; revert a b c; decide
    exact List.mem_flatMap.mpr ⟨_,cover s.1,List.mem_map.mpr ⟨_,all s.2,rfl⟩⟩
  value := value P r s t
  start s := limit s.1
  row := row P r s t
  add u x := by
    unfold row
    obtain ⟨hl,eq⟩ := split g (stripe (x ^^ u.2.1) (P u.1)) (child r s t u.2 x)
    refine ⟨?_,fun w => ?_⟩
    · have := stripe_lengths (P u.1)
      have := limit u.1
      rw [hl]; cases x ^^ u.2.1 <;> omega
    · rw [value,act,run,sweep_stripe,eq]

/-- Exact support-graph criterion for the original physical production. -/
theorem graph_iff (g : SectionLaw P r s t) (L : List α) (cover : ∀ i, i ∈ L)
    {D : Nat} (hd : 0 < D) (limit : ∀ i, (P i).length ≤ D) (i : α) :
    Bounded P (P i) ↔ ¬ (system g L cover limit).Splits (i,false,false,false) := by
  rw [← SumSystem.criterion _ hd]
  simp only [system,value,unit,Bounded]

/-- Three walks on the same block test the original production. -/
theorem pump_iff (g : SectionLaw P r s t) (L : List α) (cover : ∀ i, i ∈ L)
    {D : Nat} (hd : 0 < D) (limit : ∀ i, (P i).length ≤ D) (i : α) :
    Bounded P (P i) ↔ ¬ (system g L cover limit).Pump (i,false,false,false) := by
  rw [← SumSystem.pump_iff _ hd]
  simp only [system,value,unit,Bounded]

/-- A uniform cutoff for every bounded token in a table satisfying the law.
A search reaching a longer word proves unboundedness. Otherwise closing
the finite set of descendants checks boundedness. -/
theorem token_bound (g : SectionLaw P r s t) (L : List α) (cover : ∀ i, i ∈ L)
    {D : Nat} (hd : 0 < D) (limit : ∀ i, (P i).length ≤ D) {i}
    (h : Bounded P (P i)) (xs : List Bool) :
    (run P (P i) xs).length ≤ D ^ (L.length*8 * 2^(L.length*8) + 1) := by
  let F := system g L cover limit
  have len : F.states.length = L.length * 8 := by
    simp only [F,system,states,List.length_flatMap,List.length_map]
    rw [show (fun _ : α => bits.length) = Function.const α 8 from rfl,
      List.map_const,List.sum_replicate_nat]
  obtain ⟨n,hn⟩ := h
  have result := F.bound hd (i := (i,false,false,false)) ⟨n,fun w => hn _⟩ xs
  rw [len] at result
  simpa only [F,system,value,unit] using result

/-- An executable test on decorated letters and triples of decorated letters.
The input bits are the coefficients in the order ρ, κ, σ. -/
def tokenTest [DecidableEq α] (P : Table α) (r s t : Bool) (L : List α) (i : α) :=
  SumSystem.test (states L) (row P r s t) (fun j => decide (0 < (P j.1).length))
    (i,false,false,false)

theorem tokenTest_iff [DecidableEq α] (g : SectionLaw P r s t) (L : List α)
    (cover : ∀ i, i ∈ L) (i : α) :
    tokenTest P r s t L i = true ↔ Bounded P (P i) := by
  let D := (L.map fun i => (P i).length).sum + 1
  have limit (j) : (P j).length ≤ D := by
    obtain ⟨l,h,eq⟩ := List.mem_iff_append.mp (cover j)
    unfold D
    rw [eq,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
    omega
  have h := SumSystem.test_iff (system g L cover limit) (Nat.zero_lt_succ _)
    (i,false,false,false)
  simpa only [system,value,unit,Bounded,tokenTest,act,run] using h

end ClockSpectra.SectionLaw
