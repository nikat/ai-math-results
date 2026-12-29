import ClockSpectra.ProfileCheck

/-! Checked batches of profile certificates. Only the conclusions, consisting
of a pair of rows and an exact label, are needed at lookup time. -/
namespace ClockSpectra.Profile

abbrev Answers := List (Pair × Label)
def Correct (d : Nat) (a : Answers) : Prop :=
  ∀ x ∈ a, Resolved x.1 x.2 d

theorem Correct.append {d : Nat} {a b : Answers} (ha : Correct d a) (hb : Correct d b) :
    Correct d (a ++ b) := by
  intro x h
  exact (List.mem_append.mp h).elim (ha x) (hb x)

def collect (ts : List Answers) := ts.flatten

theorem collect_correct {d : Nat} {ts : List Answers} (h : ∀ a ∈ ts, Correct d a) :
    Correct d (collect ts) := by
  intro x hx
  obtain ⟨a,ha,hx'⟩ := List.mem_flatten.mp hx
  exact h _ ha x hx'

abbrev Batch := List (Pair × Label × Graph)
def Batch.project (b : Batch) : Answers := b.map fun p => (p.1,p.2.1)
def Batch.check (b : Batch) (d : Nat) (G : Orbit) :=
  b.all fun p => verify p.1 p.2.1 d p.2.2 G

theorem Batch.sound (b : Batch) (d : Nat) (G : Orbit) (h : b.check d G = true) :
    Correct d b.project := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact verify_sound (List.all_eq_true.mp h _ hp)

def lookup (a : Answers) (g : Pair) : Option Label :=
  (a.find? fun x => decide (x.1 = g)).map Prod.snd

theorem lookup_sound {a : Answers} {g : Pair} {d : Nat} {c : Label}
    (h : Correct d a) (e : lookup a g = some c) : Resolved g c d := by
  obtain ⟨⟨i,j⟩,he,eq⟩ := Option.map_eq_some_iff.mp e
  have hi := List.find?_some he
  change decide (i = g) = true at hi
  replace hi := of_decide_eq_true hi
  subst i
  subst c
  exact h _ (List.mem_of_find?_eq_some he)

end ClockSpectra.Profile
