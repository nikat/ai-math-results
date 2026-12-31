import MSSC.Conditional
import MSSC.Stitch

/-!
Deterministic ordered split cover with integer completion counts.
It tries at most the remaining number of coordinates at any one step
of selecting a permutation. The size bound counts selected orders, not
position trials or operations in the machine model.
-/
namespace MSSC.Covering

def slots (B : Shape) := List.range B.flatten.length

def score (B : Shape) (order : List Nat) (x : List Tint) : Nat :=
  mass (readOrder order x) (some B)

def accepts (B : Shape) (order : List Nat) (x : List Tint) : Bool :=
  score B order x == 1

def pickOrder (B : Shape) (xs : List (List Tint)) : List Nat :=
  selectOrder xs (slots B) (score B)

theorem order_word_perm {x : List Tint} {B : Shape} {p : List Nat}
    (hx : x.Perm B.flatten) (hp : (slots B).Perm p) :
    (readOrder p x).Perm B.flatten := by
  have h : (List.range x.length).Perm p := by rw [hx.length_eq]; exact hp
  exact (readOrder_perm h).symm.trans hx

theorem score_split (B : Shape) (x : List Tint) (hx : x.Perm B.flatten)
    (pre rem : List Nat) (hp : (slots B).Perm (pre++rem)) (hne : rem ≠ []) :
    (rem.map (fun a => score B (pre ++ [a]) x)).sum = score B pre x := by
  have split : (readOrder pre x ++ readOrder rem x).Perm B.flatten := by
    simpa only [readOrder,List.map_append] using order_word_perm hx hp
  have ne : readOrder rem x ≠ [] := by simpa [readOrder] using hne
  simpa only [score, readOrder, List.map_map, Function.comp_def, List.map_append,
    List.map_cons, List.map_nil] using mass_sum B _ _ split ne

theorem score_terminal {B : Shape} {x : List Tint} (hx : x.Perm B.flatten)
    {p : List Nat} (hp : (slots B).Perm p) :
    score B p x = (if accepts B p x then 1 else 0) ∧
    (accepts B p x = true ↔ Arranged B (readOrder p x)) := by
  unfold accepts score
  rcases mass_final B _ (order_word_perm hx hp) with ⟨n,h⟩|⟨n,h⟩ <;> simp [n,h]

theorem pickOrder_removes (B : Shape) (xs : List (List Tint))
    (ok : ∀ x ∈ xs, x.Perm B.flatten) :
    Removes xs (pickOrder B) (accepts B) (classCount B.flatten) (partCount B) := by
  apply selectOrder_removes xs (slots B) (score B)
  · intro x hx; exact score_split B x (ok x hx)
  · intro x _
    simp only [slots,List.length_range,score,readOrder,List.map_nil,mass,weight]
    rw [← classCount_mul]
    exact Nat.le_of_eq (by ac_rfl)
  · intro x hx p hp; exact (score_terminal (ok x hx) hp).1

theorem partCount_le (B : Shape) : partCount B ≤ classCount B.flatten := by
  let xs := [B.flatten]
  have sub : ∀ x ∈ xs, x.Perm B.flatten := by
    intro x hx; obtain rfl := List.mem_singleton.mp hx; exact .refl _
  have rate := pickOrder_removes B xs sub xs (fun _ h => h) (by simp [xs])
  have cap := Nat.le_trans rate (Nat.mul_le_mul_left _ (List.length_filter_le _ _))
  simpa [xs] using cap

def orderCap (B : Shape) : Nat :=
  let den := classCount B.flatten
  let num := partCount B
  ((den+num-1)/num) * (den.log2+1)

/-- One list entry per selected labelled order, independent of any input
values. The selection algorithm ranges over distinct words of the type. -/
def splitCover (B : Shape) : List (List Nat) :=
  coverWith (typeWords B.flatten) (pickOrder B) (accepts B) (classCount B.flatten) (partCount B)

theorem splitCover_spec (B : Shape) :
    (∀ x : List Tint, x.Perm B.flatten →
      ∃ p ∈ splitCover B, Arranged B (readOrder p x)) ∧
    (∀ p ∈ splitCover B, (slots B).Perm p) ∧
    (splitCover B).length ≤ orderCap B := by
  have rate := pickOrder_removes B (typeWords B.flatten) (fun _ hx => mem_typeWords.mp hx)
  obtain ⟨covers,sound,bound⟩ := coverWith_spec _ _ _ _ _ (partCount_pos B) (partCount_le B) rate
  have good : ∀ p ∈ splitCover B, (slots B).Perm p := by
    intro p hp
    obtain ⟨xs,_,_,rfl⟩ := sound p hp
    exact selectOrder_perm _ _ _
  refine ⟨?_,good,?_⟩
  · intro x hx
    obtain ⟨p,hp,hit⟩ := covers x (mem_typeWords.mpr hx)
    exact ⟨p,hp,(score_terminal hx (good p hp)).2.mp hit⟩
  · simpa only [splitCover,orderCap,← classCount_eq] using bound

end MSSC.Covering
