import ClockSpectra.Binary

/-! Counterexample to the same-stripe growth sentence of Recognition §4
and an exact finite-state certificate for its orbit. -/
namespace ClockSpectra.Binary.Correction

private abbrev A : Fin 2 := 0
private abbrev B : Fin 2 := 1

def exampleTable : Table (Fin 2)
  | 0 => [A]
  | 1 => [B,A,A,A,B,A]

private abbrev x := false
private abbrev y := true

def histories : List (List Bool) :=
  [[],[x],[y],[x,x],[x,y],[x,x,x],[x,x,y],[x,y,x],[x,y,y],
   [x,x,x,x],[x,x,x,y],[x,x,y,x],[x,x,y,y],[x,x,x,x,x],[x,x,x,x,y],
   [x,x,x,y,x],[x,x,x,y,y],[x,x,y,x,x],[x,x,y,x,y],[x,x,y,y,x],
   [x,x,x,x,x,y],[x,x,x,x,y,x],[x,x,x,y,x,x],[x,x,x,y,y,x],
   [x,x,y,x,y,x],[x,x,y,y,x,x]]

def orbit : List (List (Fin 2)) := histories.map (run exampleTable [B])

set_option maxHeartbeats 1600000 in
theorem closed : orbit.all (fun w => decide (w.length ≤ 20) &&
    orbit.contains (sweep exampleTable false w) &&
    orbit.contains (sweep exampleTable true w)) = true := by decide +kernel

private theorem visit (xs : List Bool) : run exampleTable [B] xs ∈ orbit := by
  have all (w) (h : w ∈ orbit) (xs) : run exampleTable w xs ∈ orbit := by
    induction xs generalizing w with
    | nil => exact h
    | cons z zs ih =>
      have hw := List.all_eq_true.mp closed w h
      simp only [Bool.and_eq_true,List.contains_iff_mem] at hw
      apply ih (sweep exampleTable z w)
      cases z
      · exact hw.1.2
      · exact hw.2
  exact all [B] (by decide) xs

set_option maxHeartbeats 1600000 in
theorem orbit_exact : orbit.length = 26 ∧ orbit.Nodup ∧
    ∀ w, w ∈ orbit ↔ ∃ xs, run exampleTable [B] xs = w := by
  refine ⟨rfl,by decide +kernel,fun w => ⟨fun hw => ?_,?_⟩⟩
  · obtain ⟨xs,_,e⟩ := List.mem_map.mp hw
    exact ⟨xs,e⟩
  · rintro ⟨xs,rfl⟩
    exact visit xs

theorem correction :
    (stripe false (exampleTable 1)).count 1 = 2 ∧
    (stripe true (exampleTable 1)).count 1 = 0 ∧
    (∀ xs, (run exampleTable [1] xs).length ≤ 20) ∧
    (∃ xs, (run exampleTable [1] xs).length = 20) ∧
    HasClass exampleTable .I := by
  refine ⟨by decide,by decide,fun xs => ?_,⟨[x,x,x,x,x,y],by decide⟩,?_⟩
  · have hw := List.all_eq_true.mp closed _ (visit xs)
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hw).1).1
  · exact binary_correct exampleTable

end ClockSpectra.Binary.Correction
