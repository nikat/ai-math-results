import Geometry
namespace Grundy
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {L c d : Int} {x : Axis}

-- A forbidden interval is specified by its first integer and cardinality.
def misses (c : Int) (p : Int × Nat) := c < p.1 ∨ p.1 + p.2 ≤ c

-- Compress away the first forbidden interval, preserving the widths of
-- the remaining ones. Reinsert that interval after finding the cut.
theorem find_cut (n : Int) (xs : List (Int × Nat)) :
    ∃ c, n ≤ c ∧ c ≤ n + (xs.map Prod.snd).sum ∧ ∀ p ∈ xs, misses c p := by
  cases xs with
  | nil => exact ⟨n,by simp⟩
  | cons a xs =>
    let f : Int × Nat → Int × Nat := fun p =>
      (min p.1 (max a.1 (p.1 - a.2)), p.2)
    obtain ⟨k,hk,ht,good⟩ := find_cut n (xs.map f)
    have same : ((xs.map f).map Prod.snd) = xs.map Prod.snd := by
      rw [List.map_map]; rfl
    rw [same] at ht
    let c := if k < a.1 then k else k + (a.2 : Int)
    refine ⟨c,by unfold c; split <;> omega,?_,?_⟩
    · simp only [List.map_cons,List.sum_cons,Int.natCast_add]
      unfold c; split <;> omega
    · intro p h
      rcases List.mem_cons.mp h with eq|mem
      · subst p; unfold misses c; split <;> omega
      · have g := good (f p) (List.mem_map.mpr ⟨p,mem,rfl⟩)
        simp only [misses,f] at g
        unfold misses c
        split <;> omega
termination_by xs.length
decreasing_by simp

-- Two offset marks exclude eight candidates each. The residues also
-- need room for a predecessor, so each excludes nine.
theorem reserve_window (hL : L ≥ 45) (x y : Axis) :
    ∃ d : Int, 0 ≤ d ∧ d+10 ≤ L ∧ x.gap d 9 ∧ y.gap d 9 ∧
      sep d 10 x.t ∧ sep d 10 y.t := by
  obtain ⟨d,lo,hi,g⟩ := find_cut 0 [(x.a-8,8),(y.a-8,8),(x.t-9,9),(y.t-9,9)]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at hi
  simp [List.forall_mem_cons,misses] at g
  exact ⟨d,lo,by omega,by unfold Axis.gap sep; omega,by unfold Axis.gap sep; omega,
    by unfold sep; omega,by unfold sep; omega⟩

theorem Axis.same_drop (gc : x.gap c 9) (gd : x.gap d 9)
    (near : ¬(c+2 ≤ d ∨ d+2 ≤ c)) : x.drop c = x.drop d := by
  unfold gap sep at gc gd
  simp only [drop,dn,mk.injEq,true_and,and_true]
  constructor <;> omega

theorem Axis.two_drops (gc : x.gap c 9) (gd : x.gap d 9) (far : c+2 ≤ d ∨ d+2 ≤ c) :
    (x.drop c).gap (dn c d) 9 ∧ (x.drop d).gap (dn d c) 9 ∧
    (x.drop c).drop (dn c d) = (x.drop d).drop (dn d c) := by
  have mark (z : Int) (a : sep c 9 z) (b : sep d 9 z) :
      sep (dn c d) 9 (dn c z) ∧ sep (dn d c) 9 (dn d z) ∧
      dn (dn c d) (dn c z) = dn (dn d c) (dn d z) := by
    -- Preserve the displacement caused by one cut on either side of the other.
    have side (k s t : Int) (h : (z ≤ k ∧ t ≤ s) ∨ (k+9 ≤ z ∧ s+9 ≤ t)) :
        sep s 9 t ∧ dn s t - t = dn k z - z := by
      unfold sep dn
      rcases h with h|h <;> omega
    unfold sep at a b
    obtain ⟨u,e⟩ := side d (dn c d) (dn c z) (by unfold dn; omega)
    obtain ⟨v,f⟩ := side c (dn d c) (dn d z) (by unfold dn; omega)
    exact ⟨u,v,by omega⟩
  obtain ⟨a,b,e⟩ := mark _ gc.1 gd.1
  obtain ⟨a',b',e'⟩ := mark _ gc.2 gd.2
  exact ⟨⟨a,a'⟩,⟨b,b'⟩, by simp only [drop,e,e']⟩
end Grundy
