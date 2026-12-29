import ClockSpectra.Stages
import ClockSpectra.Pump

/-!
Critical weights for an irreducible triple. A path of length two through
three distinct vertices guarantees that one adjugate row sum is positive.
Connectivity then propagates strict positivity to all three coordinates.
-/
namespace ClockSpectra.WeightList
open Profile
abbrev Vector := Nat × Nat × Nat
def weights : List Vector := [(1,1,2),(1,2,2),(1,2,3),(1,2,4),(2,3,4)]

def atIndex (v : Vector) : Fin 3 → Nat
  | 0 => v.1
  | 1 => v.2.1
  | 2 => v.2.2

variable {P : Rules} {q : Letter → Nat}

theorem connectivity (P : Rules) : Pump.connected P = true ↔
    ∀ i j, i = j ∨ j ∈ P i ∨ ∃ k ∈ P i, j ∈ P k := by
  simp only [Pump.connected,List.all_eq_true,Bool.or_eq_true,List.any_eq_true,
    decide_eq_true_eq,Prune.mem_letters,true_implies,or_assoc]

theorem path (h : Pump.connected P = true) {i j k : Letter}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    j ∈ P i ∨ k ∈ P i ∧ j ∈ P k := by
  rcases (connectivity _).mp h i j with e|e|⟨l,hl,hl'⟩
  · contradiction
  · exact .inl e
  have exhaustive : ∀ a b c x : Letter, a ≠ b → a ≠ c → b ≠ c → x = a ∨ x = b ∨ x = c := by decide
  rcases exhaustive i j k l hij hik hjk with rfl|rfl|rfl
  · exact .inl hl'
  · exact .inl hl
  · exact .inr ⟨hl,hl'⟩

theorem some_positive (hc : Pump.connected P = true) : ∃ i, 0 < Prune.adjWeight P i := by
  have route {i j k : Letter} (h : j ∈ P i) (h' : k ∈ P j) :
      0 < Prune.entry P i j * (Prune.gap P k + Prune.entry P j k) :=
    Nat.mul_pos (List.count_pos_iff.mpr h) (Nat.add_pos_right _ (List.count_pos_iff.mpr h'))
  rcases path hc (i:=0) (j:=1) (k:=2) (by decide) (by decide) (by decide) with e|⟨e,f⟩
  · rcases path hc (i:=1) (j:=2) (k:=0) (by decide) (by decide) (by decide) with f|⟨f,g⟩
    · refine ⟨0,?_⟩
      have := route e f
      rw [Prune.adjWeight,Prune.rowWeight]; omega
    · refine ⟨1,?_⟩
      have := route f g
      rw [Prune.adjWeight,Prune.rowWeight]; omega
  · refine ⟨0,?_⟩
    have := route e f
    rw [Prune.adjWeight,Prune.rowWeight]; omega

structure System (P : Rules) (q : Letter → Nat) : Prop where
  pos : ∀ i, 0 < q i
  eqn : ∀ i, Prune.mass q (P i) = 2 * q i
  connected : Pump.connected P = true
  long : ∃ i, 2 < (P i).length

theorem system (h : Decision.Residual P) (hc : Pump.connected P = true) :
    System P (Prune.adjWeight P) := by
  have eq : ∀ i, Prune.mass (Prune.adjWeight P) (P i) = 2 * Prune.adjWeight P i :=
    Prune.critical_vector h.proper h.critical
  refine ⟨?_,eq,hc,h.long⟩
  intro i
  have prop {u v} (hu : v ∈ P u) (hv : 0 < Prune.adjWeight P v) : 0 < Prune.adjWeight P u := by
    have hle := Prune.mass_member hu (Prune.adjWeight P)
    rw [eq] at hle
    omega
  obtain ⟨j,hj⟩ := some_positive hc
  rcases (connectivity _).mp hc i j with rfl|e|⟨k,e,f⟩
  · exact hj
  · exact prop e hj
  · exact prop e (prop f hj)

theorem System.swap (h : System P q) (i j : Letter) :
    System (exchange P i j) (fun x => q (transpose i j x)) := by
  have mem (u v : Letter) (e : v ∈ P (transpose i j u)) :
      transpose i j v ∈ exchange P i j u := List.mem_map.mpr ⟨v,e,rfl⟩
  have transport (u v : Letter) (e : transpose i j v ∈ P (transpose i j u)) :
      v ∈ exchange P i j u := by simpa only [involution] using mem u _ e
  refine ⟨fun x => h.pos _,?_,(connectivity _).mpr ?_,?_⟩
  · intro x
    have mass_map (w : List Letter) :
        Prune.mass (fun y => q (transpose i j y)) (w.map (transpose i j)) = Prune.mass q w := by
      induction w with
      | nil => rfl
      | cons a w ih => simp [Prune.mass,involution,ih]
    rw [exchange,mass_map,h.eqn]
  · intro x y
    rcases (connectivity _).mp h.connected (transpose i j x) (transpose i j y) with e|e|⟨k,a,b⟩
    · left
      simpa only [involution] using congrArg (transpose i j) e
    · exact .inr (.inl (transport x y e))
    · exact .inr (.inr ⟨_,mem x k a,transport _ y (by simpa only [involution] using b)⟩)
  · obtain ⟨x,hx⟩ := h.long
    exact ⟨transpose i j x,by simpa [exchange,involution] using hx⟩

theorem System.sorted (h : System P q) :
    ∃ i j : Letter, ∃ r, System (NonErase.normalize P (i,j)) r ∧ r 0 ≤ r 1 ∧ r 1 ≤ r 2 := by
  rcases (show
      (q 0 ≤ q 1 ∧ q 1 ≤ q 2) ∨ (q 1 ≤ q 0 ∧ q 0 ≤ q 2) ∨
      (q 0 ≤ q 2 ∧ q 2 ≤ q 1) ∨ (q 2 ≤ q 0 ∧ q 0 ≤ q 1) ∨
      (q 2 ≤ q 1 ∧ q 1 ≤ q 0) ∨ (q 1 ≤ q 2 ∧ q 2 ≤ q 0) by omega)
      with e|e|e|e|e|e
  · exact ⟨2,1,_,(h.swap 2 2).swap 1 1,e⟩
  · exact ⟨2,0,_,(h.swap 2 2).swap 0 1,e⟩
  · exact ⟨1,1,_,(h.swap 1 2).swap 1 1,e⟩
  · exact ⟨1,0,_,(h.swap 1 2).swap 0 1,e⟩
  · exact ⟨0,1,_,(h.swap 0 2).swap 1 1,e⟩
  · exact ⟨0,0,_,(h.swap 0 2).swap 0 1,e⟩

end ClockSpectra.WeightList
