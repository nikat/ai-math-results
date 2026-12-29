import ClockSpectra.TraceFourMarks

/-! Termination measure and the physically unbounded limiting case. -/
namespace ClockSpectra.Trace.Four.Stage
variable {P : Rules} {s : Stage P} {x y z : Bool}

def rangeSize (L : List Int) :=
  (L.flatMap fun i => L.map fun j => (i-j).natAbs).foldr Nat.max 0

theorem range_le {L : List Int} {n : Nat} :
    rangeSize L ≤ n ↔ ∀ i ∈ L, ∀ j ∈ L, (i-j).natAbs ≤ n := by
  have h (xs : List Nat) : xs.foldr Nat.max 0 ≤ n ↔ ∀ a ∈ xs, a ≤ n := by
    induction xs with
    | nil => simp
    | cons i xs ih => simp [Nat.max_le,ih]
  rw [rangeSize,h]
  constructor
  · intro hh i hi j hj
    exact hh _ (List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨j,hj,rfl⟩⟩)
  · intro hh a ha
    obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact hh _ hi _ hj

theorem twice (L : List Int) : rangeSize (L.map (2*·)) = 2*rangeSize L := by
  apply Nat.le_antisymm
  · apply range_le.mpr
    intro i hi j hj
    obtain ⟨i,hi',rfl⟩ := List.mem_map.mp hi
    obtain ⟨j,hj',rfl⟩ := List.mem_map.mp hj
    rw [←Int.mul_sub,Int.natAbs_mul]
    exact Nat.mul_le_mul_left 2 (range_le.mp (Nat.le_refl _) i hi' j hj')
  · have he : rangeSize L ≤ rangeSize (L.map (2*·))/2 := by
      apply range_le.mpr
      intro i hi j hj
      have hb := (range_le (L := L.map (2*·))).mp (Nat.le_refl _)
        _ (List.mem_map.mpr ⟨i,hi,rfl⟩) _ (List.mem_map.mpr ⟨j,hj,rfl⟩)
      rw [←Int.mul_sub,Int.natAbs_mul,show (2:Int).natAbs=2 by rfl] at hb
      omega
    omega

theorem translate (L : List Int) (t : Int) : rangeSize (L.map (·+t)) = rangeSize L := by
  apply Nat.le_antisymm
  · apply range_le.mpr
    intro i hi j hj
    obtain ⟨i,hi',rfl⟩ := List.mem_map.mp hi
    obtain ⟨j,hj',rfl⟩ := List.mem_map.mp hj
    rw [show i+t-(j+t)=i-j by omega]
    exact range_le.mp (Nat.le_refl _) i hi' j hj'
  · apply range_le.mpr
    intro i hi j hj
    have hb := (range_le (L := L.map (·+t))).mp (Nat.le_refl _)
      _ (List.mem_map.mpr ⟨i,hi,rfl⟩) _ (List.mem_map.mpr ⟨j,hj,rfl⟩)
    rwa [show i+t-(j+t)=i-j by omega] at hb

def span (s : Stage P) (z : Bool) := rangeSize (s.marks (s.r 1 z))

theorem halved (hs : s.q z = 4) (hy : s.Simple y) (h : (descend hs).q x = 4) :
    2*(descend hs).span x = s.span z := by
  have ht : s.Full x (s.r 1 z) := (descend_q hs x).symm.trans (h.trans hs.symm)
  have he := congrArg rangeSize (next_marks hs hy (s.noX (by decide) _) ht)
  rw [twice,translate] at he
  exact he

theorem again (hs : s.q z = 4) (hy : s.Simple y) (he : s.span z = 0) :
    ∃ x, (descend hs).q x = 4 ∧ (descend hs).span x = 0 := by
  let L := s.marks (s.r 1 z)
  obtain ⟨x,hx⟩ : ∃ x, ∀ d ∈ L, d%2 = ((x ^^ y).toNat : Int) := by
    by_cases h : ∃ i, i ∈ L
    · obtain ⟨i,hi⟩ := h
      obtain ⟨v,hv⟩ : ∃ v : Bool, (v.toNat : Int) = i%2 := by
        rw [Bool.exists_bool]; simp; omega
      refine ⟨v ^^ y,fun d hd => ?_⟩
      have hh := (range_le (L := L)).mp (Nat.le_of_eq he) _ hi _ hd
      rw [show i=d by omega] at hv
      simp [hv]
    · exact ⟨false,fun i hi => (h ⟨i,hi⟩).elim⟩
  have hf := full_of_parity hy (s.noX (i:=1) (by decide) z) hx
  have hq : (descend hs).q x = 4 := (descend_q hs x).trans (hf.trans hs)
  exact ⟨x,hq,by have := halved hs hy hq; omega⟩

def Limit (s : Stage P) (K : Nat) := ∀ xs, (run P (s.u 1) xs).length ≤ K

theorem next_bound {K : Nat} (hs : s.q z = 4) (hb : s.Limit K) :
    (descend hs).Limit K ∧ s.b ≤ K := by
  have he : (descend hs).Limit K := by
    intro xs
    have h := hb (z::xs)
    rw [run,s.section_eq] at h
    exact h
  have ht : weight s.u (s.r 1 z) ≤ K := he []
  have hh := s.size 1 z
  unfold q at hs
  rw [hs] at hh
  have hz : z.toNat ≤ 1 := by cases z <;> decide
  exact ⟨he,by omega⟩

theorem flat_unbounded (hs : s.q z = 4) (hy : s.Simple y) (he : s.span z = 0) :
    ¬ s.Odd := by
  rintro ⟨w,hw,ho⟩
  have bound (w : Word) (hb : Bounded P (w.flatMap s.u)) (hi : 1 ∈ w) :
      Bounded P (s.u 1) := by
    induction w with
    | nil => contradiction
    | cons i w ih =>
      rw [List.flatMap_cons,bounded_append] at hb
      rcases List.mem_cons.mp hi with rfl|hi
      · exact hb.1
      · exact ih hb.2 hi
  obtain ⟨K,hK⟩ := bound w hw.1 (List.count_pos_iff.mp (by omega))
  have lim : s.Limit K := hK
  have upper (n : Nat) : n*(s.a + 2*s.b) ≤ 3*K := by
    clear hK hw w ho bound
    induction n generalizing s y z with
    | zero => simp
    | succ n ih =>
      obtain ⟨x,hx,hx'⟩ := again hs hy he
      obtain ⟨hb,hl⟩ := next_bound hs lim
      have ha : s.a ≤ K := (next_bound hx hb).2
      rw [Nat.succ_mul]
      cases n with
      | zero => simp; omega
      | succ n =>
        have ht := ih hx (simple_next hs) hx' hb
        change (n+1)*(4*s.b+2*s.a) ≤ _ at ht
        rw [Nat.succ_mul,Nat.mul_add,Nat.mul_left_comm,Nat.mul_left_comm n 2] at ht
        rw [Nat.succ_mul,Nat.mul_add,Nat.mul_left_comm n 2]
        omega
  have hn : 1 ≤ s.a + 2*s.b := by have := s.pos; omega
  have := Nat.mul_le_mul_left (3*K+1) hn
  have := upper (3*K+1)
  omega

end ClockSpectra.Trace.Four.Stage

