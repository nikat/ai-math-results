import SerialTag32.CompactLength

/-! Literal 2-tag time inside a pass. An arbitrary prefix of one
clock tick consists of at most four partial or complete passes. -/
namespace SerialTag32.Live
open Letter

theorem rise (u : Word) (i : Nat) : (run i u).length ≤ u.length + 2*i := by
  induction i generalizing u with
  | zero => simp
  | succ i ih =>
    have h : (advance u).length ≤ u.length+2 := by
      match u with
      | [] | [_] => simp [advance,step]
      | x::y::v => have := (tableSpec.2.2.1 x).2;simp;omega
    rw [run];have := ih (advance u);omega

def Span (a : Nat) (u v : Word) := ∃ i, 0 < i ∧ i ≤ a*u.length ∧ Quiet i u v

theorem Span.trans {a b : Nat} {u v w : Word} (s : Span a u v) (r : Span b v w) :
    Span (a+b*(1+2*a)) u w := by
  obtain ⟨i,h,l,p⟩ := s
  obtain ⟨j,_,k,q⟩ := r
  have x := rise u i;rw [p.finish] at x
  have z : v.length ≤ (1+2*a)*u.length := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc];omega
  exact ⟨i+j,by omega,by rw [Nat.add_mul,Nat.mul_assoc];have := Nat.mul_le_mul_left b z;omega,p.trans q⟩

theorem Span.mono {a b : Nat} {u v : Word} (s : Span a u v) (h : a ≤ b) : Span b u v := by
  obtain ⟨i,t,l,p⟩ := s
  exact ⟨i,t,Nat.le_trans l (Nat.mul_le_mul_right _ h),p⟩

private theorem safe {x y : Letter} {u : Word} (hx : x ≠ L) :
    marker (x :: y :: u) = false := by
  cases x <;> simp_all [marker]


theorem pairPass (x y : Letter) (u : Word) (hx : x ≠ L) (hp : prod x ≠ [])
    (h : clean u) :
    Span 1 (x :: y :: u) (trim (parity false u) (prod x ++ scan false u)) :=
  ⟨_, Nat.zero_lt_succ _, by simp;omega, Quiet.cons (safe hx) (sweep u (prod x) h hp)⟩

theorem singlePass (x : Letter) (u : Word) (hu : u ≠ []) (hp : prod x ≠ [])
    (h : clean u) :
    Span 1 (x :: u) (trim (parity true u) (prod x ++ scan true u)) := by
  match u with
  | [] => contradiction
  | y :: t =>
    have hy := (h y (by simp)).2
    refine ⟨_, Nat.zero_lt_succ _, by simp;omega, Quiet.cons ?_ (sweep t (prod x) (clean_tail h) hp)⟩
    cases x <;> first | rfl | (cases y <;> first | rfl | contradiction)


theorem start (cs : List Cell) : Span 1 (input cs) (work false cs) := by
  have h := pairPass R X (seed cs) (by decide) (by decide) (seed_clean cs)
  rw [seed_even, seed_scan] at h
  exact h

theorem idle (cs : List Cell) (hz : clockEnd false cs = false) :
    Span 13 (work false cs) (work false (unmark (align false cs))) := by
  have h := pairPass R X (body cs) (by decide) (by decide) (body_clean cs)
  rw [body_parity, hz, body_scan] at h
  have j := pairPass R X _ (by decide) (by decide) (pairs_clean (align false cs))
  rw [pairs_even, pairs_scan] at j
  exact (h.trans j).trans (start _)

theorem report (cs : List Cell) (hz : clockEnd false cs = false) :
    Span 1 (work true cs) (frame (align false cs)) := by
  have h := pairPass T E (body cs) (by decide) (by decide) (body_clean cs)
  rw [body_parity, hz, body_scan] at h
  exact h

theorem startActive (cs : List Cell) (bit : Bool) (ha : clockEnd false cs = true) :
    Span 1 (work bit cs) (X :: pairs (align false cs)) := by
  cases bit
  · have h := pairPass R X (body cs) (by decide) (by decide) (body_clean cs)
    rw [body_parity, ha, body_scan] at h
    exact h
  · have h := pairPass T E (body cs) (by decide) (by decide) (body_clean cs)
    rw [body_parity, ha, body_scan] at h
    exact h

theorem finishActive (xs : List Item) (hne : xs ≠ []) :
    Span 13 (X :: pairs xs)
      (work (pulseEnd false xs) (update false (pulseEnd false xs) xs)) := by
  have hp : pairs xs ≠ [] := by
    intro hh
    have he := pairs_length xs
    rw [hh] at he
    apply hne
    apply List.length_eq_zero_iff.mp
    simp at he
    omega
  have first := singlePass X (pairs xs) hp (by decide) (pairs_clean xs)
  rw [pairs_even, readOdd] at first
  have second := pairPass D E _ (by decide) (by decide) (d_clean xs)
  rw [d_parity, d_scan] at second
  cases eq : pulseEnd false xs <;> rw [eq] at second
  · have third := pairPass R L _ (by decide) (by decide) (sides_clean false xs)
    rw [sides_even, sides_scan] at third
    exact (first.trans second).trans third
  · have third := singlePass L _ (sides_nonempty hne) (by decide) (sides_clean false xs)
    rw [sides_even, sides_scan] at third
    exact (first.trans second).trans third

theorem active (cs : List Cell) (h : Bool) (ha : clockEnd false cs = true) :
    let xs := align false cs
    let q := pulseEnd false xs
    Span 40 (work h cs) (work q (update false q xs)) := by
  have ne : align false cs ≠ [] := by
    intro he
    have hn := align_length false cs
    rw [he] at hn
    have : cs = [] := List.length_eq_zero_iff.mp hn.symm
    subst cs
    contradiction
  exact (startActive cs h ha).trans (finishActive _ ne)


theorem tick_some {s t : State} (e : s.tick = some t) :
    Span 40 s.raw t.raw := by
  unfold State.tick at e
  dsimp only at e
  by_cases ha : foldX false s.line.clock = true
  · simp only [ha, ite_true, Option.some.injEq] at e
    subst t
    have h := active s.line.cells s.flag (by rw [Line.clock_end, ha])
    dsimp only at h
    rw [Line.arrange, Line.total_bits, Line.fire_bits] at h
    exact h
  · have hz : foldX false s.line.clock = false := by simp [ha]
    have hf : s.flag = false := by
      cases hh : s.flag <;> simp_all
    simp [hz, hf] at e
    subst t
    have h := idle s.line.cells (by rw [Line.clock_end, hz])
    rw [Line.arrange, Line.unchanged] at h
    unfold State.raw
    rw [hf]
    exact h.mono (by decide)

theorem tick_none {s : State} (e : s.tick = none) :
    ∃ xs, Span 1 s.raw (frame xs) ∧ unmark xs = s.result := by
  have hz : foldX false s.line.clock = false := by
    cases hh : foldX false s.line.clock <;> simp_all [State.tick]
  have hf : s.flag = true := by
    simpa [State.tick, hz] using e
  have h := report s.line.cells (by rw [Line.clock_end, hz])
  rw [Line.arrange] at h
  refine ⟨_, ?_, Line.unchanged (s.line.shift false) false⟩
  unfold State.raw
  rw [hf]
  exact h


end SerialTag32.Live
