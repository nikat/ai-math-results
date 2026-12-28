import SerialTag32.EcoResize

/-! Unconditional compilation of two-stack programs. The compact
controller may report at the check following a move into HALT, or
after a no-op pass when the initial instruction is HALT. -/
namespace SerialTag32.Eco
open Source Sorting Stacks ByteMachine
variable {m : Nat}

def entry (f : Frame (Fin (m+1))) (t : Bool) :=
  bank (4*f.cap) t (f.pc,.exec none false) (stream (rows f.cap f.slots))

def Boundary (p : Program (m+1)) (f : Frame (Fin (m+1))) (b : Config) :=
  (∃ t, b = entry f t) ∨
    (p f.pc = .halt ∧ ∃ t xs, Checked f.cap f.slots xs ∧ b = atCheck f.cap f.pc t xs)

theorem resume (p : Program (m+1)) (f : Frame (Fin (m+1))) (t : Bool) (xs : Rows)
    (wf : well f) (h : Checked f.cap f.slots xs) :
    Edge (machine p) (atCheck f.cap f.pc t xs) (halted (p f.pc)) (entry f t) := by
  have fit : Stacks.Fits f.cap (contents f.slots).length := by rw [stack_count];exact wf.1
  have a : vacancy xs = true := by
    cases e : vacancy xs with
    | false => have := (checkSize h).1.mp e;have := fit.2.2;omega
    | true => rfl
  have b : unmarked xs = true := by
    cases e : unmarked xs with
    | false => have := (checkSize h).2.mp e;have := fit.2.1;omega
    | true => rfl
  have c := placed_rows h.sorted h.len h.loadEq h.count
  rw [again wf] at c
  have r := (transfer p (f.pc,inspect xs) _ _ h.buf stop_ok stop_ok (halted (p f.pc))
    (f.pc,.exec none false) (by simp [tick,inspect,decideSize,a,b]) t).2
  subst xs
  exact r

theorem report (p : Program (m+1)) (f : Frame (Fin (m+1))) (t : Bool) (xs : Rows)
    (wf : well f) (h : Checked f.cap f.slots xs) (e : p f.pc = .halt) :
    Edge (machine p) (atCheck f.cap f.pc t xs) true (entry f t) ∧
      frontOf (entry f t) = Codec.banks (entry f t).t (entry f t).k f := by
  have a := resume p f t xs wf h
  rw [e] at a
  refine ⟨a,?_⟩
  unfold entry
  rw [layout]
  rfl

theorem simulation (p : Program (m+1)) : Simulates (machine p) p (Boundary p) := by
  constructor
  · intro f b wf h g go
    obtain ⟨t,rfl⟩ : ∃ t, b = entry f t := by
      rcases h with h | ⟨e,_⟩
      · exact h
      · simp [move,e,edit] at go
    obtain ⟨n,u,ys,pos,c,tr⟩ := afterMove p f g t wf go
    by_cases e : p g.pc = .halt
    · exact ⟨n,_,pos,tr,.inr ⟨e,u,ys,c,rfl⟩⟩
    · have a := resume p g u ys ((simulate p f wf).2 _ go) c
      have z : halted (p g.pc) = false := by cases q : p g.pc <;> first | rfl | contradiction
      rw [z] at a
      exact ⟨n+1,_,by omega,append_trace tr (.more a (.here _)),.inl ⟨u,rfl⟩⟩
  · intro f b wf h stop
    have e : p f.pc = .halt := by
      cases q : p f.pc <;> simp [move,q,edit] at stop ⊢
    rcases h with ⟨t,rfl⟩ | ⟨_,t,xs,c,rfl⟩
    · have run := execute p f t wf (frameBuffer wf)
      simp only [runEdit,e,edit,Option.getD_none] at run
      obtain ⟨xs,n,c,_,tr⟩ := run
      exact ⟨n,_,_,tr,report p f t xs wf c e⟩
    · exact ⟨0,_,_,.here _,report p f t xs wf c e⟩

def encode (p : Program (m+1)) (s : Source.State (Fin (m+1))) : Word :=
  ByteMachine.encode (machine p) (entry (init s) false)

def input (p : Program (m+1)) (x y : Bits) := encode p (Source.start x y m)

theorem correct (p : Program (m+1)) (s : Source.State (Fin (m+1))) :
    Refinement.Correct p s (encode p s) :=
  ByteMachine.correct (simulation p) s (entry (init s) false)
    (len (init s).pc (.exec none false)) (.inl ⟨false,rfl⟩)

/-- One word, no run budget, one correct report followed by natural
termination at E, or infinite silent execution. The table is fixed. -/
theorem universal :
    alphabet.length = 32 ∧ alphabet.Nodup ∧
    (∀ x : Letter, x ∈ alphabet ∧ (prod x).length ≤ 4) ∧
    (∀ m (p : Program (m+1)) (x y : Bits),
      (∀ u v, Halts p (Source.start x y m) u v → Codec.Exact (input p x y) u v) ∧
      (Infinite p (Source.start x y m) →
        Diverges (input p x y) ∧ ∀ i, Codec.decode (run i (input p x y)) = none)) :=
  ⟨tableSpec.1,tableSpec.2.1,tableSpec.2.2.1,fun _ p x y => correct p (Source.start x y _)⟩

end SerialTag32.Eco
