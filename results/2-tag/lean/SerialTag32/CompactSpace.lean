import SerialTag32.LiveFrame

/-! Uniform space for every raw 2-tag step. An instruction starts at
a physical word representing a source state. The first instruction also
covers initialization. The last covers reporting, erasure and padding
the run by the final singleton forever. -/
namespace SerialTag32.Compact
open Source Stacks Live Eco
variable {m : Nat} {p : Program (m+1)}
  {s t : Source.State (Fin (m+1))} {w : Word}

/-- The constant deliberately includes coarse bounds for every
internal prefix of both device calls. It is not a performance estimate. -/
def bound (m s : Nat) := 10^150 * (cost m + s)

def Represents (p : Program (m+1)) (s : Source.State (Fin (m+1))) (w : Word) :=
  w = Compact.encode p s ∨
    ∃ f, well f ∧ read f = s ∧ Mounted p f w

theorem estimate (p : Program (m+1)) (f : Frame (Fin (m+1))) (h : well f) :
    limit (machine p) (8*f.cap) ≤ bound m (size (read f)) := by
  have c := fixed p
  have pos : 0 < cost m := Nat.mul_pos (by omega) (by omega)
  have l := h.1.2.1
  let x := cost m + size (read f)
  let N := 8*f.cap
  have d : N+N+H p+9 ≤ 10^27*x := by unfold x N;omega
  have a : 4*peak (N+N+H p+9) ≤ 4*peak (10^27*x) :=
    Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ d)))
  have b : K p + 1 ≤ 10^27*x := by unfold x;omega
  change 512*(K p + 4*peak (N+N+H p+9) + 1) ≤ 10^150*x
  exact Nat.le_trans (Nat.mul_le_mul_left 512
    (show K p + 4*peak (N+N+H p+9) + 1 ≤ 10^27*x + 4*peak (10^27*x) by omega))
    (by unfold peak widen;omega)

theorem startup (h : Represents p s w) :
    ∃ f z, well f ∧ read f = s ∧ Through (bound m (size s)) w z ∧ Mounted p f z := by
  rcases h with rfl | ⟨f,wf,e,a⟩
  · let b := entry (init s) false
    have sz : b.state.length = (machine p).width := len (init s).pc (.exec none false)
    obtain ⟨z,⟨n,_,seg⟩,r⟩ := launch (machine p) b sz
    have ok := begin_ok s
    refine ⟨init s,z,ok.1,ok.2,⟨n,seg.mono ?_⟩,b,.inl ⟨false,rfl⟩,r⟩
    change 3*(Compact.encode p s).length ≤ _
    rw [exact_length,bound]
    have c := fixed p
    have pos : 0 < cost m := Nat.mul_pos (by omega) (by omega)
    have l := ok.1.1.2.1
    rw [ok.2] at l;omega
  · exact ⟨f,w,wf,e,⟨0,.zero _ _⟩,a⟩

theorem advance (h : Represents p s w) (e : Source.step p s = some t) :
    ∃ n, 0 < n ∧ Quiet n w (run n w) ∧ Represents p t (run n w) ∧
      ∀ i < n, (run i w).length ≤ bound m (size s) := by
  obtain ⟨f,z,wf,rfl,⟨l,init⟩,r⟩ := startup h
  obtain ⟨g,go,wg,eq⟩ := Refinement.next_frame wf e
  obtain ⟨v,⟨n,pos,seg⟩,out⟩ := progress wf r go
  have a := init.trans (seg.mono (estimate p f wf))
  refine ⟨l+n,by omega,?_,?_,a.bound⟩
  · rw [a.finish];exact a.toQuiet
  · rw [a.finish];exact .inr ⟨g,wg,eq,out⟩

theorem finish (h : Represents p s w) (e : Source.step p s = none) :
    ∀ i, (run i w).length ≤ bound m (size s) := by
  obtain ⟨f,z,wf,rfl,⟨l,init⟩,r⟩ := startup h
  have a := (simulate p f wf).1
  rw [e] at a
  have b := finalFrame wf r (by simpa using a)
  exact init.endAt (fun i => Nat.le_trans (b i) (estimate p f wf))

/-- The same relation applies to every program, every source state
and every input. Positive durations cover the entire orbit. -/
theorem working_space :
    (∀ m (p : Program (m+1)) (x y : Bits),
      Represents p (Source.start x y m) (Compact.input p x y)) ∧
    (∀ m (p : Program (m+1)) s w, Represents p s w →
      match Source.step p s with
      | none => ∀ i, (run i w).length ≤ bound m (size s)
      | some t => ∃ n, 0 < n ∧ Quiet n w (run n w) ∧ Represents p t (run n w) ∧
          ∀ i < n, (run i w).length ≤ bound m (size s)) := by
  refine ⟨fun _ _ _ _ => .inl rfl,?_⟩
  intro m p s w r
  cases e : Source.step p s with
  | none => exact finish r e
  | some t => exact advance r e

end SerialTag32.Compact
