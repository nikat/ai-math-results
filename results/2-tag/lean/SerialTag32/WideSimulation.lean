import SerialTag32.WideScan

/-! The invariant is indexed by the current source state and the
physical banks. The number of slots is existential at every boundary.
The next boundary is reached without any budget assumption. -/
namespace SerialTag32
namespace Wide
open Source ByteMachine Loop Refinement
variable {m : Nat} {p : Program m} {s s' : Source.State (Fin m)} {bs : Banks}

def Boundary (p : Program m) (s : Source.State (Fin m)) (bs : Banks) :=
  ∃ n v xs t, Buffer n v ∧ Reads v xs ∧
    view s.pc xs = s ∧ Rep (device p) (Fifo.config n (entry p s.pc) v t false) bs

def Done (r : Routine) (bs : Banks) (u v : Bits) :=
  ∃ i, QuietFor r bs i ∧ check r (seeds r bs i) = true ∧
    ∀ data, (∀ d w, (d,w) ∈ output r (seeds r bs i) → unpack d data = w) →
      let ys := parse (Memory.readStream data)
      (stack false ys, stack true ys) = (u,v)

theorem proceed (h : Boundary p s bs) (go : Source.step p s = some s') :
    ∃ k, 0 < k ∧ QuietFor (routine (device p)) bs k ∧
      Boundary p s' (seeds (routine (device p)) bs k) := by
  obtain ⟨n,v,xs,t,hv,r,e,rep⟩ := h
  have sem := semantics p s.pc xs
  rw [e,go] at sem
  cases a : (execute p s.pc xs).2 with
  | none => rw [a] at sem;contradiction
  | some j =>
    rw [a,Option.map_some,Option.some.injEq] at sem
    have pc : s'.pc = j := by rw [← sem];rfl
    obtain ⟨z,hz,rz,tr⟩ := continue_step p s.pc j xs v hv r t a
    obtain ⟨q,g⟩ := ByteMachine.trace tr rep
    refine ⟨_,by omega,q,2*n,z,_,!t,hz,rz,?_,?_⟩
    · rw [pc,view_thin,sem]
    · rw [pc]; exact g

theorem end_report (h : Boundary p s bs) (stop : Source.step p s = none) :
    Done (routine (device p)) bs s.left s.right := by
  obtain ⟨n,v,xs,t,hv,r,e,rep⟩ := h
  have sem := semantics p s.pc xs
  rw [e,stop] at sem
  have a : (execute p s.pc xs).2 = none := by simpa using sem
  obtain ⟨b,f,tr,st,eq,hu,hw⟩ := final_step p s.pc xs v hv r t a
  obtain ⟨q,g⟩ := ByteMachine.trace tr rep
  obtain ⟨yes,ans,_⟩ := ByteMachine.cycle g st
  obtain ⟨tail,out⟩ := ans rfl
  refine ⟨_,q,yes,?_⟩
  intro data readout
  rw [out] at readout
  have empty := halt_read p s.pc xs (by rw [e,stop])
  rw [empty] at eq
  have left : stack false xs = s.left := congrArg Source.State.left e
  have right : stack true xs = s.right := congrArg Source.State.right e
  unfold frontOf at readout
  simp only [Memory.readStream_spec hu hw readout,eq,parse_slots,stack,left,right]

theorem finite {u v : Bits} (halted : Halts p s u v) (h : Boundary p s bs) :
    Done (routine (device p)) bs u v := by
  induction halted generalizing bs with
  | halt s e => exact end_report h e
  | more go _ ih =>
    obtain ⟨k,_,q,b⟩ := proceed h go
    obtain ⟨i,z,test,out⟩ := ih b
    exact ⟨k+i,chain q z,by rw [combine];exact test,by rw [combine];exact out⟩

theorem infinite (tr : Nat → Source.State (Fin m))
    (go : ∀ j, Source.step p (tr j) = some (tr (j+1))) (i : Nat)
    (j : Nat) (h : Boundary p (tr j) bs) :
    check (routine (device p)) (seeds (routine (device p)) bs i) = false := by
  induction i using Nat.strongRecOn generalizing bs j with
  | ind i ih =>
    obtain ⟨k,pos,q,b⟩ := proceed h (go j)
    by_cases hi : i < k
    · exact q _ hi
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
    rw [hl,combine]
    exact ih l (by omega) (j+1) b

end Wide
end SerialTag32
