import SerialTag32.WideSimulation

/-! Unconditional exact universality for the numbered two-stack model.
The growing compiler uses one unconditional doubling per nonhalting
instruction. This theorem has no size bound and no size parameter. -/
namespace SerialTag32
namespace Wide
open Source ByteMachine
variable {m : Nat}

def slots (s : Source.State (Fin m)) :=
  let xs := Stacks.inputSlots s.left s.right
  List.replicate (Stacks.initCap xs.length - (xs.length+1)) none ++ xs

def count (s : Source.State (Fin m)) := (slots s).length+1

theorem init_view (s : Source.State (Fin m)) : view s.pc (thin (slots s)) = s := by
  have a := Stacks.input_read s.left s.right
  rw [view_thin]
  simp only [view,slots,Stacks.pad,a.1,a.2]

theorem power (s : Source.State (Fin m)) : ∃ i : Nat, count s = 2^i := by
  let xs := Stacks.inputSlots s.left s.right
  obtain ⟨⟨i,e⟩,_,hi⟩ := Stacks.initial_fits xs.length
  refine ⟨i,?_⟩
  change (List.replicate (Stacks.initCap xs.length - (xs.length+1)) none ++ xs).length+1 = _
  rw [List.length_append,List.length_replicate]
  omega

def initialData (s : Source.State (Fin m)) :=
  let data := encodeSlots (slots s)
  Ring.weave (List.replicate data.length false) data

theorem init_ready (s : Source.State (Fin m)) :
    Buffer (8*count s) (initialData s) ∧ Reads (initialData s) (thin (slots s)) := by
  let data := encodeSlots (slots s)
  have l : (List.replicate data.length false).length = data.length := List.length_replicate
  have e : (initialData s).length = 2*data.length :=
    (Ring.weave_length _ _ l).trans (by rw [l])
  have r := recover (xs := slots s) (v := initialData s) (Growth.odds_weave _ _ l) e
  obtain ⟨i,hi⟩ := power s
  exact ⟨⟨⟨3+i,by rw [hi,Nat.pow_add]⟩,⟨(slots s).length,rfl⟩,
    by rw [e];unfold data;rw [length_slots];rfl,safe_read r⟩,r⟩

def startConfig (p : Program m) (s : Source.State (Fin m)) :=
  Fifo.config (8*count s) (entry p s.pc) (initialData s) false false

def banks (p : Program m) (s : Source.State (Fin m)) := startBanks (device p) (startConfig p s)

theorem init_boundary (p : Program m) (s : Source.State (Fin m)) :
    Boundary p s (banks p s) := by
  obtain ⟨h,r⟩ := init_ready s
  exact ⟨_,_,_,false,h,r,init_view s,represents (device p) (startConfig p s) (entry_len p _)⟩

def encode (p : Program m) (s : Source.State (Fin m)) :=
  ByteMachine.encode (device p) (startConfig p s)

def Exact (w : Word) (u v : Bits) : Prop :=
  ∃ t stopAt, t < stopAt ∧
    (∀ i, decode (run i w) = if i = t then some (u,v) else none) ∧
    (∀ i < stopAt, SerialTag32.step (run i w) ≠ none) ∧ run stopAt w = [Letter.E]

theorem length_ok (M : Machine) :
    (routine M).body.length+2 ≤ 2^exponent M := Nat.le_of_lt Nat.lt_log2_self

theorem terminating (p : Program m) (s : Source.State (Fin m)) (u v : Bits)
    (h : Halts p s u v) : Exact (encode p s) u v := by
  obtain ⟨i,q,test,out⟩ := finite h (init_boundary p s)
  obtain ⟨data,t,stop,f,access⟩ := Loop.halt _ _ (length_ok (device p))
    (valid _ (startConfig p s)) i q test
  unfold encode ByteMachine.encode
  refine ⟨t,stop,f.later,?_,f.live,f.stop⟩
  intro j
  by_cases e : j = t
  · subst j
    simp only [decode,f.answer,Option.map_some,ite_true]
    exact congrArg some (out data access)
  · have a := mt (f.unique j).mp e
    simp only [Bool.not_eq_true] at a
    simp [decode,no_marker a,e]

theorem diverging (p : Program m) (s : Source.State (Fin m)) (h : Infinite p s) :
    Diverges (encode p s) ∧ ∀ i, decode (run i (encode p s)) = none := by
  obtain ⟨tr,base,go⟩ := h
  have b := init_boundary p s
  have first : Boundary p (tr 0) (banks p s) := by rw [base];exact b
  have d : Diverges (encode p s) :=
    Loop.forever _ _ (length_ok (device p)) (valid _ (startConfig p s))
      (fun i => infinite tr go i 0 first)
  exact ⟨d,fun i => by simp [decode,no_marker (d i).2]⟩

def input (p : Program (m+1)) (x y : Bits) : Word :=
  encode p (Source.start x y m)

/-- The table, the decoder and the encoder are fixed. There is a
single launch for every program and input. The compiler does not
take a space or time bound. -/
theorem universal :
    alphabet.length = 32 ∧ alphabet.Nodup ∧
    (∀ x : Letter, x ∈ alphabet ∧ (prod x).length ≤ 4) ∧
    (∀ m (p : Program (m+1)) (x y : Bits),
      (∀ u v, Halts p (Source.start x y m) u v → Exact (input p x y) u v) ∧
      (Infinite p (Source.start x y m) →
        Diverges (input p x y) ∧ ∀ i, decode (run i (input p x y)) = none)) :=
  ⟨tableSpec.1,tableSpec.2.1,tableSpec.2.2.1,
    fun _ p x y => ⟨terminating p (Source.start x y _),diverging p (Source.start x y _)⟩⟩

end Wide
end SerialTag32
