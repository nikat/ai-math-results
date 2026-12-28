import SerialTag32.Scan

/-! An unconditional application with unbounded live payloads.
The same compiled controller transforms each input bit by a function
selected by stack. Neither the compiler nor the decoder applies it. -/
namespace SerialTag32
namespace SlotMap
open Source Stacks Scan
abbrev BitMap := Bool → Bool → Bool

def update (f : BitMap) (x : Option Token) : Option Token :=
  x.map (fun (s,b) => (s,f s b))

def change (f : BitMap) : Bits → Bits
  | [m,_,x,_,y,_,z,_] => Codec.byte m x y (if x == y then z else f x z)
  | w => w

def chunks (C : Nat) : Slots → List Bits
  | [] => [Codec.byte (decide (1 < C/4)) true true false, Codec.byte false false false true]
  | x::xs => Codec.slot (decide (xs.length + 2 < C/4)) x :: chunks C xs

theorem stream (C : Nat) (xs : Slots) :
    (chunks C xs).flatten = Codec.layout C xs := by
  induction xs <;> simp [chunks,Codec.layout, *]

theorem emit_slot (f : BitMap) (m : Bool) (x : Option Token) :
    change f (Codec.slot m x) = Codec.slot m (update f x) := by
  rcases x with _ | ⟨s,b⟩
  · rfl
  · cases s <;> rfl

theorem transform (f : BitMap) (C : Nat) (xs : Slots) :
    (chunks C xs).map (change f) = chunks C (xs.map (update f)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [chunks,emit_slot,ih]

theorem goodSlot (f : BitMap) (m : Bool) (x : Option Token) :
    Good (change f) (Codec.slot m x) := by
  have wellByte (v : Option Token) : Byte (Codec.slot m v) := by
    rcases v with _ | ⟨s,b⟩ <;> exact ⟨rfl,Fifo.byte _ _ _ _⟩
  refine ⟨wellByte _,?_,by rw [emit_slot];exact wellByte _⟩
  rcases x with _ | ⟨s,b⟩
  · simp [Codec.slot,Codec.byte,sentinel]
  · cases s <;> simp [Codec.slot,Codec.byte,sentinel]

theorem good (f : BitMap) (C : Nat) (xs : Slots) :
    ∀ v ∈ chunks C xs, Good (change f) v := by
  induction xs with
  | nil =>
    intro v h
    simp only [chunks,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;>
      exact ⟨⟨rfl,Fifo.byte _ _ _ _⟩,by simp [sentinel,Codec.byte],⟨rfl,Fifo.byte _ _ _ _⟩⟩
  | cons x xs ih =>
    intro v hv
    rw [chunks] at hv
    rcases List.mem_cons.mp hv with rfl|h
    · exact goodSlot f _ _
    · exact ih v h

theorem stacks (f : BitMap) (s : Bool) (xs : Slots) :
    stack s (xs.map (update f)) = (stack s xs).map (f s) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with _|⟨t,b⟩
    · exact ih
    · cases t <;> cases s <;> simp [stack,update] at ih ⊢ <;> exact ih

theorem order (f : BitMap) (xs : Slots) :
    Sorting.holes (xs.map (update f)) = Sorting.holes xs ∧
    Sorting.depth (xs.map (update f)) = Sorting.depth xs := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    rcases x with _ | ⟨s,b⟩ <;> simp [update,Sorting.holes,Sorting.depth,ih.1,ih.2]

def mapped (f : BitMap) (b : Frame Unit) : Frame Unit := {b with slots := b.slots.map (update f)}

theorem invariant (f : BitMap) (b : Frame Unit) (h : well b) : well (mapped f b) := by
  simpa only [well,mapped,Stacks.read,view,size,stacks,List.length_map,(order f b.slots).2] using h

theorem buffer (b : Frame Unit) (h : well b) :
    Fifo.Buffer (4*b.cap) (Codec.layout b.cap b.slots) := by
  obtain ⟨⟨⟨j,e⟩,_,hi⟩,len,_⟩ := h
  exact ⟨⟨2+j,by rw [e,Nat.pow_add]⟩,⟨2*b.cap-1,by omega⟩,
    by rw [Codec.layout_len,len];omega,Fifo.layout _ _⟩

def encodeFrame (f : BitMap) (b : Frame Unit) : Word :=
  ByteMachine.encode (machine (change f))
    (Fifo.config (4*b.cap) sentinel (Codec.layout b.cap b.slots) false false)

theorem process (f : BitMap) (b : Frame Unit) (h : well b) :
    Codec.Exact (encodeFrame f b) ((read b).left.map (f false)) ((read b).right.map (f true)) := by
  have sz := buffer b h
  rw [← stream] at sz
  obtain ⟨t,k,run⟩ := Scan.all _ (good f _ _) sz
  rw [transform,stream,stream] at run
  have out := Scan.report (M := machine (change f)) rfl (mapped f b) (invariant f b h) run rfl
  simpa only [encodeFrame,mapped,Stacks.read,view,stacks] using out

def encode (f : BitMap) (u v : Bits) := encodeFrame f (init ⟨(),u,v⟩)

theorem exact_map (f : BitMap) (u v : Bits) :
    Codec.Exact (encode f u v) (u.map (f false)) (v.map (f true)) := by
  obtain ⟨h,e⟩ := begin_ok (ι := Unit) ⟨(),u,v⟩
  have go := process f _ h
  rw [e] at go
  exact go

end SlotMap
end SerialTag32
