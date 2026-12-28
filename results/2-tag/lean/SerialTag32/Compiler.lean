import SerialTag32.ByteMachine
import SerialTag32.Refinement

/-! From a simulation by an ideal byte controller to the raw tag-table
theorem. The remaining input to this reduction is a stack controller
and its local proof. There is no bounded-run hypothesis here. -/
namespace SerialTag32
namespace ByteMachine
open Memory Stacks Refinement
open Paired (blanks blank_length)
variable {ι : Type} {M : Machine} {p : ι → Source.Instr ι}

theorem grow (t : Bool) (u w : Bits) (hs : Ring.Size (u ++ [false])) :
    Change .grow t false (u ++ [false]) w (Growth.growA (u ++ [false])) (Growth.growB w) := by
  refine ⟨mem_high _ _ _ _,mem_high _ _ _ _,rfl,rfl,rfl,?_⟩
  intro v hv
  cases t <;> exact Growth.grow _ _ _ v hs hv

open Shrink in
theorem filterLeft (j : Nat) (d : Bits) (c t : Bool)
    (h : Capacity.zeros (Ring.encode (preMark j ++ endByte d c)) = j+3) :
    let old := preMark j ++ endByte d c
    Change .filterA t false old old (initialA j) (preMark j ++ invertedEnd d c) := by
  refine ⟨mem_high _ _ _ _,mem_high _ _ _ _,rfl,rfl,rfl,?_⟩
  intro v hv
  cases t <;> exact filter_start j d c _ v h hv

open Shrink in
theorem filterRight (j : Nat) (d : Bits) (c t : Bool)
    (h : Capacity.zeros (Ring.encode (blank (j+3) ++ lastSend j)) = j+3) :
    Change .filterB t false (retain d c) (blank (j+3) ++ lastSend j)
      (retain d c) (blank (j+3)) := by
  refine ⟨mem_high _ _ _ _,mem_high _ _ _ _,rfl,rfl,rfl,?_⟩
  intro v hv
  cases t <;> exact filter_finish j d c _ v h hv

inductive Trace (M : Machine) : Nat → Config → Config → Prop where
  | here (b : Config) : Trace M 0 b b
  | more {b b' b'' : Config} {i : Nat} (step : Edge M b false b')
      (tail : Trace M i b' b'') : Trace M (i+1) b b''

theorem trace {n : Nat} {b c : Config} (tr : Trace M n b c)
    {bs : Banks} (r : Rep M b bs) :
    QuietFor (routine M) bs n ∧ Rep M c (Loop.seeds (routine M) bs n) := by
  induction tr generalizing bs with
  | here => exact ⟨by intro i hi;omega,r⟩
  | @more b b' c i st _ ih =>
    have a := cycle r st
    obtain ⟨q,h⟩ := ih (a.2.2 rfl)
    rw [show i+1=1+i by omega,combine]
    exact ⟨chain (n := 1) (by intro j hj;rw [show j=0 by omega];exact a.1) q,h⟩

/-- These are local byte-level proof obligations. They mention neither
clock scheduling nor histories of the physical deletion system. -/
structure Simulates (M : Machine) (p : ι → Source.Instr ι)
    (I : Frame ι → Config → Prop) : Prop where
  progress : ∀ f b, well f → I f b → ∀ g, move p f = some g →
    ∃ n c, 0 < n ∧ Trace M n b c ∧ I g c
  halt : ∀ f b, well f → I f b → move p f = none →
    ∃ n c d, Trace M n b c ∧ Edge M c true d ∧
      frontOf d = Codec.banks d.t d.k f

def carries (M : Machine) (I : Frame ι → Config → Prop) (f : Frame ι) (bs : Banks) :=
  ∃ b, I f b ∧ Rep M b bs

theorem implements {I : Frame ι → Config → Prop} (h : Simulates M p I) :
    Implements p (routine M) (carries M I) := by
  constructor
  · rintro f bs wf ⟨b,i,r⟩ g go
    obtain ⟨n,c,pos,tr,ic⟩ := h.progress _ _ wf i _ go
    obtain ⟨q,z⟩ := trace tr r
    exact ⟨n,pos,q,c,ic,z⟩
  · rintro f bs wf ⟨b,i,r⟩ stop
    obtain ⟨n,c,d,tr,st,out⟩ := h.halt _ _ wf i stop
    obtain ⟨q,z⟩ := trace tr r
    obtain ⟨yes,ans,_⟩ := cycle z st
    obtain ⟨tail,eq⟩ := ans rfl
    rw [out] at eq
    exact ⟨n,q,yes,_,_,tail,eq⟩

def startBanks (M : Machine) (b : Config) :=
  let v := fields b
  Assembly.closed (frontOf b) (v ++ blanks (width M - (v.length+1)))

theorem represents (M : Machine) (b : Config) (h : b.state.length = M.width) :
    Rep M b (startBanks M b) := by
  have l : (fields b).length = (control M).width := by simp [fields,control,h]
  have e := room M
  exact ⟨_,⟨l,by rw [List.length_append,blank_length];omega,_,rfl⟩,rfl⟩

theorem valid (M : Machine) (b : Config) : Packet.Valid (startBanks M b) := by
  constructor
  · simp [startBanks,Assembly.closed,frontOf,mem,front,Raw.put,Control.pack,Control.flip,
      Control.registers,Fits]
  · intro d v h
    simp [startBanks,Assembly.closed,frontOf,mem,front,Raw.put,Control.pack,Control.flip,
      Control.registers] at h
    simp [Packet.addresses];omega

def exponent (M : Machine) := ((routine M).body.length+2).log2+1
def encode (M : Machine) (b : Config) : Word :=
  Loop.initial (routine M) (exponent M) (startBanks M b)

theorem correct {I : Frame ι → Config → Prop} (h : Simulates M p I)
    (s : Source.State ι) (b : Config) (len : b.state.length = M.width) (e : I (init s) b) :
    Correct p s (encode M b) :=
  lift (implements h) s _ ⟨b,e,represents M b len⟩ (valid M b) (exponent M)
    (Nat.le_of_lt Nat.lt_log2_self)

end ByteMachine
end SerialTag32
