import SerialTag32.BurstCycle

/-! The compact stack controller compiled with full-vector lookups.
This is the encoder used in the quantitative results below. -/
namespace SerialTag32
namespace Burst
open Stacks Refinement ByteMachine
open Paired (blanks blank_length)
variable {ι : Type} {M : Machine} {p : ι → Source.Instr ι}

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

theorem represents (M : Machine) (b : Config) (h : b.state.length = M.width) :
    Rep M b (startBanks M b) := by
  have l : (fields b).length = (control M).width := by simp [fields,ByteMachine.control,h]
  have e := room M
  refine ⟨_,⟨l,by rw [List.length_append,blank_length];omega,_,rfl⟩,?_,rfl⟩
  rw [← List.cons_append,Short,List.drop_append,List.drop_eq_nil_of_le (by simp [domain,l])]
  simp only [List.nil_append,List.length_cons,List.length_append,blank_length,domain,l]
  simp [blanks]
  omega

def exponent (M : Machine) := ((routine M).body.length+2).log2+1
def encode (M : Machine) (b : Config) : Word :=
  Loop.initial (routine M) (exponent M) (startBanks M b)

theorem correct {I : Frame ι → Config → Prop} (h : Simulates M p I)
    (s : Source.State ι) (b : Config) (len : b.state.length = M.width) (e : I (init s) b) :
    Correct p s (encode M b) :=
  lift (implements h) s _ ⟨b,e,represents M b len⟩ (valid M b) (exponent M)
    (Nat.le_of_lt Nat.lt_log2_self)


end Burst
namespace Compact
open Eco Source Stacks
variable {m : Nat}

def encode (p : Program (m+1)) (s : Source.State (Fin (m+1))) : Word :=
  Burst.encode (machine p) (entry (init s) false)

def input (p : Program (m+1)) (x y : Bits) := encode p (Source.start x y m)

theorem correct (p : Program (m+1)) (s : Source.State (Fin (m+1))) :
    Refinement.Correct p s (encode p s) :=
  Burst.correct (simulation p) s (entry (init s) false)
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


end Compact
end SerialTag32
