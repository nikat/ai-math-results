import SerialTag32.BurstMap

/-! A sparse domain for the three parity-balanced physical maps.
The two real device calls and the unguarded test are unchanged. -/
namespace SerialTag32.Burst
open Control Ring FiniteControl Raw Device Assembly Loop
open Paired (Codeword blanks blank_length)

def synthesize (n d : Nat) (F : Bits → Bits) :=
  Raw.prepare n ++ (rom n d F ++ lowerBits n 0 (n-1))

theorem synthesize_spec {fr : Banks} (hf : high fr)
    (n d : Nat) (hw : Width n) (lo : 1 < n) (F : Bits → Bits) (xs : Bits)
    (len : xs.length = n) (out : (F xs).length = n) (hd : d ≤ n) (short : Short d xs) :
    play (synthesize n d F) (put fr (padded xs) false) =
      put (Control.flip (foldX false xs ^^ foldX false (F xs)) fr)
        (padded (F xs)) false := by
  have sz : Size xs := by rw [← len] at hw; exact hw
  have a := Raw.prepare_spec xs hf sz (Raw.parity sz (by omega))
  rw [len] at a
  have b := rom_spec n d F xs len out hd (by omega) short (high_flip hf (foldX false xs))
    (ready hw _ (by simp [len];omega))
  rw [synthesize,play_append,a,play_append,b,lower_spec n _ out (by omega)
    (high_flip hf _) hw,flip_twice]

theorem balanced {fr : Banks} (hf : high fr) (n d : Nat) (hw : Width n)
    (lo : 1 < n) (F : Bits → Bits) (xs : Bits)
    (len : xs.length = n) (out : (F xs).length = n) (hd : d ≤ n) (short : Short d xs)
    (e : foldX false xs = foldX false (F xs)) :
    play (synthesize n d F) (put fr (padded xs) false) =
      put fr (padded (F xs)) false := by
  rw [synthesize_spec hf n d hw lo F xs len out hd short,e,Bool.xor_self,flip_zero]

def preload (n d width : Nat) (F : Bits → Bits) (p : Codeword) :=
  synthesize n d F ++ invoke n width p

theorem preload_spec {n d width : Nat} {p : Codeword} {fr fr' : Banks} {x y : Bits}
    (hw : Width n) (lo : 1 < n) (h : Port p width fr x fr' y) (F : Bits → Bits)
    (xs zs : Bits) (len : xs.length = n) (out : F xs = x ++ zs)
    (len' : (x ++ zs).length = n) (hd : d ≤ n) (short : Short d xs) (e : foldX false xs = foldX false (x ++ zs)) :
    play (preload n d width F p) (put fr (padded xs) false) =
      put fr' (padded (y ++ zs)) false := by
  rw [preload,play_append,balanced h.start n d hw lo F xs len (by rw [out,len']) hd short
    (by rw [out,e]),out,run_port hw h zs len']


def core (n d : Nat) (L : Logic) :=
  Raw.skip (4*n-1) ++
  (preload n d 24 L.before (BytePort.program 8) ++
  (preload n d 16 L.between (Capacity.program Capacity.masks) ++
    synthesize n d L.after))

def compile (n d : Nat) (L : Logic) :=
  Test.routine (core n d L ++ (keep 10).masks)

/-- A local transaction. The caller supplies the byte and size requests
through the first and second maps. The intermediate data bits and final
test bit are internal to the compiled machine. -/
def Transaction (n d : Nat) (L : Logic) (fr : Banks) (xs : Bits)
    (fr' : Banks) (a : Bool) (ys : Bits) : Prop :=
  ∃ f x y z p q r,
    Port (BytePort.program 8) 24 fr x f y ∧
    Port (Capacity.program Capacity.masks) 16 f p fr' q ∧
    Short d (false::xs) ∧ Short d (y ++ z) ∧ Short d (q ++ r) ∧
    MapOK n L.before (false::xs) (x ++ z) ∧
    MapOK n L.between (y ++ z) (p ++ r) ∧
    MapOK n L.after (q ++ r) (a::ys)

theorem run {n d : Nat} (hd : d ≤ n) (hw : Width n) (lo : 1 < n) {L : Logic} {fr fr' : Banks}
    {xs ys : Bits} {a : Bool} (h : Transaction n d L fr xs fr' a ys) :
    play (core n d L) (closed fr xs) = put fr' (padded (a::ys)) false ∧
    high fr' ∧ ys.length+1 = n := by
  obtain ⟨f,x,y,z,p,q,r,first,second,h₁,h₂,h₃,⟨l,b,i,e⟩,⟨c,d,j,g⟩,⟨v,u,k,w⟩⟩ := h
  refine ⟨?_,second.finish,u⟩
  rw [core,play_append,enter first.start hw xs l,play_append,
    preload_spec hw lo first L.before _ _ l i b hd h₁ e,play_append,
    preload_spec hw lo second L.between _ _ c j d hd h₂ g,
    balanced second.finish n _ hw lo L.after (q ++ r) v (by rw [k,u]) hd h₃ (by rw [k,w]),k]

theorem period {n d : Nat} (hd : d ≤ n) (hw : Width n) (lo : 1 < n) {L : Logic} {fr fr' : Banks}
    {xs ys : Bits} {a : Bool} (h : Transaction n d L fr xs fr' a ys) :
    let p := compile n d L
    let b := closed fr xs
    check p b = a ∧
    (a = true → ∃ tail, output p b = fr' ++ tail) ∧
    (a = false → next p b = closed fr' ys) := by
  obtain ⟨eq,hf,len⟩ := run hd hw lo h
  let v := ys ++ blanks (3*(ys.length+1))
  have sz : Size (a :: v) := capacity n hw _ (by simp [v];omega)
  have t := Test.loaded a v sz hf false
  dsimp only [compile,Test.routine,check,next,output] at t ⊢
  rw [play_append,eq]
  exact ⟨t.1,t.2.1,fun ha => by subst a;exact t.2.2 rfl⟩


end SerialTag32.Burst
