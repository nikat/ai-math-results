import SerialTag32.Device

/-! A periodic program built entirely from real selections. Each period
has two device calls with finite logic before, between and after them,
then the unguarded physical test. -/
namespace SerialTag32
namespace Assembly
open Control Ring FiniteControl Loop Device
open Raw (put padded)
open Paired (blanks blank_length Codeword)

structure Logic where
  before : Bits → Bits
  between : Bits → Bits
  after : Bits → Bits

def closed (fr : Banks) (xs : Bits) :=
  put (Control.flip true fr) ((padded (false::xs)).tail ++ [false]) false

theorem enter {fr : Banks} (hf : high fr) {n : Nat} (hw : Width n) (xs : Bits)
    (hx : xs.length+1 = n) :
    play (Raw.skip (4*n-1)) (closed fr xs) = put fr (padded (false::xs)) false := by
  let v := (padded (false::xs)).tail
  have len : v.length+1 = 4*n := by simp [v,padded];omega
  have odd : Raw.sign v.length = true := by
    have e := Raw.sign_even (2*n)
    rw [show 2*(2*n) = v.length+1 by omega,Raw.sign] at e
    simpa using e
  have z := Raw.skip_spec v [false] false (high_flip hf true)
    (capacity n hw _ (by simp [len]))
  rw [odd,flip_twice,Bool.xor_self,flip_zero,show v.length=4*n-1 by omega] at z
  exact z

def core (n : Nat) (L : Logic) :=
  Raw.skip (4*n-1) ++
  (Device.prepare n 24 L.before (BytePort.program 8) ++
  (Device.prepare n 16 L.between (Capacity.program Capacity.masks) ++
    Raw.synthesize n L.after))

def compile (n : Nat) (L : Logic) :=
  Test.routine (core n L ++ (keep 10).masks)

def MapOK (n : Nat) (F : Bits → Bits) (xs ys : Bits) :=
  xs.length = n ∧ ys.length = n ∧ F xs = ys ∧ foldX false xs = foldX false ys

/-- A local transaction. The caller supplies the byte and size requests
through the first and second maps. The intermediate data bits and final
test bit are internal to the compiled machine. -/
def Transaction (n : Nat) (L : Logic) (fr : Banks) (xs : Bits)
    (fr' : Banks) (a : Bool) (ys : Bits) : Prop :=
  ∃ f x y z p q r,
    Port (BytePort.program 8) 24 fr x f y ∧
    Port (Capacity.program Capacity.masks) 16 f p fr' q ∧
    MapOK n L.before (false::xs) (x ++ z) ∧
    MapOK n L.between (y ++ z) (p ++ r) ∧
    MapOK n L.after (q ++ r) (a::ys)

theorem run {n : Nat} (hw : Width n) (lo : 1 < n) {L : Logic} {fr fr' : Banks}
    {xs ys : Bits} {a : Bool} (h : Transaction n L fr xs fr' a ys) :
    play (core n L) (closed fr xs) = put fr' (padded (a::ys)) false ∧
    high fr' ∧ ys.length+1 = n := by
  obtain ⟨f,x,y,z,p,q,r,first,second,⟨l,b,i,e⟩,⟨c,d,j,g⟩,⟨v,u,k,w⟩⟩ := h
  refine ⟨?_,second.finish,u⟩
  rw [core,play_append,enter first.start hw xs l,play_append,
    prepare_spec hw lo first L.before _ _ l i b e,play_append,
    prepare_spec hw lo second L.between _ _ c j d g,
    Raw.balanced second.finish n hw lo L.after (q ++ r) v (by rw [k,u]) (by rw [k,w]),k]

theorem period {n : Nat} (hw : Width n) (lo : 1 < n) {L : Logic} {fr fr' : Banks}
    {xs ys : Bits} {a : Bool} (h : Transaction n L fr xs fr' a ys) :
    let p := compile n L
    let b := closed fr xs
    check p b = a ∧
    (a = true → ∃ tail, output p b = fr' ++ tail) ∧
    (a = false → next p b = closed fr' ys) := by
  obtain ⟨eq,hf,len⟩ := run hw lo h
  let v := ys ++ blanks (3*(ys.length+1))
  have sz : Size (a :: v) := capacity n hw _ (by simp [v];omega)
  have t := Test.loaded a v sz hf false
  dsimp only [compile,Test.routine,check,next,output] at t ⊢
  rw [play_append,eq]
  exact ⟨t.1,t.2.1,fun ha => by subst a;exact t.2.2 rfl⟩

end Assembly
end SerialTag32
