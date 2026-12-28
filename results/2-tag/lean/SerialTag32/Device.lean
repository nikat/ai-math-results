import SerialTag32.Synthesis
import SerialTag32.BytePort
import SerialTag32.Resize

/-! A common calling convention for both memory devices. A port consumes
a fixed number of positions. The following alignment restores position
zero and permits arbitrary logic between two different ports. -/
namespace SerialTag32
namespace BytePort
open Memory Shrink Ring Control

theorem uniform_batch {u w s d u' w' : Bits} (h : Calls u w s d u' w')
    (t k : Bool) :
    ∃ xs : Bits, xs.length = s.length ∧ recover k s xs = d ∧
      ∀ v, Size (send s ++ v) →
      play (program s.length) (pack (mem t k u w) (send s ++ v) (registers false)) =
        pack (mem (foldX t (xs.map (!·))) (foldX k xs) u' w')
          (v ++ received xs) (registers false) := by
  induction h generalizing t k with
  | nil => exact ⟨[],rfl,rfl,by simp [program,send,received,play,foldX]⟩
  | @cons a b r u w s d u' w' port _ ih =>
    let x := capture k a b r
    obtain ⟨xs,l,hr,g⟩ := ih (t ^^ (!x)) (k ^^ x)
    refine ⟨x::xs,by simp [l],?_,?_⟩
    · rw [recover,hr,(receive k a b r).1]
    intro v hv
    have e : Size (r::false::false::(send s ++ v)) := hv
    have len : Size (send s ++ (v ++ [false,x,x])) := by
      simpa [Size,Nat.add_assoc] using e
    specialize g _ len
    have go := port t k false _ e
    dsimp only at go
    rw [List.length_cons,program,play_append,send,List.cons_append,List.cons_append,
        List.cons_append,go,List.append_assoc,g]
    simp only [List.map_cons,foldX,received,List.append_assoc,List.cons_append,
        List.nil_append]

end BytePort
namespace Device
open Control Ring FiniteControl
open Raw (put sign padded skip)
open Paired (blanks blank_length Codeword)

structure Port (commands : Codeword) (width : Nat) (fr : Banks) (x : Bits)
    (fr' : Banks) (y : Bits) : Prop where
  start : high fr
  finish : high fr'
  input : x.length = width
  output : y.length = width
  even : sign width = false
  action : ∀ z, Size (x ++ z) →
    play commands (put fr (x ++ z) false) = put fr' (z ++ y) false

theorem byte {u w s d u' w' : Bits} (h : Shrink.Calls u w s d u' w')
    (hs : s.length = 8) (t k : Bool) :
    ∃ xs : Bits, xs.length = 8 ∧ BytePort.recover k s xs = d ∧
      Port (BytePort.program 8) 24 (Memory.mem t k u w) (BytePort.send s)
        (Memory.mem (t ^^ foldX false xs) (k ^^ foldX false xs) u' w') (BytePort.received xs) := by
  have hb := BytePort.uniform_batch h t k
  obtain ⟨xs,l,e,g⟩ := hb
  rw [hs] at l g
  have eq := BytePort.parity t false xs
  rw [l] at eq
  simp at eq
  have q : foldX t (xs.map (!·)) = (t ^^ foldX false xs) := by
    have c := congrArg (· ^^ foldX false xs) eq
    simpa only [Bool.xor_assoc,Bool.xor_self,Bool.xor_false] using c
  rw [q,fold_in xs k] at g
  exact ⟨xs,l,e,Memory.mem_high _ _ _ _,Memory.mem_high _ _ _ _,
    by rw [BytePort.send_len,hs], by rw [BytePort.rec_len,l],rfl,g⟩

theorem resize (mode : Capacity.Request) (t : Bool) (a b : Bits) :
    Port (Capacity.program Capacity.masks) 16 (Capacity.layout t a b) (Capacity.controls mode t)
      (Capacity.layout (Capacity.nextT mode t) (Capacity.effect mode true a)
        (Capacity.effect mode false b)) (List.replicate 16 true) :=
  ⟨Capacity.layout_high _ _ _,Capacity.layout_high _ _ _,rfl,rfl,rfl,Capacity.resize mode t a b⟩

def invoke (n width : Nat) (p : Codeword) := p ++ skip (4*n-width)

theorem capacity (n : Nat) (hw : Width n) (xs : Bits) (e : xs.length = 4*n) : Size xs := by
  obtain ⟨j,h⟩ := hw
  exact ⟨2+j,by rw [e,h,Nat.pow_add]⟩

theorem run_port {n width : Nat} {p : Codeword} {fr fr' : Banks} {x y : Bits}
    (hw : Width n) (h : Port p width fr x fr' y) (zs : Bits)
    (len : (x ++ zs).length = n) :
    play (invoke n width p) (put fr (padded (x ++ zs)) false) =
      put fr' (padded (y ++ zs)) false := by
  have eq : (y ++ zs).length = n := by simpa only [List.length_append,h.input,h.output] using len
  let v := zs ++ blanks (3*n)
  have l : v.length + width = 4*n := by
    simp only [v,List.length_append,blank_length]
    rw [List.length_append,h.input] at len
    omega
  have e : sign v.length = false := by
    have b := Raw.sign_even (2*n)
    rw [show 2*(2*n) = v.length + width by omega,Raw.sign_add,h.even,Bool.xor_false] at b
    exact b
  have a := h.action v (capacity n hw _ (by rw [List.length_append,h.input];omega))
  have b := Raw.skip_spec v y false h.finish
    (capacity n hw _ (by rw [List.length_append,h.output,l]))
  rw [e,flip_zero,show v.length = 4*n-width by omega] at b
  rw [invoke,play_append,padded,padded,len,eq,List.append_assoc,List.append_assoc,a,b]

def prepare (n width : Nat) (F : Bits → Bits) (p : Codeword) :=
  Raw.synthesize n F ++ invoke n width p

theorem prepare_spec {n width : Nat} {p : Codeword} {fr fr' : Banks} {x y : Bits}
    (hw : Width n) (lo : 1 < n) (h : Port p width fr x fr' y) (F : Bits → Bits)
    (xs zs : Bits) (len : xs.length = n) (out : F xs = x ++ zs)
    (len' : (x ++ zs).length = n) (e : foldX false xs = foldX false (x ++ zs)) :
    play (prepare n width F p) (put fr (padded xs) false) =
      put fr' (padded (y ++ zs)) false := by
  rw [prepare,play_append,Raw.balanced h.start n hw lo F xs len (by rw [out,len'])
    (by rw [out,e]),out,run_port hw h zs len']

end Device
end SerialTag32
