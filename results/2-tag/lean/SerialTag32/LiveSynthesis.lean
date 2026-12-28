import SerialTag32.LiveWire

/-! The space cost of a map includes its adapters and all traversals
of the paired ring. The lookup table resides only in the fixed clock. -/
namespace SerialTag32.Live
open Control Space Ring Raw FiniteControl
open Paired (blanks blank_length)
variable {B : Nat}

theorem prepare (xs : Bits) {fr : Banks} (hf : high fr) (hw : Width xs.length)
    (even : sign xs.length = false) (cap : dataSize fr+4*xs.length+5 ≤ B) :
    Peak (2^128*B) (Raw.prepare xs.length) (put fr (padded xs) false) := by
  let n := xs.length
  have sz : Size (wire xs [] (blanks n)) := by
    obtain ⟨j,e⟩ := hw
    exact ⟨2+j,by simp [wire,n,Nat.pow_add,e];omega⟩
  have a := Raw.up xs [] (blanks n) hf sz
  have t := up (B:=B) xs [] (blanks n) hf sz (by simp [wire,n];omega)
  have e : wire xs [] (blanks n) = padded xs := by
    simp only [wire,padded,show duplicate [] = [] by rfl,List.append_nil,List.append_assoc,
      ← zeros_add,n,show 2*xs.length+xs.length=3*xs.length by omega]
  rw [e,List.length_nil,blank_length] at t
  rw [Raw.prepare]
  apply Peak.append t
  rw [e,List.length_nil,blank_length,List.nil_append,even_flip xs even,
    List.append_assoc] at a
  rw [a]
  have b := skip (B:=B) (duplicate xs) (blanks n ++ blanks n) false
    (high_flip hf (foldX false xs)) (size_of sz (by simp [wire,n];omega))
    (by simp [n];omega)
  rw [Paired.dupLen] at b
  exact b

theorem lower (n : Nat) (xs : Bits) (len : xs.length = n) (pos : 0 < n)
    {fr : Banks} (hf : high fr) (hw : Width n) (cap : dataSize fr+4*n+5 ≤ B) :
    Peak (2^128*B) (lowerBits n 0 (n-1)) (Paired.put fr (xs ++ blanks n) false) := by
  have sz : Size (paired xs [] (blanks (n-1))) := by
    obtain ⟨j,e⟩ := hw
    exact ⟨2+j,by simp [paired,len,Nat.pow_add];omega⟩
  have t := down (B:=B) xs [] (blanks (n-1)) hf sz (by simp [paired,len];omega)
  have e : paired xs [] (blanks (n-1)) = duplicate (xs ++ blanks n) := by
    simp only [paired,List.append_nil,Paired.dupApp,zero_pairs,List.append_assoc,
      ←zeros_add,len,show n+1+(n-1) = 2*n by omega]
  rw [e,len,List.length_nil,blank_length] at t
  exact t

theorem map {fr : Banks} (hf : high fr) (n d : Nat) (hw : Width n)
    (lo : 1<n) (F : Bits → Bits) (xs : Bits) (len : xs.length=n) (out : (F xs).length=n)
    (hd : d ≤ n) (sh : Burst.Short d xs) (cap : dataSize fr+4*n+5 ≤ B) :
    Peak (2^128*B) (Burst.synthesize n d F) (put fr (padded xs) false) := by
  have sz : Size xs := by rw [← len] at hw;exact hw
  have even := Raw.parity sz (by omega)
  have t := prepare xs hf sz even (B:=B) (by rw [len];exact cap)
  have a := prepare_spec xs hf sz even
  rw [len] at t a
  rw [Burst.synthesize]
  apply Peak.append t
  rw [a]
  have g := high_flip hf (foldX false xs)
  have h := ready hw (blanks n ++ xs) (by simp [len];omega)
  apply Peak.append (rom_peak n d F xs len out hd (by omega) sh g h (by simp [len];omega))
  rw [Burst.rom_spec n d F xs len out hd (by omega) sh g h]
  exact lower n _ out (by omega) g hw (by simp;omega)

end SerialTag32.Live
