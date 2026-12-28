import SerialTag32.Adapters
import SerialTag32.FiniteControl

/-! Universal finite combinational synthesis for the single-bit interface.
The extra three quarters of the ring are cleared after every transformation.
No estimate on the size of this synthesis is claimed. -/
namespace SerialTag32
namespace Raw
open Control Ring FiniteControl
open Paired (blanks blank_length)

def padded (xs : Bits) := xs ++ blanks (3*xs.length)

theorem even_flip (xs : Bits) (e : sign xs.length = false) :
    foldX false (xs.map (!·)) = foldX false xs := by
  have h (ys : Bits) : foldX false (ys.map (!·)) = (foldX false ys ^^ sign ys.length) := by
    induction ys with
    | nil => rfl
    | cons a ys ih =>
      rw [List.map_cons,foldX,foldX,Bool.false_xor,Bool.false_xor,fold_in _ (!a),
        fold_in ys a,ih,List.length_cons,sign,Bool.not_xor,Bool.xor_not,Bool.xor_assoc]
  rw [h,e,Bool.xor_false]

theorem zero_pairs (n : Nat) : duplicate (blanks n) = blanks (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Paired.blank_next,Nat.mul_succ,Paired.blank_next,Paired.blank_next,← ih]
    rfl

def prepare (n : Nat) := liftBits n 0 n ++ skip (2*n)

theorem prepare_spec (xs : Bits) {fr : Banks} (hf : high fr) (hw : Width xs.length)
    (even : sign xs.length = false) :
    play (prepare xs.length) (put fr (padded xs) false) =
      Paired.put (Control.flip (foldX false xs) fr) (blanks xs.length ++ xs) false := by
  let n := xs.length
  have sz : Size (wire xs [] (blanks n)) := by
    obtain ⟨j,e⟩ := hw
    exact ⟨2+j,by simp [wire,n,Nat.pow_add,e];omega⟩
  have a := up xs [] (blanks n) hf sz
  have e : wire xs [] (blanks n) = padded xs := by
    simp only [wire,padded,show duplicate [] = [] by rfl,List.append_nil,List.append_assoc,
      ← zeros_add,n,show 2*xs.length+xs.length=3*xs.length by omega]
  have b := skip_spec (duplicate xs) (blanks n ++ blanks n) false
    (high_flip hf (foldX false xs)) (size_of sz (by simp [wire,n];omega))
  rw [Paired.dupLen,sign_even,flip_zero,← zeros_add,← Nat.two_mul] at b
  rw [e,blank_length,List.length_nil,List.nil_append,even_flip xs even,
    List.append_assoc] at a
  unfold Paired.put
  rw [prepare,play_append,a,Paired.dupApp,zero_pairs]
  simpa only [put,n,←zeros_add,←Nat.two_mul] using b

theorem lower_spec (n : Nat) (xs : Bits) (len : xs.length = n) (pos : 0 < n)
    {fr : Banks} (hf : high fr) (hw : Width n) :
    play (lowerBits n 0 (n-1)) (Paired.put fr (xs ++ blanks n) false) =
      put (Control.flip (foldX false xs) fr) (padded xs) false := by
  have sz : Size (paired xs [] (blanks (n-1))) := by
    obtain ⟨j,e⟩ := hw
    exact ⟨2+j,by simp [paired,len,Nat.pow_add];omega⟩
  have h := down xs [] (blanks (n-1)) hf sz
  have e : paired xs [] (blanks (n-1)) = duplicate (xs ++ blanks n) := by
    simp only [paired,List.append_nil,Paired.dupApp,zero_pairs,List.append_assoc,
      ←zeros_add,len,show n+1+(n-1) = 2*n by omega]
  have endEq : [false] ++ (blanks (n-1) ++ blanks (2*n)) = blanks (3*n) := by
    change blanks 1 ++ _ = _
    rw [← zeros_add,← zeros_add,show 1+(n-1+2*n)=3*n by omega]
  rw [e,len,blank_length,List.length_nil,List.nil_append,List.append_assoc,
    List.append_assoc,endEq] at h
  simpa only [padded,len,put,Paired.put] using h

def synthesize (n : Nat) (F : Bits → Bits) :=
  prepare n ++ (Paired.replace n F ++ lowerBits n 0 (n-1))

theorem synthesize_spec {fr : Banks} (hf : high fr)
    (n : Nat) (hw : Width n) (lo : 1 < n) (F : Bits → Bits) (xs : Bits)
    (len : xs.length = n) (out : (F xs).length = n) :
    play (synthesize n F) (put fr (padded xs) false) =
      put (Control.flip (foldX false xs ^^ foldX false (F xs)) fr)
        (padded (F xs)) false := by
  have sz : Size xs := by rw [← len] at hw; exact hw
  have a := prepare_spec xs hf sz (parity sz (by omega))
  rw [len] at a
  have b := Paired.replace_spec n F xs len out (high_flip hf (foldX false xs))
    (ready hw _ (by simp [len];omega))
  rw [synthesize,play_append,a,play_append,b,lower_spec n _ out (by omega)
    (high_flip hf _) hw,flip_twice]

theorem balanced {fr : Banks} (hf : high fr) (n : Nat) (hw : Width n)
    (lo : 1 < n) (F : Bits → Bits) (xs : Bits)
    (len : xs.length = n) (out : (F xs).length = n)
    (e : foldX false xs = foldX false (F xs)) :
    play (synthesize n F) (put fr (padded xs) false) =
      put fr (padded (F xs)) false := by
  rw [synthesize_spec hf n hw lo F xs len out,e,Bool.xor_self,flip_zero]

end Raw
end SerialTag32
