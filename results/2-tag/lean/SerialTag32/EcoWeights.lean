import SerialTag32.EcoDrain

/-! The raw 06 and 05 tails force the exact filter weights independently
of the data bits and alternating marks. -/
namespace SerialTag32.Eco
open Shrink Capacity Ring

def short (xs : Rows) := 8*xs.length+8
def pad (xs : Rows) := blank (8*xs.length)
def mask (xs : Rows) := pad xs ++ stop
def old (xs : Rows) := mask xs ++ (data xs ++ raw6)
def raw7 : Bits := [false,false,false,false,false,true,true,true]
def inv (xs : Rows) := data xs ++ raw7
def sent (xs : Rows) := blank (short xs) ++ (pad xs ++ raw5)
def startA (xs : Rows) := full (8*xs.length) ++ (full 7 ++ [false])

@[simp] theorem old_len (xs : Rows) : (old xs).length = 2*short xs := by
  simp only [old,mask,pad,short,List.length_append,blank_length,data_len,stop_ok.1,six_ok.1];omega

theorem woven (xs : Rows) :
    ∃ d : Bits, d.length = 4*xs.length ∧ weave d (blank (4*xs.length)) = data xs := by
  induction xs with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨d,l,e⟩ := ih
    have a : ∃ u : Bits, u.length=4 ∧ weave u (blank 4) = byte x := by
      rcases x with ⟨_ | (_ | ⟨s,b⟩),m⟩
      · exact ⟨[m,false,false,false],rfl,rfl⟩
      · exact ⟨[m,true,true,false],rfl,rfl⟩
      · exact ⟨[m,s,!s,b],rfl,rfl⟩
    obtain ⟨u,k,h⟩ := a
    refine ⟨u ++ d,by rw [List.length_append,l,k,List.length_cons];omega,?_⟩
    rw [List.length_cons,show 4*(xs.length+1)=4+4*xs.length by omega,← blank_add,
      weave_append _ _ _ _ k,h,e,data_cons]

theorem counts (xs : Rows) (sz : ∃ k : Nat, short xs = 2^k) :
    zeros (encode (old xs)) = short xs ∧ zeros (encode (sent xs)) = short xs := by
  let n := 2*xs.length+2
  have pos : 0 < n := by unfold n;omega
  have l : short xs = 4*n := by unfold short n;omega
  rw [l] at sz
  obtain ⟨d,len,eq⟩ := woven xs
  let v := d ++ [false,false,false,true]
  have h : v.length = 2*n := by unfold v n;rw [List.length_append,len];simp;omega
  have a : penult (2*n) = mask xs := by
    rw [penult_form (by omega),show 2*(2*n-1) = 8*xs.length+6 by unfold n;omega,← blank_add,
      List.append_assoc]
    rfl
  have b : payload n v = data xs ++ raw6 := by
    unfold payload v
    rw [penult_form pos,show 2*(n-1)=4*xs.length+2 by unfold n;omega,← blank_add,List.append_assoc,
      weave_append _ _ _ _ (len.trans (blank_length _).symm),eq]
    rfl
  have c := first_count pos h sz
  rw [prepared,a,b,← l] at c
  have f := second_count pos sz
  rw [drained,tail_form pos,show 4*n-3=8*xs.length+5 by unfold n;omega,← blank_add,
    List.append_assoc,← l] at f
  exact ⟨c,f⟩

theorem changes (xs : Rows) (sz : ∃ k : Nat, short xs = 2^k) (t : Bool) :
    ByteMachine.Change .filterA t false (old xs) (old xs) (startA xs) (mask xs ++ inv xs) ∧
    ByteMachine.Change .filterB t false (stream xs) (sent xs) (stream xs) (blank (short xs)) := by
  let j := 8*xs.length+5
  let d := data xs ++ blank 5
  have a : preMark j = mask xs := by
    unfold preMark j;rw [← blank_add,List.append_assoc];rfl
  have b : endByte d true = data xs ++ raw6 := by
    unfold endByte d;rw [List.append_assoc];rfl
  have c : invertedEnd d true = inv xs := by
    unfold invertedEnd d;rw [List.append_assoc];rfl
  have f : retain d true = stream xs := by
    unfold retain d;rw [List.append_assoc];rfl
  have e : lastSend j = pad xs ++ raw5 := by
    unfold lastSend j;rw [← blank_add,List.append_assoc];rfl
  have z : initialA j = startA xs := by
    rw [initialA,show j+2=8*xs.length+7 by unfold j;omega,
      show full (8*xs.length+7) = full (8*xs.length) ++ full 7 from
        List.replicate_append_replicate.symm,List.append_assoc];rfl
  have hh := counts xs sz
  have u := ByteMachine.filterLeft j d true t (by rw [a,b];exact hh.1)
  dsimp only at u
  have v := ByteMachine.filterRight j d true t (by rw [e];exact hh.2)
  rw [a,b,c,z] at u
  rw [f,e] at v
  exact ⟨u,v⟩

end SerialTag32.Eco
