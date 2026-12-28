import SerialTag32.EcoWeights

/-! The two size-changing edges of the halving protocol. -/
namespace SerialTag32.Eco
open Shrink Ring Source ByteMachine
variable {m : Nat}

def pre (xs : Rows) := blank (2*short xs) ++ (mask xs ++ data xs)
def halfStream (xs : Rows) := stream xs ++ blank (short xs)

theorem firstFilter (p : Program (m+1)) (i : Fin (m+1)) (t : Bool)
    (xs : Rows) (sz : ∃ k : Nat, short xs = 2^k)
    (h : Wide.Buffer (2*short xs) (stop ++ pre xs)) :
    Edge (machine p) (bank (2*short xs) t (i,.sf) (stop ++ pre xs)) false
      (between i .drain t true (startA xs) (mask xs ++ inv xs)) := by
  have eq : Memory.stream (old xs) (old xs) = pre xs ++ raw6 := by
    have zero (v : Bits) : List.zipWith (· ^^ ·) v v = blank v.length := by
      induction v with
      | nil => rfl
      | cons a v ih => simp [blank,List.replicate_succ] at ih ⊢;exact ih
    rw [Memory.stream,zero,old_len,pre,List.append_assoc,List.append_assoc];rfl
  obtain ⟨u,v⟩ := Fifo.inverse _ _ _ _ (old_len xs) (old_len xs) eq
  have s := (Wide.exchange (machine p) (reg i .sf) _ _ h stop_ok
    (by rw [sends];exact six_ok)).2
  rw [sends,show outgoing .sf = raw6 by rfl,← u,← v] at s
  unfold Edge bank Fifo.config between
  dsimp only
  rw [sends]
  refine ⟨rfl,len _ _,_,_,_,s,?_⟩
  rw [reacts]
  rw [show (t ^^ (false ^^ sync false (outgoing .sf) stop)) = t by cases t <;> rfl]
  exact ⟨(changes xs sz t).1,rfl,rfl,by cases t <;> rfl,rfl⟩

theorem lastFilter (p : Program (m+1)) (i : Fin (m+1)) (t k : Bool)
    (xs : Rows) (sz : ∃ j : Nat, short xs = 2^j) :
    Edge (machine p) (between i .last t k (stop ++ data xs)
      (raw7 ++ (blank (short xs) ++ pad xs))) false
      (bank (short xs) t (i,.align filler) (halfStream xs)) := by
  have l : (stream xs).length = short xs := by rw [stream_len,short];omega
  have eq : Memory.stream (stream xs) (blank (short xs)) = halfStream xs :=
    congrArg (· ++ blank (short xs)) (xor_zero _ _ l).1
  obtain ⟨u,v⟩ := Fifo.inverse _ _ _ _ l (blank_length _) eq
  have big : ∃ j : Nat, 2*short xs = 2^j := by
    obtain ⟨j,e⟩ := sz;exact ⟨j+1,by rw [e,Nat.pow_succ,Nat.mul_comm]⟩
  have a : Size (stop ++ data xs) := by
    unfold Size;rw [List.length_append,stop_ok.1,data_len,
      show 8+8*xs.length=short xs by unfold short;omega];exact sz
  have b : Size (raw7 ++ (blank (short xs) ++ pad xs)) := by
    unfold Size
    rw [List.length_append,List.length_append,blank_length,pad,blank_length,
      show raw7.length=8 by rfl,show 8+(short xs+8*xs.length)=2*short xs by unfold short;omega]
    exact big
  have c := traversal stop raw7 raw5 _ _ rfl rfl a b
  rw [List.append_assoc (blank (short xs))] at c
  unfold Edge between bank Fifo.config
  dsimp only
  rw [sends,← u,← v]
  refine ⟨rfl,len _ _,raw5,stream xs,sent xs,c,?_⟩
  rw [reacts]
  have z : (t ^^ k ^^ (k ^^ sync k (outgoing .last) raw5)) = t := by
    cases t <;> cases k <;> rfl
  rw [z]
  exact ⟨(changes xs sz t).2,rfl,rfl,by cases t <;> rfl,rfl⟩

theorem filters (p : Program (m+1)) (i : Fin (m+1)) (t : Bool)
    (xs : Rows) (sz : ∃ k : Nat, short xs = 2^k)
    (h : Wide.Buffer (2*short xs) (stop ++ pre xs)) (detect : Sweep (pad xs) (data xs) .last) :
    Path p (bank (2*short xs) t (i,.sf) (stop ++ pre xs))
      (bank (short xs) t (i,.align filler) (halfStream xs)) := by
  have big : ∃ j : Nat, short xs+short xs = 2^j := by
    obtain ⟨j,e⟩ := sz;exact ⟨j+1,by rw [e,Nat.pow_succ,Nat.mul_two]⟩
  have a : (startA xs).length = short xs := by simp [startA,short]
  have b : (mask xs).length = short xs := by rw [mask,List.length_append,pad,blank_length,stop_ok.1];rfl
  have c : (inv xs).length = short xs := by rw [inv,List.length_append,data_len];rfl
  have h₁ : Sweep (startA xs) (mask xs) .drain := firstHalf _
  obtain ⟨k,r⟩ := h₁.run p i t true [] (inv xs)
    (by unfold Size;rw [List.append_nil,a];exact sz)
    (by unfold Size;rw [List.length_append,b,c];exact big)
  rw [List.append_nil,List.nil_append,b] at r
  obtain ⟨q,s⟩ := detect.run p i t k stop (raw7 ++ blank (short xs))
    (by unfold Size;rw [← mask,b];exact sz)
    (by unfold Size;rw [← List.append_assoc,← inv,List.length_append,c,blank_length];exact big)
  rw [data_len,List.append_assoc (raw7)] at s
  unfold inv at r
  rw [List.append_assoc (data xs)] at r
  exact (((Path.one (firstFilter p i t xs sz h)).trans r).trans s).trans
    (.one (lastFilter p i t q xs sz))

end SerialTag32.Eco
