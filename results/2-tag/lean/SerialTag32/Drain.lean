import SerialTag32.Markers

/-! Complete traversals of the shorter ring while the memory rings have
different lengths. A transfer step includes the mask-level exchange law. -/
namespace SerialTag32
namespace Shrink
open Memory Ring Control

def PortLaw (a b r : Bool) (u w : Bits) : Prop :=
  ∀ t k acc v, Size (r::false::false::v) →
    let x := capture k a b r
    play exchange (pack (mem t k (a::u) (b::w)) (r::false::false::v) (registers acc)) =
      pack (mem (t ^^ (!x)) (k ^^ x) (u ++ [b ^^ r]) (w ++ [r]))
        (v ++ [false,x,x]) (registers false)

/-- A sequence of calls to the exchange port. Arguments are the two old
rings, sent and received streams, then the two new rings. The caller
replenishes the control positions between calls. -/
inductive Calls : Bits → Bits → Bits → Bits → Bits → Bits → Prop where
  | nil (u w : Bits) : Calls u w [] [] u w
  | cons {a b r : Bool} {u w send recv u' w' : Bits}
      (port : PortLaw a b r u w)
      (tail : Calls (u ++ [b ^^ r]) (w ++ [r]) send recv u' w') :
      Calls (a::u) (b::w) (r::send) ((a ^^ b)::recv) u' w'

theorem Calls.trans {u w s r u' w' s' r' u'' w'' : Bits}
    (first : Calls u w s r u' w') (second : Calls u' w' s' r' u'' w'') :
    Calls u w (s ++ s') (r ++ r') u'' w'' := by
  induction first with
  | nil => exact second
  | cons port _ ih => exact .cons port (ih second)

theorem traversal (u v send l r : Bits) (uv : u.length = v.length)
    (us : u.length = send.length) (hu : Size (u ++ l)) (hv : Size (v ++ r)) :
    Calls (u ++ l) (v ++ r) send (xorBits u v)
      (l ++ xorBits v send) (r ++ send) := by
  induction u generalizing v send l r with
  | nil =>
    cases v <;> cases send <;> simp_all [xorBits]
    exact .nil _ _
  | cons a u ih =>
    cases v with
    | nil => simp at uv
    | cons b v =>
      cases send with
      | nil => simp at us
      | cons x send =>
        rw [List.cons_append] at hu hv ⊢
        rw [List.cons_append]
        apply Calls.cons (a := a) (b := b) (r := x) (u := u ++ l) (w := v ++ r)
        · exact fun t k acc c sz => exchange_step t k a b x acc _ _ _ hu hv sz
        · have z := ih v send (l ++ [b ^^ x]) (r ++ [x]) (Nat.succ.inj uv)
            (Nat.succ.inj us) (by simpa [Size,Nat.add_assoc] using hu)
            (by simpa [Size,Nat.add_assoc] using hv)
          simp only [List.append_assoc, List.cons_append, List.nil_append] at z ⊢
          exact z

theorem whole (u v send r : Bits) (uv : u.length = v.length)
    (us : u.length = send.length) (hu : Size u) (hv : Size (v ++ r)) :
    Calls u (v ++ r) send (xorBits u v) (xorBits v send) (r ++ send) := by
  simpa using traversal u v send [] r uv us (by simpa using hu) hv

def preMark (j : Nat) := blank j ++ [false,true,false]
def initialA (j : Nat) := full (j+2) ++ [false]
def firstRead (j : Nat) := full j ++ [true,false,false]
def endByte (d : Bits) (c : Bool) := d ++ [true,c,false]
def retain (d : Bits) (c : Bool) := d ++ [false,c,false]
def invertedEnd (d : Bits) (c : Bool) := d ++ [true,c,true]
def lastSend (j : Nat) := blank j ++ [true,false,true]
def lastRead (d : Bits) (c : Bool) := d ++ [true,!c,true]

theorem traversal_one (j : Nat) :
    xorBits (initialA j) (preMark j) = firstRead j := by
  have h : initialA j = full j ++ [true,true,false] := by
    unfold initialA full
    rw [List.replicate_succ', List.replicate_succ' (n := j), List.append_assoc,
      List.append_assoc]
    rfl
  have eq : (full j).length = (blank j).length := by simp
  rw [h,preMark,xorBits,List.zipWith_append eq]
  rw [show List.zipWith (· ^^ ·) (full j) (blank j) = full j from
    (xor_zero _ j (full_length _)).1]
  rfl

theorem traversal_two (d : Bits) (c : Bool) (j : Nat) (len : d.length = j) :
    xorBits (preMark j) (invertedEnd d c) = lastRead d c ∧
    xorBits (invertedEnd d c) (lastSend j) = retain d c := by
  have eq : (blank j).length = d.length := by simp [len]
  rw [preMark, invertedEnd, lastSend, xorBits, xorBits, List.zipWith_append eq,
    List.zipWith_append eq.symm]
  rw [show List.zipWith (· ^^ ·) (blank j) d = d from (xor_zero d j len).2,
    show List.zipWith (· ^^ ·) d (blank j) = d from (xor_zero d j len).1]
  cases c <;> exact ⟨rfl,rfl⟩

theorem twice (j : Nat) (d : Bits) (c : Bool) (len : d.length = j)
    (sz : ∃ k : Nat, j+3 = 2^k) :
    Calls (initialA j) (preMark j ++ invertedEnd d c)
      (blank (j+3) ++ lastSend j) (firstRead j ++ lastRead d c)
      (retain d c) (blank (j+3) ++ lastSend j) := by
  have la : (initialA j).length = j+3 := by simp [initialA]
  have lp : (preMark j).length = j+3 := by simp [preMark]
  have ld : (invertedEnd d c).length = j+3 := by simp [invertedEnd,len]
  have ls : (lastSend j).length = j+3 := by simp [lastSend]
  have big : ∃ k : Nat, (j+3)+(j+3) = 2^k := by
    obtain ⟨k,hk⟩ := sz
    exact ⟨k+1, by rw [Nat.pow_succ,Nat.mul_two,hk]⟩
  have a := whole (initialA j) (preMark j) (blank (j+3)) (invertedEnd d c)
    (by omega) (by simp [la]) (by unfold Size; rw [la]; exact sz)
    (by unfold Size; rw [List.length_append,lp,ld]; exact big)
  rw [traversal_one, (xor_zero _ _ lp).1] at a
  have b := whole (preMark j) (invertedEnd d c) (lastSend j) (blank (j+3))
    (by omega) (by omega) (by unfold Size; rw [lp]; exact sz)
    (by unfold Size; rw [List.length_append,ld,blank_length]; exact big)
  rw [(traversal_two d c j len).1,(traversal_two d c j len).2] at b
  exact a.trans b

end Shrink
end SerialTag32
