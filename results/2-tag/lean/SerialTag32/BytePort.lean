import SerialTag32.Drain

/-! A batch of consecutive exchanges using one fixed control word. The
buffers occupy three positions per sent bit. The two large ring lengths
can differ. The receive function uses only the old k and sent bits. -/
namespace SerialTag32
namespace BytePort
open Memory Shrink Ring Control

def send : Bits → Bits
  | [] => []
  | r::rs => r :: false :: false :: send rs

def received : Bits → Bits
  | [] => []
  | x::xs => false :: x :: x :: received xs

def recover : Bool → Bits → Bits → Bits
  | k, r::rs, x::xs => (x ^^ k ^^ r) :: recover (k ^^ x) rs xs
  | _, _, _ => []

def program : Nat → List Mask
  | 0 => []
  | n+1 => exchange ++ program n

@[simp] theorem send_len (rs : Bits) : (send rs).length = 3*rs.length := by
  induction rs <;> simp [send, *] <;> omega

@[simp] theorem rec_len (xs : Bits) : (received xs).length = 3*xs.length := by
  induction xs <;> simp [received, *] <;> omega

theorem batch {u w s d u' w' : Bits} (h : Calls u w s d u' w')
    (t k : Bool) (v : Bits) (hv : Size (send s ++ v)) :
    ∃ xs : Bits, xs.length = s.length ∧ recover k s xs = d ∧
      play (program s.length) (pack (mem t k u w) (send s ++ v) (registers false)) =
        pack (mem (foldX t (xs.map (!·))) (foldX k xs) u' w')
          (v ++ received xs) (registers false) := by
  induction h generalizing t k v with
  | nil => exact ⟨[],rfl,rfl,by simp [program,send,received,play,foldX]⟩
  | @cons a b r u w s d u' w' port _ ih =>
    let x := capture k a b r
    have e : Size (r::false::false::(send s ++ v)) := hv
    have len : Size (send s ++ (v ++ [false,x,x])) := by
      simpa [Size,Nat.add_assoc] using e
    obtain ⟨xs,l,hr,g⟩ := ih (t ^^ (!x)) (k ^^ x) _ len
    refine ⟨x::xs,by simp [l],?_,?_⟩
    · rw [recover,hr,(receive k a b r).1]
    · have go := port t k false _ e
      dsimp only at go
      rw [List.length_cons,program,play_append,send,List.cons_append,List.cons_append,
        List.cons_append,go,List.append_assoc,g]
      simp only [List.map_cons,foldX,received,List.append_assoc,List.cons_append,
        List.nil_append]

theorem parity (t k : Bool) (xs : Bits) :
    (foldX t (xs.map (!·)) ^^ foldX k xs) =
      (t ^^ k ^^ decide (xs.length % 2 = 1)) := by
  induction xs generalizing t k with
  | nil => simp [foldX]
  | cons x xs ih =>
    rw [List.map_cons,foldX,foldX,ih,List.length_cons]
    have e : decide ((xs.length+1) % 2 = 1) = !decide (xs.length % 2 = 1) := by
      by_cases h : xs.length % 2 = 1
      · have h1 : (xs.length+1) % 2 ≠ 1 := by omega
        simp [h,h1]
      · have h1 : (xs.length+1) % 2 = 1 := by omega
        simp [h,h1]
    rw [e]
    cases t <;> cases k <;> cases x <;> cases decide (xs.length % 2 = 1) <;> rfl

/-- The fixed 24 control positions of a byte. -/
theorem eight {u w s d u' w' : Bits} (h : Calls u w s d u' w')
    (hs : s.length = 8) (t k : Bool) (v : Bits) (hv : Size (send s ++ v)) :
    ∃ xs : Bits, xs.length = 8 ∧ recover k s xs = d ∧
      play (program 8) (pack (mem t k u w) (send s ++ v) (registers false)) =
        pack (mem (t ^^ foldX false xs) (k ^^ foldX false xs) u' w')
          (v ++ received xs) (registers false) := by
  obtain ⟨xs,l,e,g⟩ := batch h t k v hv
  rw [hs] at g l
  have a := parity t false xs
  rw [l] at a
  simp at a
  have q : foldX t (xs.map (!·)) = (t ^^ foldX false xs) := by
    have c := congrArg (· ^^ foldX false xs) a
    simpa only [Bool.xor_assoc,Bool.xor_self,Bool.xor_false] using c
  rw [q,fold_in xs k] at g
  exact ⟨xs,l,e,g⟩

/-- No short or bounded input assumption besides having enough bits
for the requested prefix. -/
theorem fifo (s d xs u w : Bits) (h : stream u w = d ++ xs)
    (l : d.length = s.length) (eq : u.length = w.length) (hu : Size u) :
    ∃ u' w', Calls u w s d u' w' ∧ stream u' w' = xs ++ s ∧
      u'.length = u.length ∧ w'.length = w.length := by
  induction s generalizing d xs u w with
  | nil =>
    have e := List.eq_nil_of_length_eq_zero l
    subst d
    exact ⟨u,w,.nil _ _,by simpa using h,rfl,rfl⟩
  | cons r s ih =>
    cases d with
    | nil => simp at l
    | cons i d =>
      cases u with
      | nil => obtain ⟨j,hj⟩ := hu; have := Nat.two_pow_pos j; simp at hj; omega
      | cons a u =>
        cases w with
        | nil => simp at eq
        | cons b w =>
          have uv := Nat.succ.inj eq
          have hw : Size (b::w) := by simpa only [Size,← eq] using hu
          obtain ⟨before,after⟩ := enqueue a b r u w uv
          rw [before,List.cons_append,List.cons.injEq] at h
          obtain ⟨rfl,e⟩ := h
          rw [e,List.append_assoc] at after
          have nu : Size (u ++ [b ^^ r]) := by simpa [Size] using hu
          obtain ⟨u',w',tail,out,la,lb⟩ := ih d _ _ _ after (Nat.succ.inj l)
            (by simp [uv]) nu
          refine ⟨u',w',.cons ?_ tail,by simpa [List.append_assoc] using out,
            by simpa using la,by simpa using lb⟩
          exact fun t k acc v sz => exchange_step t k a b r acc u w v hu hw sz

end BytePort
end SerialTag32
