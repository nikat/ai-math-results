import SerialTag32.Ring

/-! Two decompositions of the logical-to-physical transformation.
One splits by equal halves, the other by even and odd indices. -/
namespace SerialTag32
namespace Ring
open Signal

def xorBits (u v : Bits) := List.zipWith (· ^^ ·) u v

def weave : Bits → Bits → Bits
  | x::u, y::v => x :: y :: weave u v
  | _, _ => []

theorem weave_length (u v : Bits) (h : u.length = v.length) :
    (weave u v).length = 2*u.length := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [weave]
  | cons x u ih =>
    cases v with
    | nil => simp at h
    | cons y v =>
      simp only [weave, List.length_cons, ih v (Nat.succ.inj h)]
      omega

theorem diff_linear (n : Nat) (f g : Stream) (t : Nat) :
    diff n (fun i => f i ^^ g i) t = (diff n f t ^^ diff n g t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp only [diff, ih]
    rw [Bool.xor_assoc, Bool.xor_assoc, Bool.xor_left_comm (diff n g t)]

theorem triangle_linear (n : Nat) (f g : Stream) (t : Nat) :
    triangle (fun i => f i ^^ g i) t n =
      xorBits (triangle f t n) (triangle g t n) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [triangle, triangle, triangle, diff_linear, ih]
    rfl

theorem triangle_split (f : Stream) (k n t : Nat) :
    triangle f t (k+n) =
      triangle (diff n f) t k ++ triangle f (t+k) n := by
  induction k generalizing t with
  | zero => simp [triangle]
  | succ k ih =>
    rw [Nat.succ_add, triangle, add_order, ih, triangle, List.cons_append,
      show t+1+k = t+(k+1) by omega]

theorem triangle_offset (f : Stream) (n t k : Nat) :
    triangle f (t+k) n = triangle (fun i => f (i+k)) t n := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, triangle_time, ih]
    rfl

theorem halves (u v : Bits) (len : u.length = v.length) (sz : Size v) :
    encode (u ++ v) = xorBits (encode u) (encode v) ++ encode v := by
  let f := bitsOf (u ++ v)
  have l : ∀ i, i < u.length → f i = bitsOf u i := by
    intro i hi
    simp only [f, bitsOf, List.getElem?_append_left hi]
  have r : ∀ i, f (i+u.length) = bitsOf v i := by
    intro i
    unfold f bitsOf
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]
  obtain ⟨k,hk⟩ := sz
  change triangle f 0 (u ++ v).length = _
  rw [List.length_append, triangle_split, triangle_offset f v.length 0 u.length,
    show (fun i => f (i+u.length)) = bitsOf v from funext r]
  have h : triangle (diff v.length f) 0 u.length =
      triangle (fun i => bitsOf u i ^^ bitsOf v i) 0 u.length := by
    apply triangle_congr
    intro i _ hi
    rw [hk, diff_power, ← hk, ← len, l i (by omega), r]
  rw [h, triangle_linear]
  unfold encode
  rw [len]

theorem even_diff (f : Stream) (n i : Nat) :
    diff (2*n) f (2*i) = diff n (fun j => f (2*j)) i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ]
    simp only [diff]
    rw [← Bool.xor_assoc, Bool.xor_assoc (diff (2*n) f (2*i)),
      Bool.xor_self, Bool.xor_false, ih, show 2*i+1+1 = 2*(i+1) by omega, ih]

theorem weave_index (u v : Bits) (h : u.length = v.length) (i : Nat) :
    bitsOf (weave u v) (2*i) = bitsOf u i ∧
    bitsOf (weave u v) (2*i+1) = bitsOf v i := by
  induction u generalizing v i with
  | nil => cases v <;> simp_all [weave,bitsOf]
  | cons x u ih =>
    cases v with
    | nil => simp at h
    | cons y v =>
      cases i with
      | zero => exact ⟨rfl,rfl⟩
      | succ i => rw [Nat.mul_succ]; exact ih v (Nat.succ.inj h) i

theorem interleaved (u v : Bits) (h : u.length = v.length) :
    encode (weave u v) = weave (xorBits (encode u) (encode v)) (encode v) := by
  induction u generalizing v with
  | nil => cases v with
    | nil => rfl
    | cons => simp at h
  | cons x u ih =>
    cases v with
    | nil => simp at h
    | cons y v =>
      have ht := Nat.succ.inj h
      let f := bitsOf (weave (x::u) (y::v))
      have e : diff (2*u.length) f 0 = diff u.length (bitsOf (x::u)) 0 := by
        have he : (fun j => f (2*j)) = bitsOf (x::u) :=
          funext (fun j => (weave_index _ _ h j).1)
        exact (even_diff f u.length 0).trans (by rw [he])
      have o : diff (2*u.length) f 1 = diff v.length (bitsOf (y::v)) 0 := by
        have ho : (fun j => f (2*j+1)) = bitsOf (y::v) :=
          funext (fun j => (weave_index _ _ h j).2)
        rw [diff_time f _ 0]
        exact (even_diff (fun j => f (j+1)) u.length 0).trans (by rw [ho,ht])
      rw [weave, top_tail, top_tail (weave u v), top_tail u, top_tail v, List.length_cons,
        weave_length _ _ ht, ih v ht]
      have tail : diff (2*u.length) (bitsOf (y :: weave u v)) 0 = diff (2*u.length) f 1 :=
        (diff_time f _ 0).symm
      rw [tail]
      change (diff (2*u.length) f 0 ^^ diff (2*u.length) f 1) ::
        diff (2*u.length) f 1 :: _ = _
      rw [e,o]
      rfl

end Ring
end SerialTag32
