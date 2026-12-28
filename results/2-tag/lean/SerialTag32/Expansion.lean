import SerialTag32.Weights

/-! Physical duplication gives two logical lanes. Reading every odd
position recovers the old logical bits on both lanes. -/
namespace SerialTag32
namespace Growth
open Memory Ring Shrink Capacity Control

def lag (p : Bool) (v : Bits) : Bits := (p::v).take v.length

@[simp] theorem lag_length (p : Bool) (v : Bits) : (lag p v).length = v.length := by
  simp [lag]

theorem lag_end (p x : Bool) (v : Bits) : lag p (v ++ [x]) = p :: v := by
  simp [lag]

theorem lag_cons (p x : Bool) (v : Bits) :
    lag p (x::v) = p :: lag x v := rfl

theorem xor_prefix (p : Bool) (v : Bits) :
    xorBits v (prefixes p v) = lag p (prefixes p v) := by
  induction v generalizing p with
  | nil => rfl
  | cons x v ih =>
    rw [prefixes,lag_cons]
    change (x ^^ (p ^^ x)) :: xorBits v (prefixes (p ^^ x) v) = _
    rw [ih]
    cases x <;> cases p <;> rfl

theorem encode_end (v : Bits) (b : Bool) :
    ∃ w : Bits, encode (v ++ [b]) = w ++ [b] ∧ w.length = v.length := by
  induction v with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons x v ih =>
    obtain ⟨w, e, len⟩ := ih
    rw [List.cons_append, top_tail, e]
    exact ⟨_ :: w,rfl,by simp [len]⟩

theorem dup_eq (v : Bits) : duplicate v = weave v v := by
  induction v with
  | nil => rfl
  | cons x v ih => simp [duplicate,weave] at ih ⊢; exact ih

def growA (u : Bits) := weave (lag false u) u
def growB (w : Bits) := weave (blank w.length) w

theorem physical_A (u : Bits) (sz : Size (u ++ [false])) :
    encode (growA (u ++ [false])) =
      weave (lag false (encode (u ++ [false]))) (encode (u ++ [false])) := by
  have h : Size (false::u) := by simpa [Size] using sz
  have eq := (rotate false u h).2
  rw [growA, lag_end, interleaved _ _ (by simp)]
  rw [← eq, xor_prefix]

theorem physical_B (w : Bits) : encode (growB w) = duplicate (encode w) := by
  rw [growB, interleaved _ _ (by simp), enc_blank,
    (xor_zero _ _ (encode_length w)).2, dup_eq]

theorem weave_lag (p : Bool) (v : Bits) (b : Bool) :
    weave (p :: v) (v ++ [b]) = p :: (duplicate v ++ [b]) := by
  induction v generalizing p with
  | nil => rfl
  | cons x v ih =>
    rw [List.cons_append, weave, ih x]
    rfl

theorem mem_end (t k b : Bool) (u a w : Bits) (eq : encode (u ++ [b]) = a ++ [b])
    (len : a.length = u.length) :
    mem t k (u ++ [b]) w =
      [(2097152,[t]),(524288,[t]),(131072,[t]),(32768,k::a),(8192,[b]),(2048,encode w)] := by
  unfold mem front
  rw [eq]
  simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel, ← len,
    List.take_left, List.drop_left]

theorem growth_layout (t : Bool) (u w : Bits) (hs : Size (u ++ [false])) :
    ∃ a, mem t false (u ++ [false]) w = layout t (false::a) (encode w) ∧
      mem (!t) false (growA (u ++ [false])) (growB w) =
        layout (!t) (duplicate (false::a)) (duplicate (encode w)) := by
  obtain ⟨a, e, len⟩ := encode_end u false
  refine ⟨a, mem_end _ _ _ _ _ _ e len, ?_⟩
  have l : (growA (u ++ [false])).length - 1 = (false :: duplicate a).length := by
    rw [growA, weave_length _ _ (lag_length _ _), lag_length,
      List.length_cons, dup_eq, weave_length _ _ rfl, len]
    simp; omega
  unfold mem front
  rw [physical_A u hs, physical_B, l, e, lag_end, weave_lag,
    ← List.cons_append, List.take_left, List.drop_left]
  rfl

theorem grow (t : Bool) (u w v : Bits) (hs : Size (u ++ [false]))
    (hv : Size (controls .grow t ++ v)) :
    play (program masks)
        (pack (mem t false (u ++ [false]) w) (controls .grow t ++ v) (registers false)) =
      pack (mem (!t) false (growA (u ++ [false])) (growB w))
        (v ++ List.replicate 16 true) (registers false) := by
  obtain ⟨a,h,e⟩ := growth_layout t u w hs
  rw [h,e,resize .grow t _ _ v hv]
  cases t <;> rfl

def odds : Bits → Bits
  | _ :: x :: t => x :: odds t
  | _ => []

theorem odds_weave (u v : Bits) (h : u.length = v.length) : odds (weave u v) = v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [weave, odds]
  | cons x u ih =>
    cases v with
    | nil => simp at h
    | cons y v => rw [weave, odds, ih v (Nat.succ.inj h)]

theorem odds_append (u v w : Bits) (h : u.length = v.length) :
    odds (weave u v ++ w) = v ++ odds w := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [weave]
  | cons x u ih =>
    cases v with
    | nil => simp at h
    | cons y v => simp only [weave, List.cons_append, odds, ih v (Nat.succ.inj h)]

theorem recovery (u w : Bits) :
    odds (stream (growA u) (growB w)) = stream u w := by
  have he : (xorBits (lag false u) (blank w.length)).length = (xorBits u w).length := by
    simp [xorBits]
  change odds (xorBits (weave (lag false u) u) (weave (blank w.length) w) ++
    weave (blank w.length) w) = _
  rw [xor_weave _ _ _ _ (lag_length _ _) (blank_length _),
    odds_append _ _ _ he, odds_weave _ _ (blank_length _)]
  rfl

end Growth
end SerialTag32
