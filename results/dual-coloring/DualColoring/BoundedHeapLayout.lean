import DualColoring.BoundedHeap

/-!
# A scalar memory implementation of the heap

One logical address is a block of four consecutive physical addresses.
The first three words hold a tag and two payloads. The last is padding.
Physical pointers and data need exactly two more bits than a logical
word. Uninitialized memory is the all-zero memory. The bump pointer
is a register, so reservation incurs no memory accesses.
-/

namespace DualColoring.Uniform.Bounded.Heap

abbrev Raw (w : Nat) := Word (w+2) → Word (w+2)

namespace Raw
variable {w : Nat}

def widen (x : Word w) : Word (w+2) :=
  ⟨x.val, Nat.lt_trans x.isLt (Nat.pow_lt_pow_right (by decide) (by omega))⟩

def addr (p : Word w) (j : Fin 4) : Word (w+2) :=
  ⟨4*p.val+j.val, by rw [Nat.pow_add]; have := p.isLt; omega⟩

def tag (w : Nat) (j : Fin 4) : Word (w+2) := addr 0 j

theorem tag_val (j : Fin 4) : (tag w j).val = j.val := by simp [tag,addr]

/-- Two doublings and addition of a two-bit offset compute a physical
address without overflow. -/
theorem addr_word (p : Word w) (j : Fin 4) :
    addr p j = ((widen p + widen p) + (widen p + widen p)) + tag w j := by
  apply Fin.ext
  have h : 4*p.val+j.val < 2^(w+2) := (addr p j).isLt
  have hx : (widen p).val = p.val := rfl
  simp only [Fin.val_add, hx, tag_val, addr]
  rw [Nat.mod_eq_of_lt (by omega : p.val+p.val < 2^(w+2)),
    Nat.mod_eq_of_lt (by omega : p.val+p.val+(p.val+p.val) < 2^(w+2)),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem addr_ne {p q : Word w} {i j : Fin 4}
    (h : p ≠ q ∨ i ≠ j) : addr p i ≠ addr q j := by
  intro he
  have eq : 4*p.val+i.val = 4*q.val+j.val := congrArg Fin.val he
  rcases h with hp | hi
  · exact hp (Fin.ext (by omega))
  · exact hi (Fin.ext (by omega))

structure Cell (w : Nat) where
  kind : Word (w+2)
  a : Word (w+2)
  b : Word (w+2)

def encode : Option (Handle w) → Cell w
  | none => ⟨tag w 0, 0, 0⟩
  | some (.num x) => ⟨tag w 1, widen x, 0⟩
  | some (.pair x) => ⟨tag w 2, widen x, 0⟩
  | some (.vec x n) => ⟨tag w 3, widen x, widen n⟩

def unpack (c : Cell w) : Option (Handle w) :=
  if c.kind = tag w 0 then none
  else if c.kind = tag w 1 then some (.num (wrap w c.a.val))
  else if c.kind = tag w 2 then some (.pair (wrap w c.a.val))
  else some (.vec (wrap w c.a.val) (wrap w c.b.val))

theorem unpack_encode (c : Option (Handle w)) : unpack (encode c) = c := by
  have ne (i j : Fin 4) (h : i ≠ j) : tag w i ≠ tag w j := addr_ne (Or.inr h)
  rcases c with _ | (_ | _ | _)
  all_goals simp only [encode,unpack,if_true,if_neg (ne 1 0 (by decide)),
    if_neg (ne 2 0 (by decide)),if_neg (ne 2 1 (by decide)),
    if_neg (ne 3 0 (by decide)),if_neg (ne 3 1 (by decide)),
    if_neg (ne 3 2 (by decide)),widen,wrap_self]

/-- Three loads, including when unsupplied payloads are read as padding. -/
def load (M : Raw w) (p : Word w) : Option (Handle w) :=
  unpack ⟨M (addr p 0), M (addr p 1), M (addr p 2)⟩

def storeWord (M : Raw w) (q v : Word (w+2)) : Raw w :=
  fun i => if i = q then v else M i

/-- Three stores with no heap reads. -/
def save (M : Raw w) (p : Word w) (v : Handle w) : Raw w :=
  let c := encode (some v)
  let M₁ := storeWord M (addr p 0) c.kind
  let M₂ := storeWord M₁ (addr p 1) c.a
  storeWord M₂ (addr p 2) c.b

theorem load_save (M : Raw w) (p : Word w) (v : Handle w) (q : Word w) :
    load (save M p v) q = if q = p then some v else load M q := by
  by_cases h : q = p
  · subst q
    have ne (i j : Fin 4) (h : i ≠ j) : addr p i ≠ addr p j := addr_ne (Or.inr h)
    simp only [load,save,storeWord,if_true,if_neg (ne 0 1 (by decide)),
      if_neg (ne 0 2 (by decide)),if_neg (ne 1 2 (by decide))]
    exact unpack_encode _
  · have ne (i j : Fin 4) : addr q i ≠ addr p j := addr_ne (Or.inl h)
    simp only [load,save,storeWord,if_neg h,if_neg (ne _ _)]

/-- The abstraction function is pointwise. No heap scan is involved. -/
def view (M : Raw w) (r : Word w) : Store w := ⟨r, load M⟩

theorem view_save (M : Raw w) (r p : Word w) (v : Handle w) :
    view (save M p v) r = write (view M r) p v := by
  unfold view write
  congr 1
  exact funext (load_save M p v)

theorem view_zero (w : Nat) : view (w := w) (fun _ => 0) 0 = reset w := by
  rfl

/-- Pointwise representation of an input heap. -/
def pack (S : Store w) : Raw w := fun a =>
  let e := encode (S.mem (wrap w (a.val/4)))
  match a.val%4 with
  | 0 => e.kind
  | 1 => e.a
  | 2 => e.b
  | _ => 0

theorem load_pack (S : Store w) (p : Word w) :
    load (pack S) p = S.mem p := by
  have hd (j : Fin 4) : (addr p j).val/4 = p.val := by unfold addr; simp only; omega
  have hm (j : Fin 4) : (addr p j).val%4 = j.val := by unfold addr; simp only; omega
  unfold load pack
  simp only [hd,hm,wrap_self]
  exact unpack_encode (S.mem p)

theorem view_pack (S : Store w) : view (pack S) S.top = S := by
  unfold view
  rw [show load (pack S) = S.mem from funext (load_pack S)]

/-- The serialized image is zero at and beyond the allocation frontier. -/
theorem pack_fresh {S : Store w} (hs : Fresh S) (a : Word (w+2))
    (ha : 4*S.top.val ≤ a.val) : pack S a = 0 := by
  have h := a.isLt
  have hh : 2^(w+2) = 2^w*4 := Nat.pow_add _ _ _
  have hq : (wrap w (a.val/4)).val = a.val/4 := wrap_val (by omega)
  have ht : tag w 0 = 0 := Fin.ext (tag_val _)
  unfold pack
  simp only [hs (wrap w (a.val/4)) (by omega), encode, ht]
  split <;> rfl

/-- A vector read makes at most one call to `load`. -/
theorem get_view (M : Raw w) (r : Word w) (h : Handle w) (i : Word w) (d : Handle w) :
    get (view M r) h i d =
      if i < h.len then (load M (h.base+i)).getD (zero w) else d := rfl

theorem reserve_view (M : Raw w) (r count : Word w) :
    reserve (view M r) count = (view M (r+count), .vec (r+count) 0) := rfl

theorem prepend_view (M : Raw w) (r : Word w) (h x : Handle w) :
    prepend (view M r) h x =
      let q := wrap w (h.base.val-1)
      (view (save M q x) r, .vec q (wrap w (h.len.val+1))) := by
  simp only [view_save,prepend]

theorem mkPair_view (M : Raw w) (r : Word w) (x y : Handle w) :
    mkPair (view M r) x y =
      (view (save (save M r x) (wrap w (r.val+1)) y) (wrap w (r.val+2)), .pair r) := by
  rw [view_save,view_save]
  rfl

end Raw
end DualColoring.Uniform.Bounded.Heap
