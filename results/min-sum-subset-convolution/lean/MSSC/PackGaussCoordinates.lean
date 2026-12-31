import MSSC.PackGaussBook

/-! The low rank bits describe the image coordinates. The upper
bits index cosets. Every w-bit word has exactly one pair of indices. -/
namespace MSSC.Edition2.Gauss

def coord (w e t y : Nat) := code w e t y % 2^rank w e t
def coset (w e t y : Nat) := code w e t y / 2^rank w e t
def word (w e t c k : Nat) := decode w e t (2^rank w e t * c + k)

theorem apply_undo (w a t x : Nat) : applyTo w a (undo w a t x) t = x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [undo,applyTo,ih]; exact involution ..

theorem undo_apply (w a t x : Nat) : undo w a t (applyTo w a x t) = x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [applyTo,undo,move,involution]
    exact ih

theorem code_decode (w e t x : Nat) : code w e t (decode w e t x) = x := apply_undo ..
theorem decode_code (w e t x : Nat) : decode w e t (code w e t x) = x := undo_apply ..

theorem code_inj {w e t x y : Nat} (h : code w e t x = code w e t y) : x = y := by
  simpa only [decode_code] using congrArg (decode w e t) h

theorem code_xor (w e t x y : Nat) :
    code w e t (x ^^^ y) = code w e t x ^^^ code w e t y := by
  induction t with
  | zero => rfl
  | succ t ih => rw [code_succ,ih,pivot_xor,← code_succ,← code_succ]

theorem code_zero (w e t : Nat) : code w e t 0 = 0 := by
  simpa using code_xor w e t 0 0

theorem decode_xor (w e t x y : Nat) :
    decode w e t (x ^^^ y) = decode w e t x ^^^ decode w e t y := by
  apply code_inj (w:=w) (e:=e) (t:=t)
  rw [code_decode,code_xor,code_decode,code_decode]

theorem decode_lt {w x : Nat} (e t : Nat) (hx : x < 2^w) : decode w e t x < 2^w := by
  suffices ∀ a i x, x < 2^w → undo w a i x < 2^w from this _ _ _ hx
  intro a i
  induction i with
  | zero => exact fun x h => h
  | succ i ih => exact fun x h => ih _ (pivot_lt _ (part_lt ..) h)

theorem coord_lt (w e t y : Nat) : coord w e t y < 2^rank w e t :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem coset_lt {w y : Nat} (e t : Nat) (hy : y < 2^w) :
    coset w e t y < 2^(w-rank w e t) := by
  rw [coset,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← Nat.pow_add,
    Nat.sub_add_cancel (rank_width ..)]
  exact code_lt _ _ hy

theorem word_lt {w e t c k : Nat} (hc : c < 2^(w-rank w e t)) (hk : k < 2^rank w e t) :
    word w e t c k < 2^w := by
  apply decode_lt
  have h := Nat.mul_le_mul_left (2^rank w e t) hc
  rw [Nat.mul_succ,← Nat.pow_add,Nat.add_sub_of_le (rank_width ..)] at h
  omega

theorem word_pair (w e t y : Nat) : word w e t (coset w e t y) (coord w e t y) = y := by
  rw [word,coset,coord,Nat.div_add_mod,decode_code]

theorem coord_word {w e t k : Nat} (c : Nat) (hk : k < 2^rank w e t) :
    coord w e t (word w e t c k) = k := by
  rw [coord,word,code_decode,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hk]

theorem coset_word {w e t k : Nat} (c : Nat) (hk : k < 2^rank w e t) :
    coset w e t (word w e t c k) = c := by
  rw [coset,word,code_decode,Nat.add_comm,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt hk,Nat.zero_add]

theorem append_xor {r k : Nat} (c : Nat) (hk : k < 2^r) :
    2^r*c+k = 2^r*c ^^^ k := by
  have div : (2^r*c ^^^ k) / 2^r = c := by
    rw [Nat.xor_div_two_pow,Nat.div_eq_of_lt hk,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),
      Nat.xor_zero]
  have low : (2^r*c ^^^ k) % 2^r = k := by
    rw [Nat.xor_mod_two_pow,Nat.mul_mod_right,Nat.mod_eq_of_lt hk,Nat.zero_xor]
  have h := Nat.div_add_mod (2^r*c ^^^ k) (2^r)
  rwa [div,low] at h

theorem word_xor {w e t k : Nat} (c : Nat) (hk : k < 2^rank w e t) :
    word w e t c k = word w e t c 0 ^^^ word w e t 0 k := by
  simp only [word,Nat.mul_zero,Nat.zero_add,Nat.add_zero]
  rw [append_xor c hk,decode_xor]

end MSSC.Edition2.Gauss
