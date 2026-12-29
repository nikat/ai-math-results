import ClockSpectra.Probes

/-!
# Finite actions as negative certificates

Encode the output flips in a binary tree, with the root at the low
bit. Closure under the two generator actions certifies an upper bound
on all product actions. The finite set need not be minimal.
-/
namespace ClockSpectra.Profile
open Window

def radix : Nat → Nat
  | 0 => 1
  | n+1 => 2 * (radix n * radix n)

def pack (n : Nat) (x : Bool) (a b : Nat) := x.toNat + 2*(a + radix n * b)

private theorem pack_lt (n : Nat) (x : Bool) {a b : Nat} (ha : a < radix n) (hb : b < radix n) :
    pack n x a b < radix (n+1) := by
  have h := Nat.mul_le_mul_left (radix n) hb
  rw [Nat.mul_succ] at h
  rw [radix,pack]
  cases x <;> simp <;> omega

def bit (u : Nat) := decide (u % 2 = 1)
def sub (n u : Nat) (x : Bool) := if x then u / 2 / radix n else u / 2 % radix n

theorem bit_pack (n a b : Nat) (x : Bool) : bit (pack n x a b) = x := by
  cases x <;> simp [bit,pack]

theorem sub_pack (n a b : Nat) (x y : Bool) (ha : a < radix n) :
    sub n (pack n x a b) y = if y then b else a := by
  have eq : pack n x a b / 2 = a + radix n * b := by
    unfold pack
    rw [Nat.add_mul_div_left _ _ (by decide)]
    cases x <;> simp
  unfold sub
  rw [eq, Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt ha,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha, Nat.zero_add]

def compose : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, u, v =>
    pack n (bit u ^^ bit v)
      (compose n (sub n u false) (sub n v (bit u)))
      (compose n (sub n u true) (sub n v (!bit u)))

def act (P : Rules) : Nat → List (Fin 3) → Nat
  | 0, _ => 0
  | n+1, w => pack n (parity w) (act P n (sweep P false w)) (act P n (sweep P true w))

theorem act_lt (P : Rules) (n : Nat) (w : List (Fin 3)) : act P n w < radix n := by
  induction n generalizing w with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih => exact pack_lt n _ (ih _) (ih _)

theorem sub_act (P : Rules) (n : Nat) (w : List (Fin 3)) (x : Bool) :
    sub n (act P (n+1) w) x = act P n (sweep P x w) := by
  rw [act,sub_pack _ _ _ _ _ (act_lt ..)]
  cases x <;> rfl

theorem act_append (P : Rules) (n : Nat) (u v : List (Fin 3)) :
    act P n (u ++ v) = compose n (act P n u) (act P n v) := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih =>
    have head (w) : bit (act P (n+1) w) = parity w := bit_pack ..
    rw [compose,head,head,sub_act,sub_act,sub_act,sub_act,← ih,← ih]
    rw [act,parity_append,sweep_append,sweep_append,Bool.false_xor,Bool.true_xor]

theorem act_nil (P : Rules) (n : Nat) : act P n [] = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [act,sweep,pack,ih]

def actionCode (g : Pair) : Nat → Word → Nat
  | 0, _ => 0
  | n+1, w => pack n (root g w) (actionCode g n (child g false w))
      (actionCode g n (child g true w))

theorem act_expand {P : Rules} (he : P 2 = []) (n : Nat) (w : Word) :
    act P n (expand P w) = actionCode (profile P) n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => rw [act,root_correct,child_correct he,child_correct he,ih,ih,actionCode]

def translation : Nat → Tail → Nat
  | 0, _ => 0
  | n+1, t => let a := translation n (next t); pack n t.b a a

theorem act_realized {P : Rules} {w : List (Fin 3)} {t : Tail}
    (h : Realizes P w (tail t)) (n : Nat) : act P n w = translation n t := by
  induction n generalizing t w with
  | zero => rfl
  | succ n ih =>
    have hs (x) := realizes_step h x
    simp only [tail_next] at hs
    have hp : parity w = t.b := h.2 []
    rw [act,hp,ih (hs false),ih (hs true)]
    rfl

def bitmap : List Nat → Nat
  | [] => 0
  | x :: xs => (2^x) ||| bitmap xs

theorem bitmap_spec (s : List Nat) (x : Nat) : (bitmap s).testBit x = true ↔ x ∈ s := by
  induction s with
  | nil => simp [bitmap]
  | cons a s ih =>
    rw [bitmap,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons,eq_comm (a := a)]

structure Orbit where
  depth : Nat
  nodes : List Nat

def Orbit.check (G : Orbit) (g : Pair) : Bool :=
  let bits := bitmap G.nodes
  let a := actionCode g G.depth [false]
  let b := actionCode g G.depth [true]
  bits.testBit 0 && G.nodes.all fun x =>
    bits.testBit (compose G.depth a x) && bits.testBit (compose G.depth b x)

theorem Orbit.sound (G : Orbit) {P : Rules} (he : P 2 = [])
    (h : G.check (profile P) = true) (w : Word) :
    act P G.depth (expand P w) ∈ G.nodes := by
  simp only [check,Bool.and_eq_true,bitmap_spec,List.all_eq_true] at h
  induction w with
  | nil => exact (act_nil P _).symm ▸ h.1
  | cons i w ih =>
    change act P G.depth (P (idx i) ++ expand P w) ∈ _
    rw [act_append]
    have e : P (idx i) = expand P [i] := (List.append_nil _).symm
    rw [e,act_expand he]
    cases i
    · exact (h.2 _ ih).1
    · exact (h.2 _ ih).2

theorem Orbit.excludes (G : Orbit) {P : Rules} (he : P 2 = [])
    (h : G.check (profile P) = true) {t : Tail} (ht : translation G.depth t ∉ G.nodes) :
    Missing P t := by
  intro hm
  obtain ⟨w,hw⟩ := expand_exists he hm
  exact ht ((act_realized hw G.depth) ▸ G.sound he h w)

end ClockSpectra.Profile
