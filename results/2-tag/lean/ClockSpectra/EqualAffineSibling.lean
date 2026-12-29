import ClockSpectra.EqualAffineBits

/-! The alternating Gray sum at one child equals the ordinary
centered count at the sibling, up to sign. -/
namespace ClockSpectra.EqualAffine

def direction (b : Bool) : Int := if b then -1 else 1
def Related (P : Rules) (x y x' y' b : Bool) : Prop :=
  (bits x y - bits x' y') % 4 = (D P * direction b) % 4

variable {P : Rules} {n : Nat} {x y x' y' b : Bool}

theorem Layout.move0 (h : Layout P) (hr : Related P x y x' y' b) :
    Related P (out P [0] x) (rise P 0 x y) (out P [0] x') (rise P 0 x' y') b := by
  have := h.move_copy x y
  have := h.move_copy x' y'
  unfold Related at *
  omega

theorem Level.move (h : Level P n) (hr : Related P x y x' y' b) (r : Bool) :
    Related P (out P [letter r] x) (rise P (letter r) x y)
      (out P [letter r] x') (rise P (letter r) x' y') (!b) := by
  have := h.move_source r x y
  have := h.move_source r x' y'
  unfold Related at *
  rw [show direction (!b) = -direction b by cases b <;> rfl,Int.mul_neg]
  omega

theorem Level.swap_code (h : Level P n) (he : err P%4 = 0)
    (hr : Related P x y x' y' b) (r : Bool) :
    2*((pick P r x ^^ further P r x y).toNat:Int)-1 =
      direction b*(2*((further P r x' y').toNat:Int)-1) := by
  have h₁ := h.local_bits he r x y
  have h₂ := h.local_bits he r x' y'
  let u := bits (pick P r x) (further P r x y)
  let v := bits (pick P r x') (further P r x' y')
  have hd : (2:Int)^2 ∣ (v-u-direction b)*D P := by
    change (4:Int) ∣ _
    rw [Int.mul_comm,Int.mul_sub,Int.mul_sub]
    unfold Related at hr
    unfold u v
    omega
  have hf := divide_odd h.den 2 hd
  change (4:Int) ∣ v-u-direction b at hf
  have eq : (v-u)%4 = direction b%4 := by omega
  have table : ∀ u v u' v' b : Bool, (bits u' v'-bits u v)%4 = direction b%4 →
      2*((u ^^ v).toNat:Int)-1 = direction b*(2*(v'.toNat:Int)-1) := by decide
  exact table _ _ _ _ _ eq

theorem gray_cat (P : Rules) (u w : W) (x : Bool) :
    gray P (u++w) x = gray P u x + (-1:Int)^arity u * gray P w (out P u x) := by
  induction u generalizing x with
  | nil => simp [gray,arity,out]
  | cons i u ih =>
    rw [List.cons_append,out_cons,show arity (i::u) = arity [i] + arity u from arity_cat [i] u]
    rcases (by decide : ∀ i : L, i = 0 ∨ ∃ r, i = letter r) i with rfl|⟨r,rfl⟩
    · rw [gray,gray,show arity [0] = 0 from rfl]
      simp [ih]
    · rw [gray_source,gray_source,show arity [letter r] = 1 from by cases r <;> rfl,
        Nat.add_comm,Int.pow_succ,ih]
      unfold row;grind

theorem gray_copies (P : Rules) (l : Nat) (x : Bool) : gray P (List.replicate l 0) x = 0 := by
  induction l generalizing x with
  | zero => rfl
  | succ l ih => rw [List.replicate_succ,gray];simp [ih]

theorem Layout.sec_copies (h : Layout P) (l : Nat) (x : Bool) :
    (sec P (List.replicate l 0) x).count 2 = 0 := by
  have he := h.sec_arity (List.replicate l 0) x
  simp [arity,List.count_replicate] at he
  omega

theorem Layout.local_gray (h : Layout P) (r x y : Bool) :
    gray P (sec P [letter r] x) y = ((pick P r x ^^ further P r x y).toNat:Int) := by
  rw [h.sec_source,show ∀ z, sec P [] z = [] from fun _ => rfl,List.append_nil]
  unfold pieces
  rw [List.append_assoc,gray_cat,gray_copies,List.cons_append,List.nil_append,
    gray_source,gray_copies]
  simp [arity,List.count_replicate,further]

theorem Layout.local_count (h : Layout P) (r x y : Bool) :
    (sec P (sec P [letter r] x) y).count 2 = (further P r x y).toNat := by
  rw [h.sec_source,show ∀ z, sec P [] z = [] from fun _ => rfl,List.append_nil]
  unfold pieces
  rw [List.append_assoc,sec_cat,List.count_append,h.sec_copies,List.cons_append,List.nil_append,
    h.sec_source,List.count_append,h.sec_copies]
  unfold pieces
  simp [List.count_replicate,further,letter]
  split <;> simp_all [List.count_replicate]

theorem Layout.local_zero (h : Layout P) (x y : Bool) :
    gray P (sec P [0] x) y = 0 ∧ (sec P (sec P [0] x) y).count 2 = 0 := by
  rw [h.sec_copy,show ∀ z, sec P [] z = [] from fun _ => rfl,List.append_nil,
    gray_copies,h.sec_copies]
  exact ⟨rfl,rfl⟩

theorem Level.sibling_aux (h : Level P n) (he : err P%4 = 0) (w : W)
    (hr : Related P x y x' y' b) :
    2*gray P (sec P w x) y - ((arity w % 2 : Nat) : Int) =
      direction b * (2*((sec P (sec P w x') y').count 2:Int) - arity w) := by
  induction w generalizing x y x' y' b with
  | nil => simp [gray,sec,child,stripe,arity]
  | cons i w ih =>
    rw [show i::w = [i]++w from rfl,sec_cat,sec_cat P [i] w x',gray_cat,sec_cat,
        List.count_append,h.sec_arity,arity_cat]
    rcases (by decide : ∀ i : L, i = 0 ∨ ∃ r, i = letter r) i with rfl|⟨r,rfl⟩
    · rw [(h.local_zero x y).1,(h.local_zero x' y').2,show arity [0] = 0 from rfl]
      have hv := ih (h.move0 hr)
      simp [rise] at hv ⊢
      exact hv
    · rw [h.local_gray,h.local_count,show arity [letter r] = 1 from by cases r <;> rfl]
      have hv := ih (h.move hr r)
      have hu := h.swap_code he hr r
      rw [show direction (!b) = -direction b by cases b <;> rfl] at hv
      have ha : (((1+arity w)%2 : Nat) : Int) = 1-((arity w%2 : Nat):Int) := by omega
      rw [ha,Int.natCast_add,Int.natCast_add,Int.natCast_one,Int.pow_one]
      unfold rise at hv
      grind

theorem Level.sibling (h : Level P n) (he : err P%4 = 0) (w : W)
    (hw : arity w % 2 = 0) (x : Bool) :
    ∃ b, gray P (sec P w x) false =
      direction b * (((sec P (sec P w (!x)) false).count 2:Int)-((arity w/2:Nat):Int)) := by
  obtain ⟨b,hb⟩ : ∃ b, Related P x false (!x) false b := by
    have := h.den
    refine ⟨decide ((bits x false - bits (!x) false)%4 ≠ D P%4),?_⟩
    unfold Related direction
    split <;> cases x <;> simp [bits] at * <;> omega
  refine ⟨b,?_⟩
  have hv := h.sibling_aux he w hb
  rw [hw] at hv
  cases b <;> simp [direction] at hv ⊢ <;> omega

end ClockSpectra.EqualAffine
