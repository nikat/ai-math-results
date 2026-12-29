import ClockSpectra.NoneraseOutside

/-! The middle order BAB. Two integer coordinates on token words
replace group normal forms. The children of every lower word have
alternating coordinate zero, allowing a descent on the ordinary count. -/
namespace ClockSpectra.Middle
open Profile Outside

structure Shape (P : Rules) : Prop where
  one : P 1 = [2,1,2]
  two : P 2 = [1]
  closed : 0 ∉ P 0
  even : parity (P 0) = false

variable {P : Rules} {w u : W}

def alt : W → Int
  | [] => 0
  | i :: w => (if i = 2 then 1 else 0) - alt w

theorem alt_app (u v : W) :
    alt (u ++ v) = alt u + if parity u then -alt v else alt v := by
  induction u with
  | nil => simp [alt]
  | cons i u ih =>
    rw [List.cons_append,alt,alt,ih,parity_cons]
    cases parity u <;> simp <;> omega

theorem alt_even (w : W) : alt w % 2 = (w.count 2 : Int) % 2 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [alt,List.count_cons]
    by_cases he : i = 2 <;> simp [he] <;> omega

theorem Shape.core (h : Shape P) : OddPair.Core P where
  closed i := by
    rcases (by decide : ∀ j : Letter, j=0 ∨ j=1 ∨ j=2) i with rfl|rfl|rfl
    · exact h.closed
    · simp [h.one]
    · simp [h.two]
  even := h.even
  odd i hi := by
    rcases (by decide : ∀ j : Letter, 0 ≠ j → j=1 ∨ j=2) i hi with rfl|rfl
    · simp [h.one]
    · simp [h.two]

def child (P : Rules) (x : Bool) (u : W) := stripe x (u.flatMap P)
def sign (x : Bool) (d : Int) : Int := if x then -d else d

theorem child_app (P : Rules) (x : Bool) (u v : W) :
    child P x (u ++ v) = child P x u ++ child P (x ^^ parity (u.flatMap P)) v := by
  simp only [child,List.flatMap_append,st]

theorem Shape.child_lower (h : Shape P) (x : Bool) (u : W) : 0 ∉ child P x u :=
  fun hin => h.core.noC _ (Terminal.stripe_sub _ _ _ hin)

theorem Shape.alt_lower (h : Shape P) (hw : 0 ∉ w) (x : Bool) : alt (child P x w) = 0 := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    simp only [List.mem_cons,not_or] at hw
    rw [show i :: w = [i] ++ w from rfl,child_app,alt_app,ih hw.2]
    have he : alt (child P x [i]) = 0 := by
      rcases (by decide : ∀ j : Letter, 0 ≠ j → j=1 ∨ j=2) i hw.1 with rfl|rfl <;>
        cases x <;> simp [child,h.one,h.two,stripe,alt]
    simp [he]

theorem Shape.rule {v : W} (h : Shape P) (hw : 0 ∉ v) (hp : parity v = false) (x : Bool) :
    2*wt (child P x v) = 4*sign x (alt v) - wt v ∧
    2*(child P x v).length = 2*v.length + (wt v : Int) := by
  match v with
  | [] => cases x <;> simp [wt,child,sign,stripe,alt]
  | [i] => simp at hp
  | i :: j :: v =>
    simp only [List.mem_cons,not_or] at hw
    simp only [parity_cons,Bool.not_not] at hp
    obtain ⟨hl,hr⟩ := Shape.rule h hw.2.2 hp x
    have hi : i=1 ∨ i=2 := (by decide : ∀ a : Letter, 0 ≠ a → a=1 ∨ a=2) _ hw.1
    have hj : j=1 ∨ j=2 := (by decide : ∀ a : Letter, 0 ≠ a → a=1 ∨ a=2) _ hw.2.1
    have hpair : parity ([i,j].flatMap P) = false :=
      h.core.eq (by simp [hw.1,hw.2.1]) |>.trans (by simp)
    have he : 2*wt (child P x [i,j]) = 4*sign x (alt [i,j]) - wt [i,j] ∧
        2*(child P x [i,j]).length = 4 + (wt [i,j] : Int) := by
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> cases x <;>
        simp only [child,List.flatMap_cons,List.flatMap_nil,h.one,h.two] <;> decide
    rw [show i :: j :: v = [i,j] ++ v from rfl,child_app,hpair,Bool.xor_false,
      wt_append,wt_append,alt_app,List.length_append,List.length_append]
    simp only [List.length_cons,List.length_nil,parity_cons,parity_nil,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,ite_false]
    cases x <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] at * <;> omega

theorem Shape.identity (h : Shape P) (hw : 0 ∉ w) (hk : wt w = 0) (hd : alt w = 0) :
    Realizes P (w.flatMap P) zero := by
  have aux (w : W) (hw : 0 ∉ w) (hk : wt w = 0) (hd : alt w = 0) (xs) :
      (run P (w.flatMap P) xs).length ≤ 3*w.length ∧
      parity (run P (w.flatMap P) xs) = false := by
    have hp : parity w = false := by
      have := counts hw; unfold wt at hk; simp [parity]; omega
    induction xs generalizing w with
    | nil =>
      have small (u : W) (hu : 0 ∉ u) : (u.flatMap P).length ≤ 3*u.length := by
        induction u with
        | nil => simp
        | cons i u ih =>
          simp only [List.mem_cons,not_or] at hu
          have ha := ih hu.2
          have hi : (P i).length ≤ 3 := by
            rcases (by decide : ∀ j : Letter, 0 ≠ j → j=1 ∨ j=2) i hu.1 with rfl|rfl <;>
              simp [h.one,h.two]
          rw [List.flatMap_cons,List.length_append,List.length_cons]; omega
      rw [run,h.core.eq hw]
      exact ⟨small _ hw,hp⟩
    | cons x xs ih =>
      obtain ⟨hh,hl⟩ := h.rule hw hp x
      have he : sign x (alt w) = 0 := by simp [hd,sign]
      have hv : (child P x w).length = w.length := by omega
      have hpa : parity (child P x w) = false := by simpa [parity,hv] using hp
      rw [run,sweep_stripe]
      have hi := ih _ (h.child_lower x w) (by omega) (h.alt_lower hw x) hpa
      rw [hv] at hi
      exact hi
  exact ⟨⟨_,fun xs => (aux _ hw hk hd xs).1⟩,fun xs => (aux _ hw hk hd xs).2⟩


theorem Shape.halve (h : Shape P) (hw : 0 ∉ w) (ha : alt w = 0)
    (ht : Realizes P (w.flatMap P) zero) : wt w = 0 := by
  generalize he : (wt w).natAbs = n
  induction n using Nat.strongRecOn generalizing w with
  | ind n ih =>
    by_cases hz : wt w = 0
    · exact hz
    have hp : parity w = false := (h.core.eq hw).symm.trans (ht.2 [])
    have hh := (h.rule hw hp false).1
    rw [ha,show sign false 0 = 0 from rfl] at hh
    have hs := realizes_step ht false
    rw [sweep_stripe] at hs
    have := ih _ (show (wt (child P false w)).natAbs < n by omega)
      (h.child_lower _ _) (h.alt_lower hw false) hs rfl
    omega

theorem Shape.required (h : Shape P) (hw : 0 ∉ w) (ht : Realizes P (w.flatMap P) zero) :
    alt w = 0 ∧ wt w = 0 := by
  have hp : parity w = false := (h.core.eq hw).symm.trans (ht.2 [])
  have zero_child (x : Bool) : wt (child P x w) = 0 := by
    have hs := realizes_step ht x
    rw [sweep_stripe] at hs
    exact h.halve (h.child_lower _ _) (h.alt_lower hw x) hs
  have hx := (h.rule hw hp false).1
  have hy := (h.rule hw hp true).1
  rw [zero_child] at hx hy
  simp [sign] at hx hy
  omega

/-- A product contributes either the given coordinates or their exchange
with independent signs. Its coefficient matrix is a sum of signed
permutation matrices, one per copy of the source token. -/
theorem Shape.matrix (h : Shape P) (u : W) :
    let x := alt (stripe false (P 0))
    let y := alt (stripe true (P 0))
    ∃ a b c d : Int, a % 2 = d % 2 ∧ b % 2 = c % 2 ∧
      (a+b) % 2 = (u.count 0 : Int) % 2 ∧
      alt (child P false u) = a*x + b*y ∧ alt (child P true u) = c*x + d*y := by
  dsimp only
  induction u with
  | nil => exact ⟨0,0,0,0,rfl,rfl,rfl,by simp [child,stripe,alt],by simp [child,stripe,alt]⟩
  | cons i u ih =>
    obtain ⟨a,b,c,d,had,hbc,hp,ha,hb⟩ := ih
    by_cases hi : i = 0
    · rw [hi,List.count_cons_self]
      have eq (z) : alt (child P z (0::u)) = alt (stripe z (P 0)) +
          if parity (stripe z (P 0)) then -alt (child P z u) else alt (child P z u) := by
        rw [child,List.flatMap_cons,st,h.even,Bool.xor_false,alt_app]; rfl
      rw [eq,eq,ha,hb]
      have ph : parity (stripe false (P 0)) = parity (stripe true (P 0)) := by
        have hlo := stripe_lengths (P 0)
        have he := h.even
        simp [parity] at he ⊢
        omega
      rw [ph]
      cases parity (stripe true (P 0))
      · exact ⟨1+a,b,c,1+d,by omega,hbc,by omega,by rw [Int.add_mul]; simp; omega,
          by rw [Int.add_mul]; simp; omega⟩
      · exact ⟨1-a,-b,-c,1-d,by omega,by omega,by omega,
          by rw [Int.sub_mul,Int.neg_mul]; simp; omega,
          by rw [Int.neg_mul,Int.sub_mul]; simp; omega⟩
    · have hn : 0 ∉ [i] := by simp [Ne.symm hi]
      have eq (z) : alt (child P z (i::u)) =
          if parity (child P z [i]) then -alt (child P (!z) u) else alt (child P (!z) u) := by
        rw [show i :: u = [i] ++ u from rfl,child_app,alt_app,h.alt_lower hn z,h.core.eq hn]
        simp
      rw [List.count_cons_of_ne hi,eq,eq,Bool.not_false,Bool.not_true,ha,hb]
      cases parity (child P false [i]) <;> cases parity (child P true [i])
      · exact ⟨c,d,a,b,by omega,by omega,by omega,rfl,rfl⟩
      · exact ⟨c,d,-a,-b,by omega,by omega,by omega,rfl,
          by simp only [ite_true,Int.neg_mul]; omega⟩
      · exact ⟨-c,-d,a,b,by omega,by omega,by omega,
          by simp only [ite_true,Int.neg_mul]; omega,rfl⟩
      · exact ⟨-c,-d,-a,-b,by omega,by omega,by omega,
          by simp only [ite_true,Int.neg_mul]; omega,
          by simp only [ite_true,Int.neg_mul]; omega⟩


private theorem matrix_zero (a b c d x y : Int)
    (had : a % 2 = d % 2) (hbc : b % 2 = c % 2) (hp : (a+b) % 2 = 1)
    (h₀ : 0 = a*x+b*y) (h₁ : 0 = c*x+d*y) : x = 0 ∧ y = 0 := by
  have ne : a*d-b*c ≠ 0 := by
    intro he
    have q : a*d%2 = b*c%2 := congrArg (fun z : Int => z%2) (show a*d = b*c by omega)
    rw [Int.mul_emod,Int.mul_emod b c,← had,← hbc] at q
    rcases (show a%2=0 ∨ a%2=1 by omega) with ha|ha <;>
      rcases (show b%2=0 ∨ b%2=1 by omega) with hb|hb <;> simp [ha,hb] at q <;> omega
  have ex : (a*d-b*c)*x = 0 := by
    have g₀ := congrArg (fun z:Int => d*z) h₀
    have g₁ := congrArg (fun z:Int => b*z) h₁
    simp only [Int.mul_add,Int.mul_zero,← Int.mul_assoc] at g₀ g₁
    rw [Int.mul_comm d a,Int.mul_comm d b] at g₀
    rw [Int.sub_mul]; omega
  have ey : (a*d-b*c)*y = 0 := by
    have g₀ := congrArg (fun z:Int => c*z) h₀
    have g₁ := congrArg (fun z:Int => a*z) h₁
    simp only [Int.mul_add,Int.mul_zero,← Int.mul_assoc] at g₀ g₁
    rw [Int.mul_comm c a,Int.mul_comm c b] at g₀
    rw [Int.sub_mul]; omega
  exact ⟨(Int.mul_eq_zero.mp ex).resolve_left ne,(Int.mul_eq_zero.mp ey).resolve_left ne⟩

theorem Shape.negative (h : Shape P)
    (hd : ¬(alt (stripe false (P 0)) = 0 ∧ alt (stripe true (P 0)) = 0)) : HasClass P .I := by
  apply OddPair.no_odd
  intro u hu
  have hz (x) : alt (child P x u) = 0 := by
    have hs := realizes_step hu x
    rw [sweep_stripe] at hs
    exact (h.required (h.child_lower x u) hs).1
  obtain ⟨a,b,c,d,had,hbc,hp,h₀,h₁⟩ := h.matrix u
  rw [hz] at h₀ h₁
  have := h.core.count hu
  by_cases hi : u.length % 2 = 0
  · exact hi
  exact (hd (matrix_zero _ _ _ _ _ _ had hbc (by omega) h₀ h₁)).elim

private def Can (k d : Int) : Prop := ∃ v : W, 0 ∉ v ∧ parity v = false ∧ wt v = k ∧ alt v = d

private theorem Can.plus {k d a b : Int} (hx : Can k d) (hy : Can a b) : Can (k+a) (d+b) := by
  obtain ⟨u,hu,hp,rfl,rfl⟩ := hx
  obtain ⟨v,hv,he,rfl,rfl⟩ := hy
  exact ⟨u++v,by simp [hu,hv],by simp [parity_append,hp,he],wt_append _ _,by simp [alt_app,hp]⟩

private theorem Can.times {k d : Int} (hx : Can k d) (n : Nat) : Can (n*k) (n*d) := by
  induction n with
  | zero => exact ⟨[],by decide,rfl,by simp [wt],by simp [alt]⟩
  | succ n ih => simpa [Int.add_mul] using ih.plus hx

private theorem all_pairs (k d : Int) : Can (2*k) d := by
  have h1 : Can 2 0 := ⟨[1,1],by decide,rfl,by decide,by decide⟩
  have h2 : Can (-2) 0 := ⟨[2,2],by decide,rfl,by decide,by decide⟩
  have h3 : Can 0 1 := ⟨[2,1],by decide,rfl,by decide,by decide⟩
  have h4 : Can 0 (-1) := ⟨[1,2],by decide,rfl,by decide,by decide⟩
  obtain ⟨u,hu,hp,ha,hb⟩ := ((h1.times k.toNat).plus (h2.times (-k).toNat)).plus
    ((h3.times d.toNat).plus (h4.times (-d).toNat))
  exact ⟨u,hu,hp,by omega,by omega⟩


theorem Shape.positive (h : Shape P)
    (hd : alt (stripe false (P 0)) = 0 ∧ alt (stripe true (P 0)) = 0) : HasClass P .II := by
  have h4 : TokenLength P zero 4 :=
    ⟨[1,1,2,2],rfl,h.identity (by decide) (by decide) (by decide)⟩
  let m := wt (stripe false (P 0))
  let n := wt (stripe true (P 0))
  have he : (n-m)%4 = 0 := by
    have h₁ := alt_even (stripe false (P 0))
    have h₂ := alt_even (stripe true (P 0))
    have hu := counts (w := stripe false (P 0)) (fun h' => h.closed (Terminal.stripe_sub _ _ _ h'))
    have hv := counts (w := stripe true (P 0)) (fun h' => h.closed (Terminal.stripe_sub _ _ _ h'))
    have := stripe_lengths (P 0)
    have hh := h.even
    simp [parity] at hh
    unfold m n wt
    omega
  obtain ⟨v,hv,hp,hk,ha⟩ := all_pairs ((m+n)/2) ((n-m)/4)
  refine h.core.success h4 (u := 0::v) ?_ ?_
  · rw [List.length_cons]; simp [parity] at hp; omega
  have hr : parity ((0 :: v).flatMap P) = false := by
    rw [List.flatMap_cons,parity_append,h.even,h.core.eq hv,hp]; rfl
  refine realizes_iff.mpr ⟨hr,fun x => ?_⟩
  rw [sweep_stripe]
  apply h.identity
  · exact h.child_lower x _
  · rw [List.flatMap_cons,st,h.even,Bool.xor_false,wt_append]
    change wt (stripe x (P 0)) + wt (child P x v) = 0
    have hx := (h.rule hv hp x).1
    cases x <;> simp only [sign,ite_true,Bool.false_eq_true,ite_false] at hx <;> omega
  · rw [List.flatMap_cons,st,h.even,Bool.xor_false,alt_app]
    have hx : alt (stripe x (v.flatMap P)) = 0 := h.alt_lower hv x
    cases x <;> simp [hx,hd]

def classify (P : Rules) : Label :=
  if alt (stripe false (P 0)) = 0 ∧ alt (stripe true (P 0)) = 0 then .II else .I

theorem classify_correct (h : Shape P) : HasClass P (classify P) := by
  unfold classify
  split
  next hd => exact h.positive hd
  next hd => exact h.negative hd

end ClockSpectra.Middle

