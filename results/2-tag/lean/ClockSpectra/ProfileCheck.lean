import ClockSpectra.FiniteAction
import ClockSpectra.CapParity

/-! Soundness of class certificates on arbitrarily padded rule pairs. -/
namespace ClockSpectra.Profile
open Window

def Resolved (g : Pair) (c : Label) (d : Nat) :=
  ∀ P : Rules, P 2 = [] → profile P = g → Settled P c d

def first (g : Pair) (x : Bool) : Bool :=
  root g ((g.get x).l ++ (g.get x).r)

def lift (g : Pair) (u : Word) : Word :=
  u.flatMap (fun x => (g.get x).l ++ (g.get x).r)

def secondSum (g : Pair) (x : Bool) : Bool :=
  root g (lift g ((g.get x).l ++ (g.get x).r))

def parityTest (g : Pair) : Bool :=
  [false,true].any fun a => [false,true].any fun b => [false,true].all fun i =>
    (g.get i).root == ((a && first g i) ^^ (b && secondSum g i))

private theorem split (P : Rules) (f : List (Fin 3) → Bool) (h : f [] = false)
    (ha : ∀ u v, f (u ++ v) = (f u ^^ f v)) (w : List (Fin 3)) :
    f (w.flatMap P) = (f (sweep P false w) ^^ f (sweep P true w)) := by
  induction w with
  | nil => simp [sweep,h]
  | cons i w ih =>
    change f (P i ++ w.flatMap P) = (f (P i ++ sweep P true w) ^^ f (sweep P false w))
    rw [ha,ha,ih]
    exact (by decide : ∀ a b c : Bool, (a ^^ (b ^^ c)) = ((a ^^ c) ^^ b)) _ _ _

private theorem row_sum {P : Rules} (he : P 2 = []) (f : List (Fin 3) → Bool) (h : f [] = false)
    (ha : ∀ u v, f (u ++ v) = (f u ^^ f v)) (x : Bool) :
    f (expand P (((profile P).get x).l ++ ((profile P).get x).r)) =
      f ((P (idx x)).flatMap P) := by
  rw [proj,show ∀ a b, expand P (a ++ b) = expand P a ++ expand P b from
      fun a b => List.flatMap_append,ha,split P f h ha]
  simp only [row,trim_expand he,sweep_stripe]

private theorem lift_sum {P : Rules} (he : P 2 = []) (w : Word) :
    parity (expand P (lift (profile P) w)) = parity ((expand P w).flatMap P) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    let u := ((profile P).get x).l ++ ((profile P).get x).r
    change parity (expand P (u ++ lift (profile P) w)) =
      parity ((P (idx x) ++ expand P w).flatMap P)
    rw [show ∀ a b, expand P (a ++ b) = expand P a ++ expand P b from
      fun a b => List.flatMap_append,parity_append,ih,List.flatMap_append,parity_append,
      row_sum he parity rfl parity_append x]

theorem parity_sound {P : Rules} (he : P 2 = []) (hp : parityTest (profile P) = true) :
    Cost.obstructed P = true := by
  obtain ⟨a,ha,h⟩ := List.any_eq_true.mp hp
  obtain ⟨b,hb,h⟩ := List.any_eq_true.mp h
  refine List.any_eq_true.mpr ⟨a,ha,List.any_eq_true.mpr ⟨b,hb,List.all_eq_true.mpr ?_⟩⟩
  have h' (i : Bool) : Cost.r0 P (idx i) ==
      ((a && Cost.r1 P (idx i)) ^^ (b && Cost.r2 P (idx i))) := by
    have eq := List.all_eq_true.mp h i (by cases i <;> simp)
    unfold first secondSum at eq
    rw [← root_correct, ← root_correct,lift_sum he,
      row_sum he parity rfl parity_append,
      row_sum he (fun w => parity (w.flatMap P)) rfl
        (fun u v => by simp only [List.flatMap_append,parity_append]),proj] at eq
    exact eq
  intro i _
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · exact h' false
  · exact h' true
  · simp [Cost.r0,Cost.r1,Cost.r2,he]

theorem noSuffix {P : Rules} (he : P 2 = [])
    (h : ∀ m n, TokenLength P m n → m = zero) : Settled P .II 0 := by
  apply tests he (by decide)
  · intro t ht
    simp only [tails,List.mem_singleton] at ht
    subst t
    have et : tail nul = zero := by
      funext i
      match i with
      | 0 | 1 => rfl
      | j+2 => simp [tail,shift,Window.read,nul,zero]
    rw [et]
    exact ⟨0,by decide,identity_length_zero P⟩
  · intro t ht hn
    obtain ⟨n,hn⟩ := hn
    have h0 := congrFun (h _ _ hn) 0
    simp [probes] at ht
    rcases ht with rfl|rfl <;> exact Bool.false_ne_true h0.symm

theorem Settled.weaken {P : Rules} {c : Label} {d e : Nat} (h : Settled P c d)
    (hle : d ≤ e) : Settled P c e := by
  refine ⟨h.1,fun m hm => ?_⟩
  obtain ⟨k,hk,ha⟩ := h.2 m hm
  exact ⟨k,by omega,ha⟩

theorem by_parity {g : Pair} {d : Nat} (h : parityTest g = true) :
    Resolved g .II d := by
  intro P he eg
  subst g
  exact (noSuffix he (fun _ _ => Cost.parity_case P (parity_sound he h))).weaken (Nat.zero_le d)

def verify (g : Pair) (c : Label) (d : Nat) (S : Graph) (G : Orbit) : Bool :=
  c != .I && witnesses g S c d &&
    ((probes c).isEmpty || (G.check g &&
      (probes c).all fun t => decide (translation G.depth t ∉ G.nodes)))

theorem verify_sound {g : Pair} {c : Label} {d : Nat} {S : Graph} {G : Orbit}
    (h : verify g c d S G = true) : Resolved g c d := by
  intro P he hg
  subst g
  simp only [verify,Bool.and_eq_true,bne_iff_ne,Bool.or_eq_true,List.isEmpty_iff] at h
  obtain ⟨⟨hc,hw⟩,hh⟩ := h
  apply tests he hc (witnesses_sound he hw)
  intro t ht
  rcases hh with hn|⟨hg,hm⟩
  · simp [hn] at ht
  · exact G.excludes he hg (of_decide_eq_true (List.all_eq_true.mp hm _ ht))

end ClockSpectra.Profile
