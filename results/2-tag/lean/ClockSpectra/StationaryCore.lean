import ClockSpectra.StationaryDescent
import ClockSpectra.PumpList
import ClockSpectra.Interleaving

/-!
Linear statistics on token words. The local tests are on productions or
stripes of productions. The latter option starts the contraction on the
first sections and needs no special treatment of repeated letters.
-/
namespace ClockSpectra.Stationary
open Profile Pump
abbrev Vector := Int × Int × Int
def atIndex (f : Vector) : Fin 3 → Int
  | 0 => f.1
  | 1 => f.2.1
  | 2 => f.2.2

def sum (f : Vector) : W → Int
  | [] => 0
  | i :: w => atIndex f i + sum f w

structure Cert where
  f : Vector
  g : Vector
  t : Int
  d : Int
  a : Int
  b : Int
  h : Int
  p : Int
  q : Int

def child (P : Rules) (x : Bool) (w : W) := stripe x (w.flatMap P)
def IdWord (P : Rules) (w : W) := Realizes P (w.flatMap P) zero
def Later (P : Rules) (w : W) := ∃ x u, w = child P x u
abbrev Balanced (f : Vector) (a : Int) (w : W) : Prop :=
  sum f (stripe false w) - sum f (stripe true w) = if parity w then a else 0

abbrev Local (P : Rules) (c : Cert) : Prop :=
  ∀ i : Fin 3, sum c.f (P i) = atIndex c.g i ∧
    sum c.g (P i) = -c.t * atIndex c.g i - c.d * atIndex c.f i ∧
    c.h ∣ 1 + c.p * atIndex c.f i + c.q * atIndex c.g i

abbrev Stage (P : Rules) (c : Cert) : Prop :=
  (c.d = 1 ∧ ∀ i, Balanced c.f c.a (P i)) ∨
  (c.d = 2 ∧ (c.t = 1 ∨ c.t = 2) ∧ ∀ i x,
    Balanced c.f c.a ((stripe x (P i)).flatMap P) ∧
    Balanced c.g c.b ((stripe x (P i)).flatMap P))

abbrev Valid (P : Rules) (c : Cert) : Prop :=
  1 < c.h ∧ Local P c ∧ Stage P c

variable {P : Rules} {c : Cert} {w : W}

theorem child_id (hw : IdWord P w) (x : Bool) : IdWord P (child P x w) := by
  unfold IdWord child
  rw [← sweep_stripe]
  exact realizes_step hw x

theorem sum_append (f : Vector) (u v : W) : sum f (u ++ v) = sum f u + sum f v := by
  induction u with
  | nil => simp [sum]
  | cons i u ih => simp [sum,ih,Int.add_assoc]

theorem stripe_append (x : Bool) (u v : W) :
    stripe x (u ++ v) = stripe x u ++ stripe (x ^^ parity u) v := by
  induction u generalizing x with
  | nil => simp [stripe]
  | cons i u ih => cases x <;> simp [stripe,ih]

theorem balanced_append {u v : W} {f : Vector} {a : Int}
    (hu : Balanced f a u) (hv : Balanced f a v) : Balanced f a (u ++ v) := by
  unfold Balanced at *
  rw [stripe_append,stripe_append,sum_append,sum_append,parity_append]
  cases h : parity u <;> cases h' : parity v <;>
    simp [h,h'] at hu hv ⊢ <;> omega

theorem balanced_first {f : Vector} {a : Int}
    (h : ∀ i, Balanced f a (P i)) (w : W) : Balanced f a (w.flatMap P) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [List.flatMap_cons]; exact balanced_append (h i) ih

theorem balanced_later {f : Vector} {a : Int}
    (h : ∀ i x, Balanced f a ((stripe x (P i)).flatMap P)) (hw : Later P w) :
    Balanced f a (w.flatMap P) := by
  obtain ⟨x,u,rfl⟩ := hw
  unfold child
  induction u generalizing x with
  | nil => rfl
  | cons i u ih =>
    rw [List.flatMap_cons,stripe_append,List.flatMap_append]
    exact balanced_append (h i _) (ih _)

theorem equal {f : Vector} {a : Int}
    (h : Balanced f a (w.flatMap P)) (hw : IdWord P w) :
    sum f (child P false w) = sum f (child P true w) := by
  unfold Balanced at h
  rw [show parity (w.flatMap P) = false from hw.2 []] at h
  unfold child
  simp at h; omega

theorem split_sum (f : Vector) (w : W) :
    sum f (stripe false w) + sum f (stripe true w) = sum f w := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [stripe,sum]; omega

theorem split (hc : Local P c) (w : W) :
    sum c.f (child P false w) + sum c.f (child P true w) = sum c.g w ∧
    sum c.g (child P false w) + sum c.g (child P true w) =
      -c.t * sum c.g w - c.d * sum c.f w := by
  unfold child
  rw [split_sum,split_sum]
  induction w with
  | nil => simp [sum]
  | cons i w ih =>
    rw [List.flatMap_cons,sum_append,sum_append,(hc i).1,(hc i).2.1,ih.1,ih.2,
      sum,sum,Int.mul_add,Int.mul_add]
    exact ⟨rfl,by omega⟩

theorem divides (hc : Local P c) (w : W) :
    c.h ∣ (w.length : Int) + c.p * sum c.f w + c.q * sum c.g w := by
  induction w with
  | nil => simp [sum]
  | cons i w ih =>
    have e := Int.dvd_add (hc i).2.2 ih
    simp only [List.length_cons,Int.natCast_add,Int.natCast_one,sum,Int.mul_add]
    rw [show (w.length : Int) + 1 + (c.p * atIndex c.f i + c.p * sum c.f w) +
      (c.q * atIndex c.g i + c.q * sum c.g w) =
      1 + c.p * atIndex c.f i + c.q * atIndex c.g i +
        ((w.length : Int) + c.p * sum c.f w + c.q * sum c.g w) by omega]
    exact e

theorem vanishes (hc : Valid P c) (hw : IdWord P w) :
    sum c.f w = 0 ∧ sum c.g w = 0 := by
  rcases hc with ⟨_,hc,⟨hd,hf⟩|⟨hd,ht,hfg⟩⟩
  · let H : Family := fun x y => ∃ u, IdWord P u ∧ sum c.f u = x ∧ sum c.g u = y
    apply lattice H c.t _ _ _ ⟨w,hw,rfl,rfl⟩
    rintro _ _ ⟨u,hu,rfl,rfl⟩
    have he := equal (balanced_first hf u) hu
    have hs := split hc u
    rw [hd,Int.one_mul] at hs
    refine ⟨_,_,_,⟨_,child_id hu false,rfl,rfl⟩,
      ⟨_,child_id hu true,he.symm,rfl⟩,?_,hs.2⟩
    omega
  · let H : Family := fun x y =>
      ∃ u, IdWord P u ∧ Later P u ∧ sum c.f u = x ∧ sum c.g u = y
    have step : ∀ a b, H a b → ∃ x y, H x y ∧ 2*x = b ∧ 2*y = -c.t*b - 2*a := by
      rintro _ _ ⟨u,hu,hl,rfl,rfl⟩
      have he := equal (balanced_later (fun i x => (hfg i x).1) hl) hu
      have he' := equal (balanced_later (fun i x => (hfg i x).2) hl) hu
      have hs := split hc u
      rw [hd] at hs
      refine ⟨_,_,⟨_,child_id hu false,⟨false,u,rfl⟩,rfl,rfl⟩,?_,?_⟩ <;> omega
    have vanish (x : Bool) := contraction H c.t ht step _ _
      ⟨_,child_id hw x,⟨x,w,rfl⟩,rfl,rfl⟩
    have hs := split hc w
    rw [hd,(vanish false).1,(vanish true).1,(vanish false).2,(vanish true).2] at hs
    have hg : sum c.g w = 0 := by omega
    rw [hg,Int.mul_zero] at hs
    omega

theorem valid_sound (hc : Valid P c) : HasClass P .I := by
  have multiple (n : Nat) (hn : TokenLength P zero n) : c.h ∣ (n : Int) := by
    obtain ⟨w,rfl,hw⟩ := hn
    have hh := vanishes hc hw
    simpa [hh.1,hh.2] using divides hc.2.1 w
  intro m
  constructor
  · intro hm
    by_cases h : m = zero
    · subst m; exact fun _ => rfl
    obtain ⟨n,hn,hn'⟩ := (pulse_iff_consecutive P).mp (spectrum_pulse hm h)
    have hd : c.h ∣ (1 : Int) := by
      have e := Int.dvd_sub (multiple _ hn') (multiple _ hn)
      rw [show ((n+1 : Nat) : Int) - (n : Int) = 1 by omega] at e
      exact e
    have hpos := hc.1
    have := Int.le_of_dvd (by decide : (0 : Int) < 1) hd
    omega
  · intro hm
    rw [show m = zero from funext hm]
    exact spectrum_zero P

end ClockSpectra.Stationary
