import ClockSpectra.EqualAffineCentral

/-!
# Returning from the central quotient to positive spellings

A central torsion identity produces a true signed identity whose
length is determined up to sign. The circumference is odd, so three
doublings can be cancelled modulo its length.
-/
namespace ClockSpectra.EqualAffine.Relation
open Same Word
variable {P : Rules} {n : Nat} {d : Inverse P}

def qpow (a : Q d) : Nat → Q d
  | 0 => 1
  | k+1 => qpow a k * a

def copies (v : Word) : Nat → Word
  | 0 => 1
  | k+1 => copies v k * v

theorem image_copies (d : Inverse P) (v : Word) (k : Nat) :
    image d (copies v k) = qpow (image d v) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [copies,image_cat,ih,qpow]

theorem copies_Z (d : Inverse P) (k : Nat) :
    ev P (copies (Z P) k) = id ∧ area (copies (Z P) k) = k*(16*delta P) := by
  induction k with
  | zero => exact ⟨ev_one _,by simp [copies,show (1:Word)=t 0 by rfl,area]⟩
  | succ k ih =>
    rw [copies,ev_cat,ih.1,Z_true d,area_cat,ih.2,Z_area,Z_x,Z_y]
    exact ⟨rfl,by simp [Int.add_mul]⟩

theorem length_eq (d : Inverse P) (k : Nat) (ht : qpow (image d (Z P)) k = 1) :
    ∃ j : Int, Signed P id j ∧
      period P * j = -(k*(16*delta P))*(1+offset P true) := by
  let v := copies (Z P) k
  have hv : image d v = 1 := (image_copies d _ _).trans ht
  have h₀ : ev P v = id := (copies_Z d k).1
  have h₁ : area v = k*(16*delta P) := (copies_Z d k).2
  obtain ⟨_,_,z,lo,hi,ha⟩ := (same (v := 1)).mp hv
  have hz : ev P z = id := by
    funext p
    obtain ⟨a,q,rfl⟩ := split_input p
    cases a
    · simpa only [ev_one,h₀,id_eq] using lo q
    · exact hi q
  refine ⟨size P z,by rw [←hz];exact signed d z,?_⟩
  change period P * size P z = (0-area v)*(1+offset P true) at ha
  rwa [h₁,Int.zero_sub] at ha

theorem repeated {j : Int} (h : Signed P id j) (k : Nat) : Signed P id (k*j) := by
  induction k with
  | zero => simpa using Signed.unit P
  | succ k ih =>
    rw [Int.natCast_add_one,Int.add_mul,Int.one_mul]
    exact ih.mul h

theorem halve {j : Int} (ho : circumference P % 2 = 1) (h : Signed P id (2*j)) :
    Signed P id j := by
  let k := circumference P / 2 + 1
  have he : (k:Int)*2 = 1 + (circumference P : Int) := by unfold k;omega
  obtain ⟨w,hw,hd⟩ := repeated h k
  refine ⟨w,hw,?_⟩
  have ht : (circumference P : Int) ∣ (circumference P : Int)*j := Int.dvd_mul_right _ _
  have ha := Int.dvd_add hd ht
  rw [←Int.mul_assoc,he,Int.add_mul,Int.one_mul] at ha
  rwa [show (w.length:Int) - (j + (circumference P : Int)*j) +
    (circumference P : Int)*j = (w.length:Int)-j by omega] at ha

theorem finish (d : Inverse P) (hn : Level P n) (hc : common P = 1)
    (ht : qpow (image d (Z P)) (16*(period P).natAbs) = 1) : HasClass P .II := by
  have hp : period P ≠ 0 := by
    obtain ⟨k,hk⟩ := hn.first
    have h : err P ≠ 0 := by
      rw [hk]; exact Int.mul_ne_zero (Int.pow_ne_zero (by decide)) (by omega)
    have := (d.params d.vanish).2
    omega
  have ho : circumference P %2 = 1 := by
    have := d.duration d.vanish
    have := hn.diff
    unfold delta at *
    omega
  obtain ⟨j,hj,he⟩ := length_eq d _ ht
  let a := 32*delta P*(1+offset P true)
  have hh {u : Int} (h : j = 8*u) (hu : u ∣ a) : HasClass P .II := by
    rw [show j=2*(2*(2*u)) by omega] at hj
    exact hn.from_signed d.vanish hc (halve ho (halve ho (halve ho hj))) hu
  rw [Int.natCast_mul,show ((16:Nat):Int)=16 by rfl] at he
  rcases (show ((period P).natAbs : Int) = period P ∨
      ((period P).natAbs : Int) = -period P by omega) with h|h
  · apply hh (u := -a) _ (Int.neg_dvd.mpr (Int.dvd_refl _))
    apply Int.eq_of_mul_eq_mul_left hp
    rw [he,h]
    unfold a; grind
  · apply hh (u := a) _ (Int.dvd_refl _)
    apply Int.eq_of_mul_eq_mul_left hp
    rw [he,h]
    unfold a; grind

end ClockSpectra.EqualAffine.Relation

