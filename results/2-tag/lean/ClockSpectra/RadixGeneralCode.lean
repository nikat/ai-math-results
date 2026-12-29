import ClockSpectra.RadixGeneralRing
import ClockSpectra.Profile
import ClockSpectra.BinaryBase

/-! Prefix arithmetic with complemented and interleaved bits. -/
namespace ClockSpectra.RadixGeneral
open Profile
abbrev W := List (Fin 3)
abbrev Bits := List Bool
def digit : Bool → D
  | true => 0
  | false => 1
def code : Bits → D
  | [] => 0
  | x::xs => digit x + pi * code xs

def Cong (n : Nat) (a b : D) : Prop := ∃ t, a = b + power pi n * t
namespace Cong
variable {n : Nat} {x y z u v : D}

theorem all (x y : D) : Cong 0 x y := ⟨x-y,by rw [power];dsolve⟩
theorem refl (n) (x : D) : Cong n x x := ⟨0,by dsolve⟩
theorem symm (h : Cong n x y) : Cong n y x := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨-t,by dsolve⟩
theorem trans (h : Cong n x y) (e : Cong n y z) : Cong n x z := by
  obtain ⟨t,rfl⟩ := h
  obtain ⟨u,rfl⟩ := e
  exact ⟨u+t,by dsolve⟩
theorem add (h : Cong n x y) (e : Cong n u v) : Cong n (x+u) (y+v) := by
  obtain ⟨t,rfl⟩ := h
  obtain ⟨s,rfl⟩ := e
  exact ⟨t+s,by dsolve⟩
theorem sub (h : Cong n x y) (e : Cong n u v) : Cong n (x-u) (y-v) := by
  obtain ⟨t,rfl⟩ := h
  obtain ⟨s,rfl⟩ := e
  exact ⟨t-s,by dsolve⟩
theorem mul (h : Cong n x y) (u : D) : Cong n (u*x) (u*y) := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨u*t,by dsolve⟩
theorem succ (h : Cong n x y) : Cong (n+1) (pi*x) (pi*y) := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨t,by rw [power];dsolve⟩

theorem eq (h : ∀ n, Cong (n+1) x y) : x=y := by
  have shift (n : Nat) : power pi (n+n) = ⟨(2:Int)^n,0⟩ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show n+1+(n+1)=n+n+1+1 by omega,power,power,ih,Int.pow_succ]
      dsolve
  have both (n : Nat) :
      (2:Int)^(n+1) ∣ x.a-y.a ∧ (2:Int)^(n+1) ∣ x.b-y.b := by
    obtain ⟨t,ht⟩ := h (n+1+n)
    rw [show n+1+n+1 = n+1+(n+1) by omega,shift (n+1)] at ht
    rw [ht]
    exact ⟨⟨t.a,by simp;omega⟩,⟨t.b,by simp;omega⟩⟩
  have eq' (p q : Int) (he : ∀ n : Nat, (2:Int)^(n+1) ∣ p-q) : p=q := by
    have hz : p-q=0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (he (p-q).natAbs)
      rw [Int.natAbs_pow]
      exact Nat.lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
    omega
  exact D.ext (eq' _ _ fun n => (both n).1) (eq' _ _ fun n => (both n).2)
end Cong

theorem zeros (n : Nat) : code (List.replicate n true) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,code,digit,ih];dsolve

def applyW (P : Rules) (w : W) := feed P (w.flatMap P)
theorem append (P : Rules) (u v : W) (p : Bits) :
    applyW P (u ++ v) p = applyW P v (applyW P u p) := by
  unfold applyW
  rw [List.flatMap_append]
  induction p generalizing u v with
  | nil => rfl
  | cons x p ih =>
    rw [feed,parity_append,sweep_append,feed,feed,Bool.xor_assoc]
    rw [sweep_stripe,sweep_stripe]
    exact congrArg (List.cons _) (ih _ _)

theorem leaf (P : Rules) (i : Fin 3) (x : Bool) (p : Bits) :
    applyW P [i] (x::p) =
      (x ^^ parity (P i)) :: applyW P (stripe x (P i)) p := by
  simp [applyW,feed,sweep_stripe]

theorem nil (P : Rules) (p : Bits) : applyW P [] p = p := by
  unfold applyW
  rw [List.flatMap_nil]
  induction p with
  | nil => rfl
  | cons x xs ih => simp [feed,sweep,ih]

theorem idWord {P : Rules} {w : W} (h : Realizes P (w.flatMap P) zero)
    (p : Bits) : applyW P w p = p := by
  unfold applyW
  induction p generalizing w with
  | nil => rfl
  | cons x p ih =>
    have hp : parity (w.flatMap P) = false := h.2 []
    have hh := realizes_step h x
    rw [sweep_stripe] at hh
    rw [feed,hp,Bool.xor_false,sweep_stripe]
    exact congrArg (List.cons _) (ih hh)

@[simp] theorem app_length (P : Rules) (w : W) (p : Bits) :
    (applyW P w p).length = p.length := feed_length _ _ _

def low (w : W) : D := ⟨w.count 1,w.count 2⟩
theorem low_append (u v : W) : low (u++v) = low u + low v := by
  simp [low,List.count_append]; rfl

structure Shape (P : Rules) : Prop where
  copies : (P 0).count 0 = 2
  pos : 2 < (P 0).length
  left : P 1 = [2]
  right : P 2 = [1,1]

variable {P : Rules}
theorem Shape.lower (h : Shape P) (p : Bits) :
    Cong p.length (code (applyW P [1] p)) (code p + 1) ∧
    Cong p.length (code (applyW P [2] p)) (code p + pi) := by
  induction p with
  | nil => exact ⟨Cong.all _ _,Cong.all _ _⟩
  | cons x p ih =>
    constructor
    · cases x
      · rw [leaf,h.left]
        change Cong (p.length+1) (digit true + pi * code (applyW P [2] p))
          ((digit false + pi * code p)+1)
        rw [digit,digit]
        obtain ⟨t,ht⟩ := ih.2
        exact ⟨t,by rw [ht,power]; dsolve⟩
      · rw [leaf,h.left]
        change Cong (p.length+1) (digit false + pi * code (applyW P [] p))
          ((digit true + pi * code p)+1)
        rw [digit,digit,nil, show (1:D)+pi*code p = 0+pi*code p+1 by dsolve]
        exact Cong.refl _ _
    · have hh (b : Bool) : applyW P [2] (b::p) = b :: applyW P [1] p := by
        rw [leaf,h.right]; cases b <;> rfl
      rw [hh,code,code,List.length_cons]
      obtain ⟨t,ht⟩ := ih.1
      exact ⟨t,by rw [ht,power];dsolve⟩

theorem Shape.lower_word (h : Shape P) (w : W) (hw : 0 ∉ w) (p : Bits) :
    Cong p.length (code (applyW P w p)) (code p + low w) := by
  induction w generalizing p with
  | nil =>
    rw [nil,show code p+low [] = code p by change code p+0 = _; dsolve]
    exact Cong.refl _ _
  | cons i w ih =>
    rw [show i::w=[i]++w from rfl,append,low_append]
    have he := ih (fun h' => hw (by simp [h'])) (applyW P [i] p)
    rw [app_length] at he
    have a : Cong p.length (code (applyW P [i] p)) (code p + low [i]) := by
      match i with
      | 0 => exact False.elim (hw (by simp))
      | 1 => exact (h.lower p).1
      | 2 => exact (h.lower p).2
    rw [show code p+(low [i]+low w) = code p+low [i]+low w by dsolve]
    exact he.trans (a.add (Cong.refl _ _))

end ClockSpectra.RadixGeneral
