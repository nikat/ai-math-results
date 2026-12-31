import MSSC.PackDecode
import MSSC.PackConcat
import MSSC.ChooseMass

/-! Separate the words with a given number of switches. The common
leg is permuted independently in each word only after interpolation. -/
namespace MSSC.Pack
open Covering.Quota

variable {X Y Z A B C I J K U V W : Type} {m n p r s h : Nat}
  {S : X → Y → Z → Int} {T : A → B → C → Int}
  {P : I → J → K → Int} {Q : U → V → W → Int}

def Family.append (D : Family r (power S n) T) (E : Family s S P)
    (R : Select (pair T P) Q) : Family (r*s) (power S (n+1)) Q :=
  ((D.both E).select R).source (Select.pop S n) (Select.extend S n).a
    (fun x y z => by
      change power S (n+1) x (glue y.1 (fun _ => y.2)) (glue z.1 (fun _ => z.2)) = _
      rw [power,Tensor.product_add n 1]
      simp only [glue_left,glue_right,Tensor.product,Int.one_mul]
      rfl)

def fullSelect (S : X → Y → Z → Int) (T : A → B → C → Int) (m n : Nat) :
    Select (pair (pair (power S m) (power T n)) S) (pair (power S (m+1)) (power T n)) :=
  (((Select.assoc ..).thenSel ((Select.refl _).both (Select.switch ..))).thenSel
    (Select.unassoc ..)).thenSel ((Select.extend ..).both (Select.refl _))

def switchSelect (S : X → Y → Z → Int) (T : A → B → C → Int) (m n : Nat) :
    Select (pair (pair (power S m) (power T n)) T) (pair (power S m) (power T (n+1))) :=
  (Select.assoc ..).thenSel ((Select.refl _).both (Select.extend ..))

def count (c n h : Nat) := ways n h * (c+1)^(n-h)

theorem count_zero (c n : Nat) : count c n 0 = (c+1)^n := by simp [count]

theorem count_top (c n : Nat) : count c n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [count,ways_succ,(ways_zero n (n+1)).mpr (by omega),Nat.zero_add,
      Nat.sub_self,Nat.pow_zero,Nat.mul_one] at ih ⊢
    exact ih

theorem count_succ (c n h : Nat) (le : h < n) :
    count c (n+1) (h+1) = count c n (h+1) * (c+1) + count c n h * 1 := by
  have e : n-h = n-(h+1)+1 := by omega
  simp only [count,ways_succ,Nat.succ_sub_succ_eq_sub,Nat.add_mul,Nat.mul_one,Nat.mul_assoc]
  rw [← Nat.pow_succ,e]

namespace Exchange
variable {a b c d : Nat}

def keep (a b c d : Nat) : Family (c+1) (target a b c d) (mulForm a b) where
  a := fun _ => id
  b := fun i y => .inl (i,y)
  c := fun i z => .inl (i,z)
  diagonal := by simp [target]
  off := by intro i j ne; simp [target,ne]

def turn (a b c d : Nat) : Family 1 (target a b c d) (flip (mulForm a d)) where
  a := fun _ => id
  b := fun _ => Sum.inr
  c := fun _ => Sum.inr
  diagonal := fun _ _ _ _ => rfl
  off := by intro i j h; exact False.elim (h (Subsingleton.elim ..))

theorem glue_last (f : Fin n → X) (g : Fin 1 → X) : glue f g (Fin.last n) = g 0 :=
  glue_right f g 0

def words (a b c d n h : Nat) (le : h ≤ n) :
    Family (count c n h) (power (target a b c d) n)
      (pair (power (mulForm a b) (n-h)) (power (flip (mulForm a d)) h)) := by
  induction n generalizing h with
  | zero =>
    have : h = 0 := by omega
    subst h
    exact (Family.one _).select
      ⟨fun _ => Fin.elim0,fun _ => Fin.elim0,fun _ => Fin.elim0,by intros; rfl⟩
  | succ n ih =>
    cases h with
    | zero =>
      rw [count_zero,Nat.pow_succ,← count_zero]
      exact (ih 0 (Nat.zero_le _)).append (keep a b c d) (fullSelect _ _ n 0)
    | succ h =>
      by_cases e : h = n
      · subst h
        rw [count_top]
        have p := (ih n (Nat.le_refl _)).append (turn a b c d)
          (switchSelect _ _ (n-n) n)
        rw [count_top] at p
        rw [Nat.sub_self] at p ⊢
        exact p
      have lt : h < n := by omega
      rw [count_succ c n h lt,Nat.succ_sub_succ_eq_sub]
      let u := (ih (h+1) lt).append (keep a b c d)
        (fullSelect _ _ (n-(h+1)) (h+1))
      have cut : n-h=n-(h+1)+1 := by omega
      have ihh := ih h (by omega)
      rw [cut] at ihh ⊢
      let v := ihh.append (turn a b c d) (switchSelect _ _ (n-(h+1)+1) h)
      apply u.merge v
      · intro i j x y z
        simp only [u,v,Family.append,Family.source,Select.pop,Select.thenSel,
          Select.split,Select.both,Function.comp_apply,Prod.map,Select.single,
          Family.select,Family.both,keep,turn,power,Tensor.product]
        simp [glue_last,target]
      · intro i j x y z
        simp only [u,v,Family.append,Family.source,Select.pop,Select.thenSel,
          Select.split,Select.both,Function.comp_apply,Prod.map,Select.single,
          Family.select,Family.both,keep,turn,power,Tensor.product]
        simp [glue_last,target]

end Exchange
end MSSC.Pack
