import MSSC.AxisBuild

/-! Evaluate the three shifted tables using the permutation supplied
in registers 37, 38 and 39. Only the third traversal reverses the
class orientation. -/
namespace MSSC.RAM.Flow.AxisK
open Covering

variable {n β k H W b r i d : Nat} {f g h : Table n} {m t : Mem}
  {j : Tint} {rev : Bool}

variable {ρ : Roles}

structure Permutation (m : Mem) (ρ : Roles) : Prop where
  first : m 37 = (ρ.inv 0).val
  second : m 38 = (ρ.inv 1).val
  third : m 39 = (ρ.inv 2).val

def X (β k : Nat) (f g h : Table n) (ρ : Roles) :=
  shiftedValue β (roleX β f g k h ρ)

def Y (β k : Nat) (f g h : Table n) (ρ : Roles) :=
  shiftedValue β (roleY β f g k h ρ)

def Z (β k : Nat) (f g h : Table n) (ρ : Roles) :=
  shiftedValue β (roleZ β f g k h ρ)

structure Values (β k : Nat) (f g h : Table n) (ρ : Roles) (m : Mem) : Prop where
  left : ∀ p : Index n, m (132*2^n+p.val) = X β k f g h ρ p
  right : ∀ p : Index n, m (133*2^n+p.val) = Y β k f g h ρ p
  target : ∀ p : Index n, m (134*2^n+p.val) = Z β k f g h ρ p

def fill := Cmd.seq (build 37 false 132) (.seq (build 38 false 133) (build 39 true 134))

theorem fill_eval (s : Scale.Scaled β k f g m) (hk : k ≤ β)
    (h : Ready n β m) (p : Permutation m ρ)
    (last : Addr H W (135*2^n)) (bits : n+β+12 ≤ W) :
    ∃ t l, l ≤ 33*2^n+51 ∧ Eval H W fill m t l ∧
      Values β k f g (minima n m) ρ t ∧
      (∀ i, saved i → i < 132*2^n ∨ 135*2^n ≤ i → t i = m i) := by
  have pos := Nat.two_pow_pos n
  obtain ⟨u,a,l₁,e₁,x,fr⟩ := build_eval (d:=132) false s hk h p.first
    (by decide) (by decide) (by decide) (by decide) last bits
  obtain ⟨su,minu⟩ := fr.scaled (by decide) s
  obtain ⟨v,b,l₂,e₂,y,keep⟩ := build_eval (d:=133) false su hk (fr.ready (by decide) h)
    ((fr 38 (by decide) (by omega)).trans p.second)
    (by decide) (by decide) (by decide) (by decide) last bits
  obtain ⟨sv,minv⟩ := keep.scaled (by decide) su
  obtain ⟨t,c,l₃,e₃,z,save⟩ := build_eval (d:=134) true sv hk
    (keep.ready (by decide) (fr.ready (by decide) h))
    ((keep 39 (by decide) (by omega)).trans ((fr 39 (by decide) (by omega)).trans p.third))
    (by decide) (by decide) (by decide) (by decide) last bits
  rw [minu] at y
  rw [minv,minu] at z
  refine ⟨_,_,by omega,e₁.seq (e₂.seq e₃),⟨?_,?_,?_⟩,?_⟩
  · intro i
    exact (save _ (by unfold saved; omega) (by omega)).trans
      ((keep _ (by unfold saved; omega) (by omega)).trans (x i))
  · intro i
    exact (save _ (by unfold saved; omega) (by omega)).trans (y i)
  · exact z
  · intro i hi off
    exact (save i hi (by omega)).trans ((keep i hi (by omega)).trans (fr i hi (by omega)))

end MSSC.RAM.Flow.AxisK
