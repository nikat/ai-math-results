import MSSC.SlicePair
import MSSC.SliceJoin

/-! One fixed command contracts every tensor power of a supplied
integer factorization. No search or input-specific code is used. -/
namespace MSSC.RAM.Flow.SliceK

variable {p q r a b c d H W k w n R : Nat} {m t v : Mem} {f g : Nat → Int}

variable {s : Nat}

def contract (F : Kron.Factor p q s r) : Cmd :=
  .seq (pair F.left F.right) (.seq join (mapCmd F.out))

def cost (p q s r n : Nat) := pairCost p q r n + (9*r^n+6 + mapCost r s n)

def volume (p q s r n : Nat) := (max p (max q (max s r)))^n

def wordBound (k w n : Nat) := 6*k*n+2*w+k+n+2

def intermediate (F : Kron.Factor p q s r) (n : Nat) (f g : Nat → Int) :=
  fun i => transform F.left n f i * transform F.right n g i

theorem intermediate_bound (F : Kron.Factor p q s r)
    (hf : BoundedTape (p^n) w f) (hg : BoundedTape (q^n) w g) :
    BoundedTape (r^n) (4*F.widthConstant*n+2*w) (intermediate F n f g) := by
  obtain ⟨hp,hq,_,_,hx,hy,_⟩ := F.widthConstant_spec
  intro i hi
  have l := transform_bound F.left hp hx hf i hi
  have t := transform_bound F.right hq hy hg i hi
  unfold intermediate
  rw [Int.natAbs_mul,show 4*F.widthConstant*n+2*w =
    2*F.widthConstant*n+w+(2*F.widthConstant*n+w) by simp only [Nat.mul_assoc]; omega,
    Nat.pow_add]
  exact Nat.mul_le_mul l t

theorem front_away (j a b R n : Nat) (h : j < a ∨ a+R ≤ j) (l : j < b ∨ b+R ≤ j) :
    j < front a b n ∨ front a b n+R ≤ j := by have := front_cases a b n; omega

theorem contract_eval (F : Kron.Factor p q s r)
    (free : Quartet H W a b c d R) (cap : volume p q s r n ≤ R)
    (args : Inputs a b c d n m) (p₀ : 0 < p) (q₀ : 0 < q) (r₀ : 0 < r)
    (hf : BoundedTape (p^n) w f) (hg : BoundedTape (q^n) w g)
    (src : Tape a (p^n) f m) (other : Tape c (q^n) g m)
    (bits : wordBound F.widthConstant w n ≤ W) :
    ∃ t, Eval H W (contract F) m t (cost p q s r n) ∧
      Tape a (s^n) (transform F.out n (intermediate F n f g)) t ∧
      Kept a b c d R m t := by
  obtain ⟨hp,hq,hs,hr,hx,hy,hz⟩ := F.widthConstant_spec
  have len : m 29 = n := args.2.2.2.2.2.2
  unfold wordBound at bits
  rw [Nat.mul_assoc 6] at bits
  unfold volume at cap
  have xp : (max p r)^n ≤ R := Nat.le_trans (Nat.pow_le_pow_left (by omega) _) cap
  have yp : (max q r)^n ≤ R := Nat.le_trans (Nat.pow_le_pow_left (by omega) _) cap
  have zp : (max r s)^n ≤ R := Nat.le_trans (Nat.pow_le_pow_left (by omega) _) cap
  have rp : r^n ≤ R := Nat.le_trans (Nat.pow_le_pow_left (by omega) _) cap
  obtain ⟨v,run,state,lhs,spare,left,right,kept⟩ :=
    pair_eval F.left F.right free xp yp args p₀ q₀ hp hq hr hx hy hf hg src other
      (by rw [Nat.mul_assoc 2]; omega)
  obtain ⟨u,mul,product,base,dst,save⟩ :=
    join_eval state.zero state.one lhs spare state.src state.count (free.left.after n)
      (free.cross n) rp left right (transform_bound _ hp hx hf) (transform_bound _ hq hy hg)
      (by rw [Nat.mul_assoc 2]; omega)
  have low (j : Nat) (hj : j < 10 ∨ 21 < j) (lo : j < 64) : u j = v j :=
    save j hj (by have := (free.left.after n).src; omega)
  have un := (low 29 (by decide) (by decide)).trans
    ((kept 29 (by decide) (free.low (by decide))).trans len)
  obtain ⟨t,back,_,out,frame⟩ :=
    map_eval F.out (free.left.after n) zp ((low 2 (by decide) (by decide)).trans state.zero)
      ((low 3 (by decide) (by decide)).trans state.one) base dst un r₀ hr hs hz
      (intermediate_bound F hf hg) product (by rw [Nat.mul_assoc 2,Nat.mul_assoc 4]; omega)
  rw [front_twice] at out
  refine ⟨_,run.seq (mul.seq back),out,?_⟩
  intro j hj clear
  have l := front_away j a b R n clear.1 clear.2.1
  have r := front_away j b a R n clear.2.1 clear.1
  exact (frame j (by omega) l r).trans ((save j (by omega) (by omega)).trans (kept j hj clear))

end MSSC.RAM.Flow.SliceK
