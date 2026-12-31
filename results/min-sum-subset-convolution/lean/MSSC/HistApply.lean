import MSSC.HistProduct

/-! Two sparse streams and one contraction in a common workspace. -/
namespace MSSC.RAM.Flow.HistK
open Kron Cyclic

variable {p q n H W y a b i r P Q w k B u L V R : Nat} {m t : Mem}
open SliceK RingK FoldK
variable {s x c d z v : Nat} {xs : List (Point p n)} {ys : List (Point q n)}
variable {F : Factor p q s r} {T : Tensor3 p q s}

variable {U D : Nat}

def applyRows (u : Nat) (F : Factor p q s r) := Cmd.seq (both p q) (group u F)

theorem apply_eval (ok : F.Exact T)
    (room : Scratch H W x y z v V) (main : Quartet H W a b c d R)
    (ax : v+2*V ≤ a) (bx : v+2*V ≤ b) (cx : v+2*V ≤ c) (dx : v+2*V ≤ d)
    (cap : Q*volume p q s r n ≤ R) (space : block u Q ≤ V)
    (ptr : Pointers x y z v m) (args : Inputs a b c d n m) (len : m 46 = Q)
    (p₀ : 0 < p) (q₀ : 0 < q) (r₀ : 0 < r) (pos : 0 < Q) (digit : 0 < u)
    (left : Source m H W U 4 5 L w xs) (right : Source m H W D 6 7 L w ys)
    (after : a+R ≤ c) (sx : Separate U xs.length a R)
    (tx : Separate D ys.length a R) (sy : Separate D ys.length c R)
    (dim : Cyclic.size (2^u) ≤ 2^k) (fits : Q ≤ 2^k)
    (bits : word F.widthConstant n u Q k L w ≤ W) :
    ∃ t l, l ≤ cost p n Q xs.length + cost q n Q ys.length + groupCost p q s r n Q u k ∧
      Eval H W (applyRows u F) m t l ∧ Output Q b T xs ys pos t ∧
      (∀ j, protectedCell j → Outside x v V j → Clear a b c d R j → t j = m j) := by
  obtain ⟨width,prep⟩ := Nat.max_le.mp bits
  obtain ⟨hp,hq,_⟩ := F.widthConstant_spec
  unfold volume at cap
  have xp : Q*p^n ≤ R :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) cap
  have yp : Q*q^n ≤ R :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) cap
  have lv := room.low.2.2
  unfold Separate at sx tx sy
  obtain ⟨m₁,init,src,other,hold⟩ :=
    both_eval args len left right (by omega) (by omega) (by omega)
      (main.right.last.down (by omega)) (by unfold Separate; omega)
      (by unfold Separate; omega) (by unfold Separate; omega) p₀ q₀ pos hp hq fits prep
  have reg (j : Nat) (hj : j < 10 ∨ 25 < j) (lo : j < 80) :=
    hold j hj (.inl (by omega)) (.inl (by omega))
  obtain ⟨sx,sy,sz,sv⟩ := ptr
  obtain ⟨zero,one,ma,mb,mc,md,pow⟩ := args
  have ptr' : Pointers x y z v m₁ :=
    ⟨(reg _ (by decide) (by decide)).trans sx,(reg _ (by decide) (by decide)).trans sy,
      (reg _ (by decide) (by decide)).trans sz,(reg _ (by decide) (by decide)).trans sv⟩
  have args' : Inputs a b c d n m₁ :=
    ⟨(reg _ (by decide) (by decide)).trans zero,(reg _ (by decide) (by decide)).trans one,
      (reg _ (by decide) (by decide)).trans ma,(reg _ (by decide) (by decide)).trans mb,
      (reg _ (by decide) (by decide)).trans mc,(reg _ (by decide) (by decide)).trans md,
      (reg _ (by decide) (by decide)).trans pow⟩
  obtain ⟨t,l,time,ev,out,fr⟩ := product_eval ok room main ax bx cx dx cap space ptr' args'
    ((reg _ (by decide) (by decide)).trans len) p₀ q₀ r₀ pos digit
    left.2.2.2.2.2 right.2.2.2.2.2 src other dim fits width
  refine ⟨_,_,Nat.add_le_add_left time _,init.seq ev,out,?_⟩
  intro j hj away clear
  exact (fr _ hj away clear).trans (hold _ (by unfold protectedCell reserved at hj; omega)
    (by have := clear.1; omega) (by have := clear.2.2.1; omega))

end MSSC.RAM.Flow.HistK
