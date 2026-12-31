import MSSC.HistApply

/-! A uniform sparse-input tensor command. Registers 4 and 6 point to
read-only streams. Registers 5 and 7 hold their respective lengths. -/
namespace MSSC.RAM.Flow.HistK
open Kron Cyclic

variable {p q n H W y a b i r P Q w k B u L V R : Nat} {m t : Mem}
open SliceK RingK FoldK
variable {s x c d z v : Nat} {xs : List (Point p n)} {ys : List (Point q n)}
variable {F : Factor p q s r} {T : Tensor3 p q s}

def command (u : Nat) (F : Factor p q s r) :=
  Cmd.seq (sizeCmd u p q s r) (.seq place (applyRows u F))

theorem command_eval (ok : F.Exact T)
    (base : m 49 = x) (power : m 29 = n) (len : m 46 = Q)
    (start : 80 ≤ x) (last : Addr H W (origin x u Q+8*span p q s r n Q))
    (p₀ : 0 < p) (q₀ : 0 < q) (r₀ : 0 < r) (pos : 0 < Q) (digit : 0 < u)
    (left : Source m H W a 4 5 L w xs) (right : Source m H W c 6 7 L w ys)
    (sx : a+3*xs.length ≤ x ∨ origin x u Q+8*span p q s r n Q ≤ a)
    (sy : c+3*ys.length ≤ x ∨ origin x u Q+8*span p q s r n Q ≤ c)
    (dim : Cyclic.size (2^u) ≤ 2^k) (fits : Q ≤ 2^k)
    (bits : word F.widthConstant n u Q k L w ≤ W) :
    ∃ t l, l ≤ total p q s r n Q u k xs.length ys.length ∧ Eval H W (command u F) m t l ∧
      Output Q (origin x u Q+2*span p q s r n Q) T xs ys pos t ∧
      (∀ j, sizeSafe j → j < x ∨ origin x u Q+8*span p q s r n Q ≤ j → t j = m j) := by
  obtain ⟨hp,hq,hs,hr,_⟩ := F.widthConstant_spec
  have dimension : max p (max q (max s r)) ≤ 2^F.widthConstant := by omega
  have init : sizeWidth k F.widthConstant n ≤ W := by
    obtain ⟨width,cost⟩ := Nat.max_le.mp (Nat.max_le.mp bits).1
    exact Nat.max_le.mpr ⟨(Nat.max_le.mp (Nat.max_le.mp width).1).1,by omega⟩
  unfold origin span at *
  obtain ⟨t₁,l₁,cost,first,scratch,main,pow,modulus,addr,saved⟩ :=
    size_eval base power len pos digit r₀ dimension fits dim start last init
  obtain ⟨room,free,ax,bx,cx,dx⟩ := place_layout start last
  obtain ⟨t₂,ready,ptr,args,same⟩ := place_eval addr scratch main pow start last
  have keep (j : Nat) (hj : sizeSafe j) : t₂ j = m j :=
    (same j (by unfold placeSafe; unfold sizeSafe at hj; omega)).trans (saved j hj)
  have left' : Source t₂ H W a 4 5 L w xs :=
    left.change (by decide) (by decide)
      (fun j hj => keep j (by have := left.2.2.1; unfold sizeSafe; omega))
  have right' : Source t₂ H W c 6 7 L w ys :=
    right.change (by decide) (by decide)
      (fun j hj => keep j (by have := right.2.2.1; unfold sizeSafe; omega))
  obtain ⟨t,l₂,time,run,result,frame⟩ :=
    apply_eval ok room free ax bx cx dx (Nat.le_refl _) (Nat.le_refl _) ptr args
      ((same 46 (by decide)).trans modulus) p₀ q₀ r₀ pos digit left' right'
      (by omega) (by unfold Separate; omega) (by unfold Separate; omega)
      (by unfold Separate; omega) dim fits bits
  refine ⟨_,_,?_,first.seq (ready.seq run),result,?_⟩
  · unfold total totalCost
    omega
  intro j hj away
  have high : protectedCell j := by
    unfold protectedCell reserved
    unfold sizeSafe at hj
    omega
  exact (frame j high (by unfold Outside; omega) (by unfold Clear; omega)).trans (keep j hj)

end MSSC.RAM.Flow.HistK
