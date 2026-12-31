import MSSC.RingGroup
import MSSC.RingPlace
import MSSC.RingSize

/-! The caller supplies the order, modulus, workspace start, and
two inputs. The command computes both capacities and all addresses. -/
namespace MSSC.RAM.Flow.RingK
open SliceK FoldK

variable {H W a b c d x y z v R V N Q i r k w u n : Nat} {m t : Mem}

variable {p q s : Nat} {f g : Nat → Int}

def execute (u : Nat) (F : Kron.Factor p q s r) :=
  Cmd.seq (sizeCmd u p q s r) (.seq place (group u F))

def origin (x u Q : Nat) := x+8*block u Q

def span (p q s r n Q : Nat) := Q*volume p q s r n

theorem execute_eval (F : Kron.Factor p q s r)
    (base : m 49 = x) (power : m 29 = n) (len : m 46 = Q)
    (start : 80 ≤ x) (last : Addr H W (origin x u Q+8*span p q s r n Q))
    (p₀ : 0 < p) (q₀ : 0 < q) (r₀ : 0 < r) (pos : 0 < Q) (digit : 0 < u)
    (hf : BoundedTape (Q*p^n) w f) (hg : BoundedTape (Q*q^n) w g)
    (src : Tape (origin x u Q) (Q*p^n) f m)
    (other : Tape (origin x u Q+4*span p q s r n Q) (Q*q^n) g m)
    (dim : Cyclic.size (2^u) ≤ 2^k) (fits : Q ≤ 2^k)
    (bits : groupWidth F.widthConstant n u Q k w ≤ W) :
    ∃ t l, l ≤ sizeCost k n + (12+groupCost p q s r n Q u k) ∧ Eval H W (execute u F) m t l ∧
      (∀ z : Kron.Word s n, ∀ i : Fin Q,
        t (origin x u Q+2*span p q s r n Q + ((Kron.index z).val*Q+i.val)) =
          F.ringContract (fun a j => f (j.val*p^n+(Kron.index a).val))
            (fun b j => g (j.val*q^n+(Kron.index b).val)) z i) ∧
      (∀ j, sizeSafe j → j < x ∨ origin x u Q+8*span p q s r n Q ≤ j → t j = m j) := by
  obtain ⟨hp,hq,hs,hr,_⟩ := F.widthConstant_spec
  have dimension : max p (max q (max s r)) ≤ 2^F.widthConstant := by omega
  have init : sizeWidth k F.widthConstant n ≤ W := by
    obtain ⟨width,cost⟩ := Nat.max_le.mp bits
    exact Nat.max_le.mpr ⟨(Nat.max_le.mp (Nat.max_le.mp width).1).1,by omega⟩
  unfold origin span at *
  obtain ⟨t₁,l₁,cost,first,scratch,main,pow,modulus,addr,saved⟩ :=
    size_eval base power len pos digit r₀ dimension fits dim start last init
  obtain ⟨room,free,ax,bx,cx,dx⟩ := place_layout start last
  obtain ⟨t₂,ready,ptr,args,same⟩ := place_eval addr scratch main pow start last
  have keep (j : Nat) (hj : sizeSafe j) : t₂ j = m j :=
    (same j (by unfold placeSafe; unfold sizeSafe at hj; omega)).trans (saved j hj)
  have inputs {a N : Nat} {f : Nat → Int} (lo : 80 ≤ a) (h : Tape a N f m) : Tape a N f t₂ :=
    fun i hi => (keep _ (by unfold sizeSafe; omega)).trans (h i hi)
  obtain ⟨t,l₂,time,run,result,frame⟩ :=
    group_eval F room free ax bx cx dx (Nat.le_refl _) (Nat.le_refl _) ptr args
      ((same 46 (by decide)).trans modulus) p₀ q₀ r₀ pos digit hf hg
      (inputs (by omega) src) (inputs (by omega) other) dim fits bits
  refine ⟨_,_,Nat.add_le_add cost (Nat.add_le_add_left time _),first.seq (ready.seq run),?_,?_⟩
  · intro z i
    have lt : (Kron.index z).val*Q+i.val < Q*s^n := by
      rw [Nat.mul_comm Q]
      exact column_lt (Kron.index z) i.isLt
    rw [result _ lt,inter_value]
  · intro j hj away
    have high : protectedCell j := by
      unfold protectedCell reserved
      unfold sizeSafe at hj
      omega
    exact (frame j high (by unfold Outside; omega) (by unfold Clear; omega)).trans (keep j hj)

end MSSC.RAM.Flow.RingK
