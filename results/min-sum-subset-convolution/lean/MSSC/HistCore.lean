import MSSC.HistExecute

/-! Run the record command in an enclosing program. Its workspace
does not include either input stream. Both streams remain available
for reuse in later trials. -/
namespace MSSC.RAM.Flow.HistK
open Kron Cyclic

variable {p q n H W y a b i r P Q w k B u L V R : Nat} {m t : Mem}
open SliceK RingK FoldK
variable {s x c d z v : Nat} {xs : List (Point p n)} {ys : List (Point q n)}
variable {F : Factor p q s r} {T : Tensor3 p q s}

variable {β j h E M : Nat}

theorem linked_records (ok : F.Exact T)
    {prog : Program} {pc : Nat} {state : State}
    (code : Contains prog pc ((command u F).emit pc)) (init : At H W pc m state)
    (base : m 49 = x) (power : m 29 = n) (len : m 46 = Q)
    (start : 80 ≤ x) (last : Addr H W (origin x u Q+8*span p q s r n Q))
    (p₀ : 0 < p) (q₀ : 0 < q) (r₀ : 0 < r) (pos : 0 < Q) (digit : 0 < u)
    (left : Source m H W a 4 5 M w xs) (right : Source m H W c 6 7 M w ys)
    (sx : a+3*xs.length ≤ x ∨ origin x u Q+8*span p q s r n Q ≤ a)
    (sy : c+3*ys.length ≤ x ∨ origin x u Q+8*span p q s r n Q ≤ c)
    (size : n ≤ L) (he : E ≤ L) (limit : Q ≤ (L+β+2)^j * 2^E)
    (input : M+w ≤ (L+β+2)^h) (bits : (L+β+2)^groupWidthDegree F.widthConstant j u h ≤ W) :
    ∃ t l, let result := RAM.run prog state l
           At H W (pc+(command u F).size) t result ∧
           Output Q (origin x u Q+2*span p q s r n Q) T xs ys pos t ∧
           Source t H W a 4 5 M w xs ∧ Source t H W c 6 7 M w ys ∧
           (∀ j, sizeSafe j → j < x ∨ origin x u Q+8*span p q s r n Q ≤ j → t j = m j) ∧
           l + 8*(span p q s r n Q + block u Q) ≤
             (L+β+2)^recordDegree p q s r j u * (2^(E+L/u) * volume p q s r n) +
               18*(xs.length+ys.length) ∧
           result.elapsed ≤ state.elapsed + l*W^2 ∧ space result ≤ H*W := by
  obtain ⟨dim,fits⟩ := FoldK.bounds (u:=u) he limit
  obtain ⟨t,l,cost,ev,out,keep⟩ := command_eval ok base power len start last p₀ q₀ r₀ pos digit
    left right sx sy dim fits (Nat.le_trans (word_bound size fits pos input) bits)
  obtain ⟨endState,time,mem⟩ := ev.cost code init
  refine ⟨t,l,endState,out,?_,?_,keep,Nat.le_trans (Nat.add_le_add_right cost _)
    (record_rate p₀ q₀ r₀ pos digit size he limit),time,mem⟩
  · have := left.2.2.1
    exact left.change (by decide) (by decide)
      (fun j hj => keep j (by unfold sizeSafe; omega) (by omega))
  · have := right.2.2.1
    exact right.change (by decide) (by decide)
      (fun j hj => keep j (by unfold sizeSafe; omega) (by omega))

end MSSC.RAM.Flow.HistK
