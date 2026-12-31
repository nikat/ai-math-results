import MSSC.SweepInvoke
import MSSC.PackBank

/-! Charge one batch with the normalized histogram kernel. -/
namespace MSSC.RAM.Flow.SweepK
open Covering Covering.Bundle Kron FuseK RingK FoldK DonorK BankK

variable {δ n a b c w m K J u A B L E H W M v x y₁ y₂ j e : Nat}
    {T : Tensor3 a b c} {plan : Plan a b c K} {a₀ : Fin a} {b₀ : Fin b} {c₀ : Fin c}
    {st : Mem}

variable (V : Nat) (xs : List (Raw a m w (m/K+1))) (ys : List (Raw b m w (m/K+1)))

variable {α : Type} (parts : List α) (part : α → Part n) (β k : Nat) (f g h : Table n)
    (i : Nat) (labels : α → List (Join.Label n))
    (z : α → Join.Label n → Word c m) (o : α → Join.Label n → Word (2^w) (m/K+1))

variable (dest : α → Nat) {q startAt y : Nat} {req : List CollectK.Request}

theorem scaled_bank_batch (hK : 0 < K) (one : T a₀ b₀ c₀ = 1) (ok : Tensor.Represents (scale δ T) plan)
    (hx : ∀ e ∈ xs, suffixWeight e.2.1 = A) (hy : ∀ e ∈ ys, suffixWeight e.2.1 = B)
    (fit : Fit W st)
    (power : st 29 = ↑(m/K+1 : Nat))
    (start : 89 ≤ x) (last : Addr H W (origin x u V+8*needed plan w m V))
    (budget : 0 < J) (hp : a ≤ J) (hq : b ≤ J) (hs : c ≤ J) (fits : plan.length ≤ J^K)
    (pos : 0 < V) (digit : 0 < u)
    (left : HistK.Source st H W y₁ 4 5 M v ((xs.map (bundle hK a₀)).map FuseK.encode))
    (right : HistK.Source st H W y₂ 6 7 M v ((ys.map (bundle hK b₀)).map FuseK.encode))
    (sx : y₁+3*xs.length ≤ x-7 ∨ origin x u V+8*needed plan w m V ≤ y₁)
    (sy : y₂+3*ys.length ≤ x-7 ∨ origin x u V+8*needed plan w m V ≤ y₂)
    (size : m < L) (he : E ≤ L) (limit : V ≤ (L+β+2)^j * 2^E)
    (input : M+v ≤ (L+β+2)^e)
    (scaleBits : δ*K*(m/K+1)+(m/K+1)+2 ≤ W)
    (bits : (L+β+2)^groupWidthDegree (combined w (factors plan)).widthConstant j u e ≤ W)
    (pr : Projection xs ys parts part β k f g h i labels z o T A B)
    (perm : req.Perm (CollectK.allRequests parts part dest
      (fun t => CollectK.row hK c₀ (z t) (o t)) labels β k f g h i V))
    (hn : 3 ≤ n) (hk : k ≤ β) (bound : V ≤ 2^q) (width : AxisK.digits n β q+4 ≤ W)
    (axes : ∀ y ∈ parts, AxisK.Prepared β k q f g h (part y).plan.r st)
    (whole : ∀ y ∈ parts, (part y).plan.Whole (part y).field)
    (wide : ∀ y ∈ parts, 2*n+2*((part y).maps i).bits+7 ≤ W)
    (sep : 135*2^n ≤ startAt) (space : startAt+4*req.length ≤ x-7)
    (slots : ∀ y ∈ parts, 135*2^n ≤ dest y ∧ dest y < startAt)
    (mid : y ≤ x-9) (loc : Targets y req)
    (ptr : st 24 = startAt) (rem : st 25 = req.length)
    (tape : QuotaK.Tape st startAt (CollectK.tape req)) :
    Batch (BankK.scaledProgram plan w u δ) H W x y V st req
      (3*price plan w u j J L β m E (xs.length+ys.length) + 23*req.length+1) := by
  intro d r cur room
  obtain ⟨t,l,time,ev,_,zero,unit,mod,after⟩ :=
    BankK.scaled_program_eval V xs ys parts part β k f g h i labels z o dest hK one ok hx hy
      cur.unit fit cur.base power cur.modulus (by omega) last budget hp hq hs fits pos digit
      left right sx sy size he limit input scaleBits bits pr perm hn hk bound width axes whole wide
      sep space slots (rest:=[]) (by simp) (by simpa using room) ptr rem tape
  have fixed (j : Nat) (hj : j = 49 ∨ j = x-9 ∨ j = x-8) : t j = st j := by
    rw [after j (by unfold kept; omega) (by omega) (by omega) (.inl (by omega)),
      CollectK.owed_absent _ _ (fun e he => by have := loc _ he; omega)]
    simp
  refine ⟨_,_,by omega,ev,⟨zero,unit,mod,(fixed _ (by omega)).trans cur.base,
    (fixed _ (by omega)).trans cur.saved,(fixed _ (by omega)).trans cur.count⟩,?_⟩
  intro j hj
  unfold zone at hj
  exact after j (by unfold kept; omega) (by omega) (by omega) (.inl (by omega))

end MSSC.RAM.Flow.SweepK
