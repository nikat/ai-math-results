import MSSC.BankProject

/-! A single invocation contracts the common input streams and
processes a batch of weighted requests for any number of splits. -/
namespace MSSC.RAM.Flow.BankK
open Covering Covering.Bundle Kron FuseK RingK FoldK DonorK

variable {n a b c w m K J u A B L E H W M v x y₁ y₂ j e : Nat}
    {T : Tensor3 a b c} {plan : Plan a b c K} {a₀ : Fin a} {b₀ : Fin b} {c₀ : Fin c}
    {st : Mem}


variable (V : Nat) (xs : List (Raw a m w (m/K+1))) (ys : List (Raw b m w (m/K+1)))

variable {α : Type} (parts : List α) (part : α → Part n) (β k : Nat) (f g h : Table n)
    (i : Nat) (labels : α → List (Join.Label n))
    (z : α → Join.Label n → Word c m) (o : α → Join.Label n → Word (2^w) (m/K+1))

variable (dest : α → Nat) {q startAt : Nat} {req rest : List CollectK.Request}

def program (plan : Plan a b c K) (w u : Nat) := Cmd.seq (call plan w u) CollectK.command

def After (x last : Nat) (st t : Mem) (req : List CollectK.Request) :=
  ∀ j, kept j → j ≠ 24 → j ≠ 25 → j < x-7 ∨ last ≤ j →
    t j = st j + ↑(CollectK.owed req j)

theorem program_eval (hK : 0 < K) (one : T a₀ b₀ c₀ = 1) (ok : Tensor.Represents T plan)
    (hx : ∀ e ∈ xs, suffixWeight e.2.1 = A) (hy : ∀ e ∈ ys, suffixWeight e.2.1 = B)
    (unit : st 3 = 1) (fit : Fit W st)
    (base : st 49 = x) (power : st 29 = ↑(m/K+1 : Nat)) (len : st 46 = V)
    (start : 87 ≤ x) (last : Addr H W (origin x u V+8*needed plan w m V))
    (budget : 0 < J) (hp : a ≤ J) (hq : b ≤ J) (hs : c ≤ J) (fits : plan.length ≤ J^K)
    (pos : 0 < V) (digit : 0 < u)
    (left : HistK.Source st H W y₁ 4 5 M v ((xs.map (bundle hK a₀)).map FuseK.encode))
    (right : HistK.Source st H W y₂ 6 7 M v ((ys.map (bundle hK b₀)).map FuseK.encode))
    (sx : y₁+3*xs.length ≤ x-7 ∨ origin x u V+8*needed plan w m V ≤ y₁)
    (sy : y₂+3*ys.length ≤ x-7 ∨ origin x u V+8*needed plan w m V ≤ y₂)
    (size : m < L) (he : E ≤ L) (limit : V ≤ (L+β+2)^j * 2^E)
    (input : M+v ≤ (L+β+2)^e)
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
    (later : ∀ e ∈ rest, 80 ≤ e.dst ∧ e.dst < x-7)
    (room : CollectK.Enough W st (req ++ rest))
    (ptr : st 24 = startAt) (rem : st 25 = req.length)
    (tape : QuotaK.Tape st startAt (CollectK.tape req)) :
    ∃ t steps, steps + 8*(needed plan w m V + block u V) ≤
        price plan w u j J L β m E (xs.length+ys.length) + 23*req.length+1 ∧
      Eval H W (program plan w u) st t steps ∧ CollectK.Enough W t rest ∧
      t 2 = 0 ∧ t 3 = 1 ∧ t 46 = V ∧ After x (origin x u V+8*needed plan w m V) st t req := by
  obtain ⟨s,l,time,run,out,zero,unit',bank,fr⟩ :=
    call_eval V xs ys hK one ok hx hy unit fit base power len start last budget hp hq hs fits pos
      digit left right sx sy size he limit input bits
  let rows := fun t => CollectK.row hK c₀ (z t) (o t)
  have pow := Nat.two_pow_pos n
  have top : x ≤ origin x u V := Nat.le_add_right ..
  have far := last.down (j:=startAt+4*req.length) (by omega)
  have bankLo : x ≤ CollectK.bank plan x u V w m := Nat.le_trans top (Nat.le_add_right ..)
  have rd : CollectK.Batch parts part dest rows labels β k f g h i
      (CollectK.bank plan x u V w m) H W q pos s := by
    refine ⟨pr.sub,fun y hy => fr.prepared hn (by omega) (axes y hy),whole,wide,
      fun y hy => (slots y hy).1,?_,?_,project V xs ys parts part β k f g h i labels z o
        hK pos last pr out⟩
    · intro y hy; have := slots y hy; omega
    · intro y hy; have := slots y hy; exact far.down (by omega)
  have charged : CollectK.Enough W s (req ++ rest) := by
    intro e he
    obtain ⟨v,old,ok⟩ := room e he
    have slot : 80 ≤ e.dst ∧ e.dst < x-7 := by
      rcases List.mem_append.mp he with hl | hr
      · obtain ⟨y,hy,mem⟩ := List.mem_flatMap.mp (perm.mem_iff.mp hl)
        rw [CollectK.requests_dst _ _ _ _ _ _ _ _ _ _ _ _ mem]
        have := slots y hy
        omega
      exact later _ hr
    exact ⟨_,(fr _ (by unfold kept; omega) (.inl slot.2)).trans old,ok⟩
  have low (j : Nat) (hj : kept j) (small : j ≤ 63) := fr j hj (.inl (by omega))
  have docs : QuotaK.Tape s startAt (CollectK.tape req) := by
    apply QuotaK.tape_congr tape
    intro j hj hr
    rw [CollectK.tape_length] at hr
    exact fr j (by unfold kept; omega) (.inl (by omega))
  have mod := (low 46 (by unfold kept; omega) (by decide)).trans len
  obtain ⟨t,ev,more,delta,save⟩ := CollectK.batch_eval parts part dest rows labels hk bound
    width rd perm (fun y hy => .inl (slots y hy).2) (fun e he => (later e he).1) zero unit'
    ((low 24 (by unfold kept; omega) (by decide)).trans ptr)
    ((low 25 (by unfold kept; omega) (by decide)).trans rem) bank mod docs (by omega) far charged
  have same (j : Nat) (hj : CollectK.safe j) (small : j ≤ 79) : t j = s j := by
    apply save j hj
    intro mem
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
    have := slots y hy
    omega
  refine ⟨_,_,?_,run.seq ev,more,(same 2 (by decide) (by decide)).trans zero,
    (same 3 (by decide) (by decide)).trans unit',(same 46 (by decide) (by decide)).trans mod,?_⟩
  · omega
  · intro j hj n₁ n₂ away
    rw [delta j (by unfold kept at hj; unfold CollectK.safe; omega),fr j hj away]

end MSSC.RAM.Flow.BankK
