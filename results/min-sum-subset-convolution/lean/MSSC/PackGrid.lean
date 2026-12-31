import MSSC.GridRun
import MSSC.PackSweep

/-! Generate the two streams before applying the scaled plan. -/
namespace MSSC.RAM.Flow.GridK
open Covering Covering.Bundle Kron FuseK RingK FoldK DonorK BankK SweepK

variable {δ n a b c w m K J u A B L E H W M v x j e : Nat}
    {T : Tensor3 a b c} {plan : Plan a b c K} {a₀ : Fin a} {b₀ : Fin b} {c₀ : Fin c}
    {st : Mem}

variable (V : Nat) (xs : List (Raw a m w (m/K+1))) (ys : List (Raw b m w (m/K+1)))

variable {α : Type} (parts : List α) (part : α → Part n) (β k : Nat) (f g h : Table n)
    (i : Nat) (labels : α → List (Join.Label n))
    (z : α → Join.Label n → Word c m) (o : α → Join.Label n → Word (2^w) (m/K+1))

variable (dest : α → Nat) {q startAt y : Nat} {req : List CollectK.Request}

variable {d r dir : Nat} {R : Nat → Prop}
    {G : Grid (a^K*2^w) (m/K+1)} {F : Grid (b^K*2^w) (m/K+1)}

def scaledCommand (plan : Plan a b c K) (w u δ : Nat) :=
  Cmd.seq prepare (BankK.scaledProgram plan w u δ)

theorem scaled_runs (hK : 0 < K) (one : T a₀ b₀ c₀ = 1) (ok : Tensor.Represents (scale δ T) plan)
    (hx : ∀ e ∈ xs, suffixWeight e.2.1 = A) (hy : ∀ e ∈ ys, suffixWeight e.2.1 = B)
    (last : Addr H W (origin x u V+8*needed plan w m V))
    (budget : 0 < J) (hp : a ≤ J) (hq : b ≤ J) (hs : c ≤ J) (fits : plan.length ≤ J^K)
    (pos : 0 < V) (digit : 0 < u)
    (rd : Resident H W M v x dir r startAt (m/K+1) R st G F req)
    (left : G.items = ((xs.map (bundle hK a₀)).map FuseK.encode))
    (right : F.items = ((ys.map (bundle hK b₀)).map FuseK.encode))
    (sx : origin x u V+8*needed plan w m V ≤ G.z)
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
    (sep : 135*2^n ≤ startAt)
    (slots : ∀ y ∈ parts, 135*2^n ≤ dest y ∧ dest y < startAt)
    (mid : y ≤ x-9) (low : startAt ≤ y)
    (axesKept : ∀ l, BundleK.axisKept n l → BundleK.fixed R l) :
    SweepK.Runs (scaledCommand plan w u δ) H W x y V d R st r req
      ((9+(G.work+(F.work+5))) +
        (3*price plan w u j J L β m E (xs.length+ys.length) + 23*req.length+1)) := by
  have loc : Targets y req := by
    intro e he
    obtain ⟨p,hp,hit⟩ := List.mem_flatMap.mp (perm.mem_iff.mp he)
    rw [CollectK.requests_dst _ _ _ _ _ _ _ _ _ _ _ _ hit]
    have := slots p hp
    have := Nat.two_pow_pos n
    omega
  apply runs_of_batch loc
  intro s cur anc
  obtain ⟨t,run,ready,keep,lft,rgt,fit,ptr,cnt,pow,tape⟩ := prepare_eval cur rd anc
  rw [left] at lft
  rw [right] at rgt
  have start := rd.start
  have space := rd.hi
  have far := rd.sep
  unfold Grid.stop at far
  have same (l : Nat) (hl : BundleK.axisKept n l) : t l = st l := by
    have eight : 8 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
    apply Eq.trans _ (anc l (axesKept l hl))
    unfold BundleK.axisKept at hl
    exact keep _ (by unfold zone; omega)
  have frame (l : Nat) (hl : zone y l) := keep l (by unfold zone at *; omega)
  refine ⟨t,_,_,Nat.le_refl _,run,ready,frame,?_⟩
  exact scaled_bank_batch V xs ys parts part β k f g h i labels z o dest hK one ok hx hy fit pow
    (by omega) last budget hp hq hs fits pos digit lft rgt (.inr sx) (.inr (by omega))
    size he limit input scaleBits bits pr perm hn hk bound width
    (fun p hp => BundleK.prepared_transfer (by omega) (axes p hp) same)
    whole wide sep (by omega) slots mid loc ptr cnt tape

end MSSC.RAM.Flow.GridK
