import MSSC.MosaicCore
import MSSC.PackGrid

/-! Apply the normalized command to any resident mixed batch. -/
namespace MSSC.RAM.Flow.MosaicK
open Covering Covering.Bundle GridK Kron FuseK DonorK

variable {δ n m t u v b c s r d w : Nat}

variable {K L β k q H W V i a x y : Nat} {f g h : Table n} {ρ : Roles} {st : Mem}

open RingK FoldK

variable {a₁ b₁ z₁ a₂ b₂ z₂ D E j e M dir rem startAt J digit : Nat}
    {req : List CollectK.Request} {R : Nat → Prop}
    {plan : Plan (u*v) b c K} {a₀ : Fin (u*v)} {b₀ : Fin b} {c₀ : Fin c}
    (C : Code n t m u v b w (m/K+1)) (T : LocalTensor (u*v) b c s r)
    (slot : Fin m → Fin s → Fin n) (A B : Nat)
    (parts : List (Part n)) (labels : Part n → List (Join.Label n))
    (z : Part n → Join.Label n → Word c m) (i : Nat) (dest : Part n → Nat)

theorem scaled_runs (hk : 0 < K) (one : T.tensor a₀ b₀ c₀ = 1)
    (ok : Tensor.Represents (scale δ T.tensor) plan)
    (budget : 0 < J) (hp : u*v ≤ J) (hq : b ≤ J) (hs : c ≤ J) (fits : plan.length ≤ J^K)
    (pos : 0 < V) (div : 0 < digit)
    (sx : origin x digit V+8*needed plan w m V ≤ z₁)
    (size : m < L) (he : E ≤ L) (limit : V ≤ (L+β+2)^j * 2^E)
    (input : M+AxisK.digits n β q ≤ (L+β+2)^e)
    (scaleBits : δ*K*(m/K+1)+(m/K+1)+2 ≤ W)
    (bits : (L+β+2)^groupWidthDegree (combined w (factors plan)).widthConstant j digit e ≤ W)
    (perm : req.Perm (CollectK.allRequests parts id dest
      (fun p => CollectK.row hk c₀ (z p) (fun l => pack C.loc l.1)) labels β k f g h i V))
    (hn : 3 ≤ n) (level : k ≤ β) (bound : V ≤ 2^q) (width : AxisK.digits n β q+4 ≤ W)
    (axes : AxisK.Prepared β k q f g h ρ st) (roles : ∀ p ∈ parts, p.plan.r = ρ)
    (whole : ∀ p ∈ parts, p.plan.Whole p.field)
    (wide : ∀ p ∈ parts, 2*n+2*(p.maps i).bits+7 ≤ W)
    (sep : 135*2^n ≤ startAt) (slots : ∀ p ∈ parts, 135*2^n ≤ dest p ∧ dest p < startAt)
    (axesKept : ∀ l, BundleK.axisKept n l → BundleK.fixed R l)
    (sub : ∀ p ∈ parts, labels p ⊆ p.keys)
    (read : ∀ p ∈ parts, ∀ l ∈ labels p, Query C T slot A B p i l (z p l))
    (leftWeight : ∀ E ∈ C.parts.tails, suffixWeight (pack C.loc E) = A)
    (rightWeight : ∀ E ∈ C.parts.right, suffixWeight (pack C.loc E) = B)
    (cap₁ : Data W ↑(((u*v)^K*2^w)^(m/K+1) : Nat))
    (cap₂ : Data W ↑((b^K*2^w)^(m/K+1) : Nat))
    (leftLen : C.parts.heads.length*C.parts.tails.length ≤ 2^M)
    (rightLen : C.parts.right.length ≤ 2^M)
    (left : Tables C.parts.heads C.parts.tails (C.leftOffsets hk a₀) (C.tailOffsets hk a₀)
      H W x a₁ b₁ z₁ st)
    (right : Tables [()] C.parts.right (fun _ => (0,133*2^n)) (rightOffsets hk b₀ C.second C.loc)
      H W x a₂ b₂ z₂ st)
    (pad₁ : Word ((u*v)^K*2^w) (m/K+1)) (pad₂ : Word (b^K*2^w) (m/K+1)) :
    let G := expand C.parts.heads C.parts.tails (C.leftOffsets hk a₀) (C.tailOffsets hk a₀)
      a₁ b₁ z₁ st pad₁
    let F := expand [()] C.parts.right (fun _ => (0,133*2^n)) (rightOffsets hk b₀ C.second C.loc)
      a₂ b₂ z₂ st pad₂
    Place H W x dir rem startAt (m/K+1) R st G F req →
    SweepK.Runs (GridK.scaledCommand plan w digit δ) H W x (x-9) V D R st rem req
      ((9+(G.work+(F.work+5))) +
        (3*BankK.price plan w digit j J L β m E
          (C.parts.heads.length*C.parts.tails.length+C.parts.right.length) + 23*req.length+1)) := by
  intro G F place
  have hi := place.hi
  have space : 135*2^n ≤ x := by omega
  obtain ⟨g₁,e₁⟩ := C.left_image hk a₀ axes level width space cap₁ pad₁ leftLen left
  obtain ⟨g₂,e₂⟩ := right_image C.parts.right C.second C.loc hk b₀ axes level width space
    cap₂ pad₂ rightLen right
  have rd : Resident H W M (AxisK.digits n β q) x dir rem startAt (m/K+1) R st G F req :=
    ⟨place,g₁,g₂,header_data axes (place.last.down space) width⟩
  have pr := projection C T slot A B parts labels z i β k f g h ρ roles sub read (K:=K) rfl
  have last := left.far.down (Nat.le_trans sx (Nat.le_add_right ..))
  have out := GridK.scaled_runs V (C.rawX (AxisK.X β k f g h ρ)) (C.rawB (AxisK.Y β k f g h ρ))
    parts id β k f g h i labels z (fun _ l => pack C.loc l.1) dest hk one ok
    (C.rawX_weight _ leftWeight) (C.rawB_weight _ rightWeight)
    last budget hp hq hs fits pos div rd e₁ e₂ sx size he limit input scaleBits bits pr perm hn level
    bound width (fun p hp => by rw [id_eq,roles p hp]; exact axes) whole wide sep slots
    (d:=D) (Nat.le_refl _) (by omega) axesKept
  rw [C.rawX_length,C.rawB_length] at out
  exact out

end MSSC.RAM.Flow.MosaicK
