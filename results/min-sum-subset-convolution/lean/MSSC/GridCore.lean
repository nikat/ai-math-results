import MSSC.GridRight

/-! Ordinary dense evaluation without an external tensor projection
or pre-expanded streams. All RAM inputs are offset and request tapes,
the batch header, and the prepared axes. -/
namespace MSSC.RAM.Flow.GridK
open Covering Covering.Bundle Kron FuseK DonorK

variable {n w m : Nat} (p : Part n) (β k : Nat) (f g h : Table n) (i : Nat)
    (l : Join.Label n) (γ : Mask.Addr (p.stage i).D.bits)
    (loc : Fin (m/1+1) → Fin w → Option (Fin n))
variable {a b z x H W L q : Nat} {st : Mem}

open RingK FoldK

variable {a₁ b₁ z₁ a₂ b₂ z₂ V u E j e M dir r d startAt dst : Nat}
  {req : List CollectK.Request} {ls : List (Join.Label n)} {R : Nat → Prop}

theorem scalar_runs
    (fallback : Word (1^1*2^w) (m/1+1))
    (last : Addr H W (origin x u V+8*needed unitPlan w m V))
    (pos : 0 < V) (digit : 0 < u)
    (sx : origin x u V+8*needed unitPlan w m V ≤ z₁)
    (size : m < L) (he : E ≤ L) (limit : V ≤ (L+β+2)^j * 2^E)
    (input : M+AxisK.digits n β q ≤ (L+β+2)^e)
    (bits : (L+β+2)^groupWidthDegree (combined w (factors unitPlan)).widthConstant j u e ≤ W)
    (perm : req.Perm (CollectK.allRequests [p] id (fun _ => dst)
      (fun _ => CollectK.row onePos 0 (fun _ => emptyWord m) (fun l' => pack loc l'.1))
      (fun _ => ls) β k f g h i V))
    (hn : 3 ≤ n) (hk : k ≤ β) (bound : V ≤ 2^q) (width : AxisK.digits n β q+4 ≤ W)
    (axes : AxisK.Prepared β k q f g h p.plan.r st)
    (whole : p.plan.Whole p.field) (wide : 2*n+2*(p.maps i).bits+7 ≤ W)
    (slot : 135*2^n ≤ dst ∧ dst < startAt)
    (axesKept : ∀ l, BundleK.axisKept n l → BundleK.fixed R l)
    (support : ∀ q ∈ p.plan.checks, ∀ j ∈ q.positions, p.field j = true)
    (coordsOk : (coords loc).Perm (freeSlots p.field)) (sub : ls ⊆ p.keys)
    (same : ∀ l' ∈ ls, ∃ γ' : Mask.Addr (p.stage i).D.bits,
      l.2 = l'.2 ∧ ∀ j, p.field j = true →
        pivotBit (p.stage i).D γ l j = pivotBit (p.stage i).D γ' l' j)
    (cap : Data W ↑((1^1 * 2^w)^(m/1+1) : Nat))
    (leftLen : (prefixList p i l γ).length*(suffixes p loc).length ≤ 2^M)
    (rightLen : (unitInputs p i l γ loc).ys.length ≤ 2^M)
    (left : Tables (prefixList p i l γ) (suffixes p loc) (partBase p i l γ) (partRow loc)
      H W x a₁ b₁ z₁ st)
    (right : Tables [()] (unitInputs p i l γ loc).ys (fun _ => (0,133*2^n)) (partRow loc)
      H W x a₂ b₂ z₂ st) :
    let G := expand (prefixList p i l γ) (suffixes p loc)
      (partBase p i l γ) (partRow loc) a₁ b₁ z₁ st fallback
    let F := expand [()] (unitInputs p i l γ loc).ys
      (fun _ => (0,133*2^n)) (partRow loc) a₂ b₂ z₂ st fallback
    Place H W x dir r startAt (m/1+1) R st G F req →
    SweepK.Runs (command unitPlan w u) H W x (x-9) V d R st r req
      ((9+(G.work+(F.work+5))) +
        (BankK.price unitPlan w u j 1 L β m E
          ((leftRaw p β k f g h i l γ loc).length+(rightRaw p β k f g h i l γ loc).length)
          + 23*req.length+1)) := by
  intro G F place
  have hi := place.hi
  have sep : 135*2^n ≤ x := by omega
  obtain ⟨g₁,e₁⟩ := left_image p β k f g h i l γ loc axes hk width sep cap fallback leftLen left
  obtain ⟨g₂,e₂⟩ := right_image p β k f g h i l γ loc axes hk width sep cap fallback rightLen right
  have rd : Resident H W M (AxisK.digits n β q) x dir r startAt (m/1+1) R st G F req :=
    ⟨place,g₁,g₂,header_data axes (place.last.down sep) width⟩
  have hx := leftRaw_perm p β k f g h i l γ loc support (ordinary_of_perm loc coordsOk)
  have hy := List.Perm.of_eq (rightRaw_eq p β k f g h i l γ loc)
  let P := unitInputs p i l γ loc
  obtain ⟨cx,cy⟩ := scalar_weights p β k f g h i l γ loc P rfl hx hy
  have pr := scalar_projection p β k f g h i l γ loc P rfl hx hy whole coordsOk sub same
  have rank : unitPlan.length ≤ 1^1 := Kron.budget _ (by decide)
  exact runs V _ _ [p] id β k f g h i (fun _ => ls) (fun _ _ => emptyWord m)
    (fun _ l' => pack loc l'.1) (fun _ => dst) onePos (show unitTensor 0 0 0 = 1 from rfl)
    (trivialPlan_correct unitTensor) cx cy last onePos (Nat.le_refl _) (Nat.le_refl _)
    (Nat.le_refl _) rank pos digit rd e₁ e₂ sx size he limit input bits pr perm
    hn hk bound width (by simpa using axes) (by simpa using whole) (by simpa using wide)
    (by omega) (fun _ _ => slot) (Nat.le_refl _) (by omega) axesKept

end MSSC.RAM.Flow.GridK
