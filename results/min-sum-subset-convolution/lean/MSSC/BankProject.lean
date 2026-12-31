import MSSC.BankFrame

/-! Different splits may enumerate their streams in different orders.
After projection, a permutation of each stream suffices for sharing. -/
namespace MSSC.RAM.Flow.BankK
open Covering Covering.Bundle Kron FuseK RingK FoldK DonorK

variable {n a b c w m K J u A B L E H W M v x y₁ y₂ j e : Nat}
    {T : Tensor3 a b c} {plan : Plan a b c K} {a₀ : Fin a} {b₀ : Fin b} {c₀ : Fin c}
    {st : Mem}


variable (V : Nat) (xs : List (Raw a m w (m/K+1))) (ys : List (Raw b m w (m/K+1)))

variable {α : Type} (parts : List α) (part : α → Part n) (β k : Nat) (f g h : Table n)
    (i : Nat) (labels : α → List (Join.Label n))
    (z : α → Join.Label n → Word c m) (o : α → Join.Label n → Word (2^w) (m/K+1))

private theorem perm_sum {a b : List Int} (h : a.Perm b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons i _ ih => rw [List.sum_cons,List.sum_cons,ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem raw_perm {xs' : List (Raw a m w (m/K+1))} {ys' : List (Raw b m w (m/K+1))}
    (left : xs.Perm xs') (right : ys.Perm ys')
    (T : Tensor3 a b c) (v : Word c m) (u : Word (2^w) (m/K+1)) (target : Int) :
    rawSum V T xs ys v u target = rawSum V T xs' ys' v u target := by
  unfold rawSum
  rw [perm_sum (left.map _)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  exact perm_sum (right.map _)

structure Projection (T : Tensor3 a b c) (A B : Nat) : Prop where
  sub : ∀ t ∈ parts, labels t ⊆ (part t).keys
  read : ∀ t ∈ parts, ∀ l ∈ labels t,
    let p := part t
    suffixWeight (o t l) = A+B ∧
    ∃ (P : Inputs (p.stage i).D a b w (m/K+1) m) (γ : Mask.Addr (p.stage i).D.bits),
      xs.Perm (P.xs.map (P.X (AxisK.X β k f g h p.plan.r))) ∧
      ys.Perm (P.ys.map (P.Y (AxisK.Y β k f g h p.plan.r))) ∧
      Realizes p i l γ P T (z t l) (o t l)

theorem project (hK : 0 < K) (pos : 0 < V)
    (last : Addr H W (origin x u V+8*needed plan w m V))
    (pr : Projection xs ys parts part β k f g h i labels z o T A B)
    (out : Answers V xs ys plan hK c₀ pos x u A B T st) :
    ∀ t ∈ parts, CollectK.Available (part t) β k f g h i V (CollectK.bank plan x u V w m)
      pos H W st (CollectK.row hK c₀ (z t) (o t)) (labels t) := by
  intro t ht
  apply CollectK.available_of_out _ _ _ _ _ _ _ _ _ _ _ _ _ _ last
  intro l hl
  obtain ⟨sz,P,γ,left,right,ok⟩ := pr.read t ht l hl
  have mem := (List.mem_filter.mp (pr.sub t ht hl)).1
  refine (out _ _ sz _).trans ?_
  rw [raw_perm V xs ys left right]
  exact DonorK.query_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ mem ok

end MSSC.RAM.Flow.BankK
