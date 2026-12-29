import HeapBounds.NavCharged
import HeapBounds.SortingTotal

/-! Finish a frontier of arbitrary row contents, or execute one
additional adaptive pass. The fresh labels are used in list order. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation Truncation.Concrete Truncation.Routing
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest


open Inventory Inventory.Pairing

namespace Wake

def Solved {s : Shelf} {d : ℕ} (k : ℕ) (rs : List ℕ) (xs : List (Row s d)) (z : ℝ) :=
  ∃ a, (target k (2^k-1)).Paid (.pair (pack (rs.map single)) (pack (xs.map Row.before))) a
    ((xs.map Row.cost).sum + (z + fixed (k-1)*2^k))

theorem stack_eq (l : List Forest) : stack l = pack l := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [stack,ih]; rfl

theorem Solved.endgame {s : Shelf} {d : ℕ} (k : ℕ) (rs : List ℕ) (xs : List (Row s d))
    (hk : k = s.live.k+d+1) (hr : rs.length = 2^d-1) (hx : xs.length = 2^d) :
    Solved k rs xs 0 := by
  subst k
  obtain ⟨a,g⟩ := Parcel.finish rs (xs.map Row.parcel) hr (by rwa [List.length_map])
  rw [stack_eq,stack_eq,List.map_map,List.map_map] at g
  refine ⟨a,g.change ?_⟩
  rw [Nat.add_sub_cancel,zero_add,add_comm]
  rfl

namespace Policy
variable {s : Shelf} (p : Policy s) (d k : ℕ)
    (rs : List ℕ) (ys : List (Duo (Row s (d+1)))) (xs : List (Row s (d+1)))

def account (f : List (Mark s) → ℝ) :=
  (ys.map (p.rate d)).sum + ((p.task d).product (rs.zip ys)).eval f

theorem solve (f : List (Mark s) → ℝ) (h : rs.length = ys.length)
    (g : (ys.map (fun z => z.2.1) ++ ys.map (fun z => z.2.2)).Perm xs)
    (ts : List ℕ) (hw : ∀ zs : List (Result s d), zs.length = ys.length →
      Solved k ts (zs.map (p.output d)) (f (zs.map (mark d)))) :
    Solved k (rs ++ ts) xs (p.account d rs ys f) := by
  let w (zs : List (Result s d)) :=
    if e : zs.length = ys.length then (hw zs e).choose else Prog.pure .nil
  let z := fixed (k-1)*2^k
  have e := p.priced d rs ys xs h g (target k (2^k-1)) (.snd .hole (pack (ts.map single)))
    w (fun u => f u + z) (by
      intro zs hz
      rw [show w zs = (hw zs hz).choose by unfold w; rw [dite_eq_left hz]]
      exact (hw zs hz).choose_spec)
  rw [Dist.add _ f (fun _ => z),Dist.const,← add_assoc _ _ z] at e
  refine ⟨_,e.convert ?_⟩
  rw [List.map_append]
  exact (Forest.assoc _ _ _).symm.trans
    (((Forest.comm _ _).trans (pack_append _ _).symm).pairs (Same.refl _))

variable [Fintype s.live.a.S] [LinearOrder s.live.a.S]
    (P : Plan s.live.a.S) (tag : Row s (d+1) → Tag s.live.a.S) (test : s.live.a.S → Bool)

theorem advance (f : List (Mark s) → ℝ)
    (hr : rs.length = 2^(d+1)-1) (hx : xs.length = 2^(d+1))
    (hw : ∀ zs : List (Result s d), zs.length = 2^d →
      Solved k (rs.drop (2^d)) (zs.map (p.output d)) (f (zs.map (mark d)))) :
    Solved k rs xs (p.account d (rs.take (2^d)) (P.totalArrange k tag test xs) f) := by
  have he : Even xs.length := by rw [hx,pow_succ,mul_comm]; exact even_two_mul _
  have hy : (P.totalArrange k tag test xs).length = 2^d := by
    have e := P.total_length k tag test xs he
    rw [hx,pow_succ,mul_comm] at e
    omega
  have ht : (rs.take (2^d)).length = (P.totalArrange k tag test xs).length := by
    rw [List.length_take,hy,hr,pow_succ]
    omega
  have t := p.solve d k (rs.take (2^d)) _ xs f ht (P.total_permutation k tag test xs he)
    (rs.drop (2^d)) (fun zs h => hw zs (h.trans hy))
  rw [List.take_append_drop] at t
  exact t

#print axioms advance
end Policy
end Wake
end
end HeapBounds.Upper
