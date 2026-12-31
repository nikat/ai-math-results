import MSSC.PackEvidenceBound

/-! A hit in a sorted layer gives a legal cut in the reordered
coordinates. The projection onto the output commutes with all
three tests of next bits. -/
namespace MSSC.Edition2.Evidence
open RAM RAM.Flow Covering Mixed Dense Dense.Contraction

variable {g : Nat} (t : Tape g) (r : Roles) (e d b : Nat)

def Eligible {n : Nat} (c : Cut n) :=
  Legal c ∧ ∃ a l b, a ≤ l ∧ l ≤ b ∧ a+l+b = n ∧
    ones n c.2.val = a ∧ ones n (other c.1 c.2).val = b

def Found (j : Nat) (P : MomentK.Payload t.n) :=
  ∃ c : Cut t.n, Eligible c ∧ residualAt t r c.2 (other c.1 c.2) c.1 = 0 ∧
    output (leg r) c.2.val (other c.1 c.2).val c.1.val = j ∧
    0 < P c.2 (other c.1 c.2) c.1

theorem ordered_iff (j : Nat) :
    Ordered t.n (leg r) (X t r e d) (Y t r e d) (Z t r e d) j ↔
      Found t r j (channel t r e d) := by
  constructor
  · rintro ⟨a,l,b,lo,hi,len,x,y,z,hx,hy,hz,union,left,right,test,addr,pos⟩
    let i : Index t.n := ⟨z,hz⟩
    let u : Index t.n := ⟨x,hx⟩
    let w : Index t.n := ⟨y,hy⟩
    obtain ⟨legal,eq⟩ := (union_iff u w i).mp union
    refine ⟨(i,u),⟨legal,a,l,b,lo,hi,len,left,?_⟩,?_,?_,?_⟩
    · change ones t.n (other i u).val = b
      rw [eq]
      exact right
    · change residualAt t r u (other i u) i = 0
      rw [eq,← gap_eq t r e d]
      exact test
    · change output (leg r) u.val (other i u).val i.val = j
      rw [eq]
      exact addr
    · change 0 < channel t r e d u (other i u) i
      rw [eq,← weight_eq t r e d]
      exact pos
  · rintro ⟨⟨i,u⟩,⟨ok,a,l,b,lo,hi,len,left,right⟩,eq,dst,pos⟩
    let w := other i u
    refine ⟨a,l,b,lo,hi,len,u.val,w.val,i.val,u.isLt,w.isLt,i.isLt,
      (union_iff u w i).mpr ⟨ok,rfl⟩,left,right,?_,dst,?_⟩
    · rw [gap_eq]; exact eq
    · rw [weight_eq]; exact pos

theorem split_payload (j : Nat) (hb : b < 2) :
    Found t r j (payload t r b) ↔
      if b = 0 then Found t r j (channel t r 0 0)
      else Found t r j (channel t r 1 0) ∨ Found t r j (channel t r 0 1) := by
  unfold Found payload channel
  simp only [EmitK.channels _ _ _ _ _ _ b _ _ _ hb,EmitK.select]
  by_cases h : b = 0
  · simp only [h,ite_true]
  · simp only [ite_eq_right h]
    constructor
    · rintro ⟨c,ok,eq,dst,pos⟩
      rcases (show 0 < channel t r 1 0 c.2 (other c.1 c.2) c.1 ∨
          0 < channel t r 0 1 c.2 (other c.1 c.2) c.1 by unfold channel; omega) with a|a
      · exact .inl ⟨c,ok,eq,dst,a⟩
      · exact .inr ⟨c,ok,eq,dst,a⟩
    · rintro (⟨c,ok,eq,dst,pos⟩|⟨c,ok,eq,dst,pos⟩)
      · exact ⟨c,ok,eq,dst,Int.add_pos_of_pos_of_nonneg pos (channel_nonneg ..)⟩
      · exact ⟨c,ok,eq,dst,Int.add_pos_of_nonneg_of_pos (channel_nonneg ..) pos⟩

end MSSC.Edition2.Evidence
