import ClockSpectra.MixedArithmetic
import ClockSpectra.EqualWords
import ClockSpectra.MixedWords
import ClockSpectra.TraceOdd

/-! Mixed stripes in both balanced source pairs give class I. -/
namespace ClockSpectra.Trace.Mixed
variable {H : Family} {u v : Nat}

theorem doubleLaw (h : MixedSteps H u v) :
    Law H false (fun k l m => 3*(m:Int) - (u+2*(v:Int))*k - (2*(u:Int)+v)*l)
      (2*(u+2*(v:Int))) 0 := by
  intro k l m hm
  obtain ⟨x,z,t,hl,hr,hx,ht,he,_⟩ := h k l m hm
  have ht' := congrArg (fun n : Nat => (n:Int)) ht
  simp only [Int.natCast_mul,Int.natCast_add] at ht'
  have hx' : (z:Int)=2*l-x := by omega
  refine ⟨x,k,z,k,t,(l:Int)-x,k,hl,hr,by omega,⟨hx,rfl,rfl⟩,?_,?_,by omega,rfl⟩
  · dsimp; rw [hx'] <;> grind
  · dsimp; rw [hx'] <;> grind

theorem equalLaw (h : EqualSteps H u v) :
    Law H true (fun k l m => (m:Int) - (v:Int)*k - (u:Int)*l)
      ((v:Int)+u) ((v:Int)-u) := by
  intro k l m hm
  obtain ⟨x,y,z,w,t,hl,hr,hx,hy,ht,hs,_⟩ := h k l m hm
  have ht' := congrArg (fun n : Nat => (n:Int)) ht
  simp only [Int.natCast_mul,Int.natCast_add] at ht'
  have hx' : (z:Int)=k+(l:Int)-x := by omega
  have hy' : (w:Int)=k+(l:Int)-y := by omega
  refine ⟨x,y,z,w,t,(k:Int)+l-x-y,(y:Int)-x,hl,hr,hs,⟨hx,hy⟩,?_,?_,by omega,by omega⟩
  · dsimp; rw [hx'] <;> grind
  · dsimp; rw [hx'] <;> grind

theorem double_even (h : MixedSteps H u v) (hp : 0 < u) {k l m} (hm : H k l m) :
    m%2=0 := by
  obtain ⟨_,_,_,_,_,_,he,_⟩ := h _ _ _ hm
  exact length_even (force (doubleLaw h) (by omega) (fun _ => rfl) _ _ _ hm) he

theorem equal_even (h : EqualSteps H u v) (hp : 0 < u) {k l m} (hm : H k l m) :
    m%2=0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,he,_⟩ := h _ _ _ hm
  exact length_even (force (equalLaw h) (by omega) (by simp) _ _ _ hm) he

def test (P : Rules) : Bool :=
  decide (P 2 = [2] ∧ 0 < extraA P ∧
    (((P 0).count 0 = 0 ∧ (P 0).count 1 = 2 ∧ (P 1).count 0 = 2 ∧ (P 1).count 1 = 0 ∧
       (stripe false (P 0)).count 1 = 1 ∧ (stripe false (P 1)).count 0 % 2 = 0) ∨
     ((P 0).count 0 = 1 ∧ (P 0).count 1 = 1 ∧ (P 1).count 0 = 1 ∧ (P 1).count 1 = 1 ∧
       (stripe false (P 0)).count 0 + (stripe false (P 0)).count 1 = 1 ∧
       (stripe false (P 1)).count 0 + (stripe false (P 1)).count 1 ≠ 1)))

theorem test_sound {P : Rules} (h : test P = true) : HasClass P .I := by
  unfold test at h
  obtain ⟨hc,hp,h⟩ := of_decide_eq_true h
  apply no_consecutive
  intro k l i j n g g'
  rcases h with ⟨ha,hx,hy,hb,hs,ht⟩|⟨ha,hx,hy,hb,hs,ht⟩
  · have he := mixed_steps hc ha hx hy hb hs ht
    have := double_even he hp g
    have := double_even he hp g'
    omega
  · have he := equal_steps hc ha hx hy hb hs ht
    have := equal_even he hp g
    have := equal_even he hp g'
    omega

end ClockSpectra.Trace.Mixed
