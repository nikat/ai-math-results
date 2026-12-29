import HeapBounds.UpperDriver

/-! An optional guard test between the open left maximum and the
right root selects one physical fork. In the second case the two
root labels change sides. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation.Concrete
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest
namespace Layout
variable {n v h p : ℕ} {a : Level n v h p} {l : Layout a}
variable {e : IsEmpty a.Pending} {d : l.Driver}

def choose (l : Layout a) (alt : Bool) (p : ℕ) (k : l.K) (y q : ℕ) (j : l.K)
    (w : l.Fork → Prog) : Prog :=
  if alt then
    greater p y (w (.e0 p k (y,.inl (q,j)))) (w (.e1 q j (y,.inl (p,k))))
  else w (.dir (.inl (p,k)) (y,.inl (q,j)))

def dual (l : Layout a) (k j : l.K) : a.Pair := (l.known k,l.known j)

theorem choice_ok (t : Target) (c : Ctx) (alt : Bool) (p : ℕ) (k : l.K) (y q : ℕ)
    (j : l.K) (w : l.Fork → Prog) (f : a.Directed → ℝ)
    (ok : ∀ z, t.Paid (c.plug (l.forkOrder z)) (w z) (f (l.forkState z))) :
    t.Paid (c.plug (race p y (l.rest k) (.top q (l.rest j))))
      (l.choose alt p k y q j w) ((a.choice alt (l.dual k j)).eval f + Level.bit alt) := by
  cases alt
  · simp only [choose,Level.choice,Level.bit,Bool.false_eq_true,ite_false,Nat.cast_zero,add_zero,
      Dist.point]
    exact ok (.dir (.inl (p,k)) (y,.inl (q,j)))
  · simp only [choose,Level.choice,Level.bit,ite_true,Nat.cast_one,Dist.mix,Dist.point]
    apply Target.compare (Prob.ratio (n-1) (2*n-1) (by omega))
    · simp only [Prob.ratio,size_top]
      have b : n - 1 = (l.rest k).size + 1 := by have := l.ksize k; omega
      have g : 2*n - 1 = (l.rest k).size + 1 + ((l.rest j).size + 1 + 1) := by
        have := l.ksize j
        have := l.ksize k
        omega
      rw [b,g]
      push_cast
      rfl
    · exact ok (.e0 p k (y,.inl (q,j)))
    · exact ok (.e1 q j (y,.inl (p,k)))

def form (l : Layout a) (e : IsEmpty a.Pending) (d : l.Driver) (alt : Bool)
    (x s p : ℕ) (k : l.K) (y q : ℕ) (j : l.K) (w : (l.next e).Group → Prog) : Prog :=
  l.choose alt p k y q j fun z => (l.next e).vacant (l.climb e d) x s z w

theorem Sound.form_ok (hd : l.Sound e d) (t : Target) (c : Ctx)
    (alt : Bool) (x s p : ℕ) (k : l.K) (y q : ℕ) (j : l.K)
    (w : (l.next e).Group → Prog) (f : a.Next → ℝ)
    (ok : (l.next e).onGroup t c w f) :
    t.Paid (c.plug (insert x (top s (race p y (l.rest k) (.top q (l.rest j))))))
      (l.form e d alt x s p k y q j w)
      ((a.form (Dist.point (l.dual k j)) alt).price f + Level.bit alt) := by
  let C := (c.snd (single x)).above s
  let g (z : a.Directed) := ((a.upper e).vacant true z).price f
  have b := choice_ok t C alt p k y q j (fun z => (l.next e).vacant (l.climb e d) x s z w)
    g (fun z => hd.raised.vacancy t c x s z w f ok)
  apply b.change
  simp only [g,Step.price,Level.form,Level.selected,Dist.bind,Dist.point,Step.lift,Step.sample,Dist.add]
  rfl

end Layout

end
end HeapBounds.Upper
