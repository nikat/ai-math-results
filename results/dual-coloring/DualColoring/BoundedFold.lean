import DualColoring.BoundedLoop

/-!
# Reductions and dense traversals on finite memory

A reduction carries a single accumulator. A dense traversal reserves
one result cell per mask and pays for decoding within the per-mask rate.
-/
namespace DualColoring.Uniform.Bounded.VM
open Machine (Val put decoding)
open Heap Square Convolution

variable {w : Nat} {n k : Word w} {b : Bool}

theorem sim_fold (d : Nat) {x : Code false} {z f : Code b}
    (hx : Sim n k x) (hz : Sim n k z) (hf : Sim n k f) :
    Sim n k (.fold d x z f) := by
  intro fit hk S env s rep fresh room r
  rw [Fits] at fit
  rw [Code.rate] at room ⊢
  obtain ⟨A,a,wx,px,rx⟩ := hx fit.1 hk rep fresh (by omega) (.seedOf d z f env :: r)
  have atA := px.top_le
  obtain ⟨B,v,wz,pz,rz⟩ := hz fit.2.1 hk (rep.weaken px.toGrowth.extends_)
    px.fresh (by omega) (.seeded d a f env :: r)
  have atB := pz.top_le
  let ab := px.toGrowth.trans pz.toGrowth
  let u := x.run n.val k.val s
  let m := least a.len (Word.cap n d)
  have size : a.len.val = u.v.length := rx.len
  have eqm : m.val = min u.v.length ((n.val+2)^d) := by
    unfold m
    rw [least_val,Word.cap_val]
    omega
  have le := Nat.mul_le_mul_right (5 + f.rate n.val k.val)
    (show m.val ≤ (n.val+2)^d by omega)
  have cost : m.val * (4+f.rate n.val k.val) ≤
      (n.val+2)^d * (5+f.rate n.val k.val) :=
    Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) le
  obtain ⟨T,y,walk,g,fresh',top,out⟩ := loop_steps hf fit.2.2 hk
    (.reduce (rx.weaken pz.toGrowth.extends_)) (rep.weaken ab.extends_)
    pz.fresh (.refl B) m (show m.val ≤ u.v.length by omega) ⟨rz,True.intro⟩ r
    (by simp only [Source.extra,Nat.add_zero]; omega)
  simp only [Source.extra,Nat.add_zero] at top walk
  refine ⟨T,y,?_,⟨ab.trans g,fresh',by omega⟩,?_⟩
  · have init := step n k (.enter S (.fold d x z f) env r)
    exact (((init.trans wx.after).trans wz.after).trans walk).mono (by omega)
  · have e : (List.range (min u.v.length ((n.val+2)^d))).map (Source.reduce u).fetch =
        u.v.take ((n.val+2)^d) := take_fetch _ _
    rw [passes,eqm,e] at out
    exact out

theorem sim_dense {t f : Code false} (ht : Sim n k t) (hf : Sim n k f) :
    Sim n k (.dense t f) := by
  intro fit hk S env s rep fresh room r
  rw [Fits] at fit
  rw [Code.rate] at room ⊢
  obtain ⟨A,a,wt,pt,rt⟩ := ht fit.1 hk rep fresh (by omega) (.dense f env :: r)
  have atA := pt.top_le
  let u := least a.n k
  let m := Word.satPow u
  have eq : u.val = min (t.run n.val k.val s).n k.val := by
    rw [show u = least a.n k by rfl,least_val,rt.n]
  have le : u.val ≤ k.val := by omega
  have hpow := Nat.pow_le_pow_right Nat.zero_lt_two le
  have hsmall : 2^u.val < 2^w := Nat.lt_of_le_of_lt hpow hk
  have eqm : m.val = 2^u.val := by
    unfold m
    rw [Word.satPow_val,Nat.min_eq_left (by omega)]
  have cost : m.val + m.val * (4+2*u.val+f.rate n.val k.val) ≤
      2^k.val * (5+2*k.val+f.rate n.val k.val) := by
    rw [Nat.add_comm m.val, ← Nat.mul_succ]
    exact Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨alloc,buf⟩ := reserve_spec pt.fresh m (by omega)
  have atBuf := alloc.top_eq
  have start := pt.toGrowth.trans alloc.toGrowth
  obtain ⟨T,y,walk,g,fresh',top,out⟩ := loop_steps hf fit.2 hk
    (.bits u hsmall) (rep.weaken start.extends_) (alloc.fresh pt.fresh)
    alloc.toGrowth m (Nat.le_of_eq eqm) ⟨buf.rep,buf⟩ r
    (by simp only [Source.extra]; omega)
  simp only [Source.extra] at top walk
  refine ⟨T,y,?_,⟨pt.toGrowth.trans g,fresh',by omega⟩,?_⟩
  · have init := step n k (.enter S (.dense t f) env r)
    exact ((init.trans wt.after).trans walk).mono (by omega)
  · have e : (List.range (2^u.val)).map (Source.bits u.val).fetch =
        (masks (layout u.val)).map put := by
      rw [← decoding,List.map_map]; rfl
    rw [passes,eqm,results _ _ _ _ _ _ (fun _ _ => rfl) (fun _ _ => rfl),
      e,List.map_map,eq] at out
    exact out

end DualColoring.Uniform.Bounded.VM
