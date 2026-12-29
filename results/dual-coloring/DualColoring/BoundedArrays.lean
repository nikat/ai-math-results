import DualColoring.BoundedLoop

/-!
# Word implementation of array constructors

A saturated polynomial cap is sufficient for the loop count. Its other
operand already fits in a word, including in a nested dense traversal.
-/
namespace DualColoring.Uniform.Bounded.VM
open Machine (Val)
open Heap

variable {w : Nat} {b : Bool} {n k : Word w}

theorem count_val (n x : Word w) (d : Nat) :
    (least x (Word.cap n d)).val = min x.val ((n.val+2)^d) := by
  rw [least_val,Word.cap_val]
  omega

theorem sim_build (d : Nat) {x : Code false} {f : Code b} (hx : Sim n k x) (hf : Sim n k f) :
    Sim n k (.build d x f) := by
  intro fit hk S env s rep fresh room r
  rw [Fits] at fit
  rw [Code.rate] at room ⊢
  obtain ⟨T,y,wx,px,rx⟩ := hx fit.1 hk rep fresh (by omega) (.start true d f env :: r)
  have top := px.top_le
  let m := least y.n (Word.cap n d)
  let A := Source.indices (x.run n.val k.val s).n
  have hm : m.val = min (x.run n.val k.val s).n ((n.val+2)^d) := by
    unfold m
    rw [count_val,rx.n]
  have hl : m.val ≤ A.length := by rw [hm]; exact Nat.min_le_left _ _
  have hcap : m.val ≤ (n.val+2)^d := by rw [hm]; exact Nat.min_le_right _ _
  have pay : m.val * (4+f.rate n.val k.val) + m.val ≤
      (n.val+2)^d * (5+f.rate n.val k.val) := by
    rw [← Nat.mul_succ,show (4+f.rate n.val k.val).succ = 5+f.rate n.val k.val by omega]
    exact Nat.mul_le_mul_right _ hcap
  obtain ⟨alloc,buf⟩ := reserve_spec px.fresh m (by omega)
  have gr := alloc.toGrowth
  have ee := px.toGrowth.trans gr
  have src : From (reserve T m).1 .indices A := .indices _
  have a := alloc.top_eq
  obtain ⟨U,z,wf,g,fr,t,rf⟩ := loop_steps hf fit.2 hk src (rep.weaken ee.extends_)
    (alloc.fresh px.fresh) gr m hl (v := (reserve T m).2) (z := .vec []) ⟨buf.rep,buf⟩ r
    (by simp only [A,Source.extra,Nat.add_zero]; omega)
  have e : A.extra = 0 := rfl
  rw [e,Nat.add_zero] at wf t
  refine ⟨U,z,?_,⟨px.toGrowth.trans g,fr,by omega⟩,?_⟩
  · exact (((step n k (.enter S (.build d x f) env r)).trans wx.after).trans wf).mono (by omega)
  · unfold passes at rf
    rw [hm,results _ _ _ _ _ _ (fun _ _ => rfl) (fun _ _ => rfl),List.map_map] at rf
    exact rf

theorem sim_map (d : Nat) {x : Code false} {f : Code b} (hx : Sim n k x) (hf : Sim n k f) :
    Sim n k (.map d x f) := by
  intro fit hk S env s rep fresh room r
  rw [Fits] at fit
  rw [Code.rate] at room ⊢
  obtain ⟨T,y,wx,px,rx⟩ := hx fit.1 hk rep fresh (by omega) (.start false d f env :: r)
  have top := px.top_le
  let m := least y.len (Word.cap n d)
  let A := Source.data (x.run n.val k.val s)
  have hm : m.val = min (x.run n.val k.val s).v.length ((n.val+2)^d) := by
    unfold m
    rw [count_val,rx.len]
  have hl : m.val ≤ A.length := by rw [hm]; exact Nat.min_le_left _ _
  have hcap : m.val ≤ (n.val+2)^d := by rw [hm]; exact Nat.min_le_right _ _
  have pay : m.val * (4+f.rate n.val k.val) + m.val ≤
      (n.val+2)^d * (5+f.rate n.val k.val) := by
    rw [← Nat.mul_succ,show (4+f.rate n.val k.val).succ = 5+f.rate n.val k.val by omega]
    exact Nat.mul_le_mul_right _ hcap
  obtain ⟨alloc,buf⟩ := reserve_spec px.fresh m (by omega)
  have gr := alloc.toGrowth
  have ee := px.toGrowth.trans gr
  have src : From (reserve T m).1 (.data y) A := .data (rx.weaken gr.extends_)
  have a := alloc.top_eq
  obtain ⟨U,z,wf,g,fr,t,rf⟩ := loop_steps hf fit.2 hk src (rep.weaken ee.extends_)
    (alloc.fresh px.fresh) gr m hl (v := (reserve T m).2) (z := .vec []) ⟨buf.rep,buf⟩ r
    (by simp only [A,Source.extra,Nat.add_zero]; omega)
  have e : A.extra = 0 := rfl
  rw [e,Nat.add_zero] at wf t
  refine ⟨U,z,?_,⟨px.toGrowth.trans g,fr,by omega⟩,?_⟩
  · exact (((step n k (.enter S (.map d x f) env r)).trans wx.after).trans wf).mono (by omega)
  · unfold passes at rf
    rw [hm,results _ _ _ _ _ _ (fun _ _ => rfl) (fun _ _ => rfl)] at rf
    have fetch : (List.range (min (x.run n.val k.val s).v.length ((n.val+2)^d))).map A.fetch =
        (x.run n.val k.val s).v.take ((n.val+2)^d) := take_fetch _ _
    rw [fetch] at rf
    exact rf

end DualColoring.Uniform.Bounded.VM
