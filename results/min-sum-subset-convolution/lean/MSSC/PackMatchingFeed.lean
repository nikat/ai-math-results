import MSSC.PackMatching

/-! Turn one interval into a stream. In count mode the interval
length depends on the trial but the stream still has length one. -/
namespace MSSC.Edition2.Sort.Matching
open Scatter

variable {I U : Type} {S : Scope I} {D : Scope U} {q : U → I}
    {w : I → Matching} {x : ∀ i, Fin (w (q i)).left} {emit : Bool}

structure Input (S : Scope I) (w : I → Matching) : Prop where
  left : Reads S (fun i => (w i).left)
  right : Buckets.Input S (fun i => (w i).b)
  ask : Reads (S.pick (fun i => (w i).left)) (fun i => (w i.1).ask i.2)
  item : ∀ {U : Type} {D : Scope U} {q : U → I}, Extends S D q →
    ∀ (x : ∀ j, Fin (w (q j)).left) (y : ∀ j, Fin (w (q j)).b.n),
      Reads D (fun j => (x j).val) → Reads D (fun j => (y j).val) →
        Reads D (fun j => ((w (q j)).item (x j) (y j)).1) ∧
        Read D (fun j => ((w (q j)).item (x j) (y j)).2)

theorem Input.feed (h : Input S w) (ctx : Extends S D q)
    (idx : Reads D (fun i => (x i).val))
    (records : Records D (fun i => ((w (q i)).interval (x i)).map Fin.val)) (emit : Bool) :
    Contributions D (fun i => (w (q i)).stream emit (x i)) := by
  let ys := fun i => (w (q i)).interval (x i)
  have size : Reads D (fun i => (ys i).length) :=
    records.count.congr (fun _ => List.length_map _)
  cases emit
  · refine ⟨(Reads.const D 1).congr fun _ => rfl,?_⟩
    intro J F y c j a lt
    have eq : j = fun _ => 0 := funext fun i => Nat.eq_zero_of_le_zero
      (Nat.le_of_lt_succ (show j i < 1 from lt i))
    subst j
    exact ⟨Reads.const F 0,size.view c⟩
  · refine ⟨size.congr fun _ => (List.length_map _).symm,?_⟩
    intro J F y c j a lt
    have k (i : J) : j i < (ys (y i)).length := by
      have h := lt i
      rw [stream,ite_eq_left rfl,List.length_map] at h
      exact h
    let z := fun i => (ys (y i))[j i]'(k i)
    have rank : Reads F (fun i => (z i).val) := by
      have r (i : J) : j i < ((ys (y i)).map Fin.val).length := by
        rw [List.length_map];exact k i
      apply (records.get c a r).congr
      intro i
      change ((ys (y i)).map Fin.val)[j i]?.getD 0 = _
      rw [List.getElem?_eq_getElem (r i),List.getElem_map]
      rfl
    have eq (i : J) :
        (((w (q (y i))).stream true (x (y i)))[j i]?.getD (0,0)) =
          (w (q (y i))).item (x (y i)) (z i) := by
      rw [List.getElem?_eq_getElem (lt i)]
      simp only [stream,↓reduceIte,List.getElem_map]
      rfl
    simp only [eq]
    exact h.item (ctx.trans c.extendsTo) _ z (idx.view c) rank

def Bounded (w : Matching) (emit : Bool) (L : Nat) :=
  (emit = false → 0 < L) ∧ (emit = true → ∀ x y, (w.item x y).1 < L)

theorem Bounded.fits {w : Matching} {L : Nat} (b : w.Bounded emit L)
    (x : Fin w.left) (r : Nat × Int) (hr : r ∈ w.stream emit x) : r.1 < L := by
  cases emit
  · simp [stream] at hr
    exact hr ▸ b.1 rfl
  · obtain ⟨y,_,rfl⟩ := List.mem_map.mp hr
    exact b.2 rfl _ _

end MSSC.Edition2.Sort.Matching
