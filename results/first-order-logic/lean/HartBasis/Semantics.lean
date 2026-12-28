import HartBasis.Schema
import HartBasis.SingleLowerDefs

namespace HartBasis.Schema
open F SingleLower Hexagon

variable {U : Type}

theorem evalRen (e q : Bool) (R : Relations U) (s : Nat → U) (f : Nat → Nat) (x : F) :
    eval e q R s (ren f x) = eval e q R (s ∘ f) x := by
  have step (u : U) (s : Nat → U) (f : Nat → Nat) :
      cons u s ∘ liftRen f = cons u (s ∘ f) := by funext i; cases i <;> rfl
  induction x generalizing s f <;> simp_all [eval, ren, List.map_map, Function.comp_apply]

theorem mapExtend (s : Nat → U) (xs : List Nat) (g : Nat → Nat) :
    s ∘ extend xs g = extend (xs.map s) (s ∘ g) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    funext i
    cases i with
    | zero => rfl
    | succ i => exact congrFun ih i

theorem evalPlug (e q : Bool) (R : Relations U) (s : Nat → U)
    (B : Nat → F) (f g : Nat → Nat) (x : F) :
    eval e q R s (plug B f g x) =
      eval e q (fun r vs => eval e q R (extend vs (s ∘ g)) (B r)) (s ∘ f) x := by
  induction x generalizing s f g with
  | unit | eqv => rfl
  | atom => simp only [plug, evalRen, eval, mapExtend, List.map_map]
  | meet _ _ ih jh => simp only [plug, eval, ih, jh]
  | neg _ ih => simp only [plug, eval, ih]
  | ex x ih =>
    have step (u : U) : cons u s ∘ liftRen f = cons u (s ∘ f) := by
      funext i; cases i <;> rfl
    have skip (u : U) : cons u s ∘ (Nat.succ ∘ g) = s ∘ g := rfl
    simp only [plug, eval, ih, step, skip]

theorem preserve {L : Family} {x y : F} (e q : Bool)
    (ok : ∀ p ∈ L, Holds e q p) (d : Derives L x y) (R : Relations U) (s : Nat → U) :
    eval e q R s x ↔ eval e q R s y := by
  induction d generalizing s with
  | refl => rfl
  | symm _ ih => exact (ih s).symm
  | trans _ _ ih jh => exact (ih s).trans (jh s)
  | prod _ _ ih jh => exact and_congr (ih s) (jh s)
  | underNeg _ ih => exact not_congr (ih s)
  | underEx _ ih => exact and_congr_right fun _ => exists_congr fun u => ih (cons u s)
  | assoc => exact and_assoc
  | comm => exact and_comm
  | one => simp [eval]
  | pull x y =>
    have skip (u : U) : cons u s ∘ Nat.succ = s := rfl
    simp only [eval, wk, evalRen, skip]
    constructor
    · rintro ⟨h,u,hx,hy⟩
      exact ⟨hx,h,u,hy⟩
    · rintro ⟨hx,h,u,hy⟩
      exact ⟨h,u,hx,hy⟩
  | exch x =>
    have flip (u v : U) : cons v (cons u s) ∘ exchange = cons u (cons v s) := by
      funext i; cases i with
      | zero => rfl
      | succ i => cases i <;> rfl
    simp only [eval, evalRen, flip]
    constructor <;> rintro ⟨h,u,k,v,a⟩ <;> exact ⟨k,v,h,u,a⟩
  | diagonal => simp [eval]
  | swap => simp [eval, eq_comm]
  | edge =>
    simp only [eval]
    exact and_congr_right fun h =>
      ⟨fun k b => (h b).trans (k b), fun k b => (h b).symm.trans (k b)⟩
  | dup => simp [eval]
  | law p hp B f =>
    rw [evalPlug, evalPlug]
    exact ok p hp U _ _


theorem noEdges (R : Relations U) (s : Nat → U) (x : F) (h : edges x = 0) :
    eval false true R s x = eval true true R s x := by
  induction x generalizing s <;> simp_all [eval, edges]

theorem noBinders (R : Relations U) (s : Nat → U) (x : F) (h : binders x = 0) :
    eval true false R s x = eval true true R s x := by
  induction x generalizing s <;> simp_all [eval, binders]

theorem needsEdge {L : Family} (h : Basis L) :
    ∃ p ∈ L, 0 < edges p.1 + edges p.2 := by
  apply Classical.byContradiction
  intro none
  have ok : ∀ p ∈ L, Holds false true p := by
    intro p hp U R s
    have z : edges p.1 + edges p.2 = 0 :=
      Nat.eq_zero_of_not_pos fun pos => none ⟨p,hp,pos⟩
    rw [noEdges R s p.1 (by omega), noEdges R s p.2 (by omega)]
    exact h.1 p hp U R s
  have bad := preserve false true ok (h.2.sub (atom 0 [0]) 0 1)
    (fun _ xs => xs = [true]) (fun i => decide (i = 0))
  simp [eval, atVar, ren, push] at bad

theorem needsBinder {L : Family} (h : Basis L) :
    ∃ p ∈ L, 0 < binders p.1 + binders p.2 := by
  apply Classical.byContradiction
  intro none
  have ok : ∀ p ∈ L, Holds true false p := by
    intro p hp U R s
    have z : binders p.1 + binders p.2 = 0 :=
      Nat.eq_zero_of_not_pos fun pos => none ⟨p,hp,pos⟩
    rw [noBinders R s p.1 (by omega), noBinders R s p.2 (by omega)]
    exact h.1 p hp U R s
  have bad := preserve true false ok (h.2.ei unit 0)
    (fun _ _ => True) (fun _ => ())
  simp [eval, atVar, ren] at bad

theorem singleton (f : Nat → Bool) (x : F) (s : Nat → Unit) :
    eval true true (fun r _ => f r = true) s x ↔ bv f (erase x) = true := by
  induction x generalizing s <;> simp_all [eval, bv, erase]

theorem boolean {p : Law} (h : Valid p) (f : Nat → Bool) :
    bv f (erase p.1) = bv f (erase p.2) := by
  have a := h Unit (fun r _ => f r = true) (fun _ => ())
  rw [singleton, singleton] at a
  simpa using a

end HartBasis.Schema
