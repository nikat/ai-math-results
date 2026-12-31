import MSSC.PackRectangle

/-! Finite linear combinations of coordinate probes. A row can be built
without enumerating the full alphabet of the source tensor. -/
namespace MSSC.Pack
variable {X Y Z I : Type} {d e n : Nat}

abbrev Row (X : Type) := Int → (X → Int) → Int

inductive Linear : Nat → Row X → Prop where
  | zero : Linear 0 (fun _ _ => 0)
  | probe (x : X) : Linear 0 (fun _ f => f x)
  | add {d : Nat} {r s : Row X} : Linear d r → Linear d s → Linear d (fun q f => r q f + s q f)
  | scale {d e : Nat} {r : Row X} {g : Int → Int} : Degree e g → Linear d r →
      Linear (e+d) (fun q f => g q * r q f)
  | mono {d e : Nat} {r : Row X} : Linear d r → d ≤ e → Linear e r

namespace Linear
variable {r : Row X} {s : Row Y}

theorem neg (h : Linear d r) : Linear d (fun q f => -r q f) := by
  simpa using scale (Degree.const 0 (-1)) h

theorem sub {u : Row X} (h : Linear d r) (hu : Linear d u) :
    Linear d (fun q f => r q f - u q f) := by
  simpa [Int.sub_eq_add_neg] using h.add hu.neg

theorem sum (xs : List I) (u : I → Row X) (h : ∀ i ∈ xs, Linear d (u i)) :
    Linear d (fun q f => accum xs (fun i => u i q f)) := by
  induction xs with
  | nil => exact zero.mono (Nat.zero_le d)
  | cons a xs ih =>
    exact (h a (by simp)).add (ih fun i hi => h i (List.mem_cons_of_mem _ hi))

theorem compose (h : Linear d r) (u : X → Row Y) (hu : ∀ i, Linear e (u i)) :
    Linear (d+e) (fun q f => r q (fun i => u i q f)) := by
  induction h with
  | zero => exact zero.mono (Nat.zero_le _)
  | probe x => simpa using hu x
  | add _ _ ih ik => exact ih.add ik
  | scale a _ ih => simpa only [Nat.add_assoc] using scale a ih
  | mono _ le ih => exact ih.mono (Nat.add_le_add_right le _)

theorem pair (h : Linear d r) (k : Linear e s) :
    Linear (d+e) (fun q (f : X × Y → Int) => r q (fun x => s q (fun y => f (x,y)))) := by
  refine h.compose (fun x q f => s q (fun y => f (x,y))) ?_
  intro x
  exact k.compose (e:=0) (fun y _ f => f (x,y)) (fun y => probe _)

theorem degree (h : Linear d r) (u : X → Int → Int) (hu : ∀ i, Degree e (u i)) :
    Degree (d+e) (fun q => r q (fun i => u i q)) := by
  induction h with
  | zero => exact Degree.const _ _
  | probe x => simpa using hu x
  | add _ _ ih ik => exact ih.add ik
  | scale a _ ih => simpa only [Nat.add_assoc] using a.mul ih
  | mono _ le ih => exact ih.mono (Nat.add_le_add_right le _)

theorem mul_right (h : Linear d r) (q : Int) (a : X → Int) (b : Int) :
    r q (fun x => a x * b) = r q a * b := by
  induction h with
  | zero => simp
  | probe => rfl
  | add _ _ ih ik => dsimp only; rw [ih,ik,Int.add_mul]
  | scale _ _ ih => dsimp only; rw [ih,Int.mul_assoc]
  | mono _ _ ih => exact ih

theorem mul_left (h : Linear d r) (q : Int) (b : Int) (a : X → Int) :
    r q (fun x => b * a x) = b * r q a := by
  simp only [Int.mul_comm b,h.mul_right]

theorem plus (h : Linear d r) (q : Int) (a b : X → Int) :
    r q (fun x => a x + b x) = r q a + r q b := by
  induction h with
  | zero => simp
  | probe => rfl
  | add _ _ ih ik => dsimp only; rw [ih,ik]; omega
  | scale _ _ ih => dsimp only; rw [ih,Int.mul_add]
  | mono _ _ ih => exact ih

theorem null (h : Linear d r) (q : Int) : r q (fun _ => 0) = 0 := by
  simpa using h.mul_right q (fun _ => 0) 0

theorem swap (h : Linear d r) (k : Linear e s) (q : Int) (f : X → Y → Int) :
    r q (fun x => s q (f x)) = s q (fun y => r q (fun x => f x y)) := by
  induction h with
  | zero => exact (k.null q).symm
  | probe => rfl
  | add _ _ ih ik => dsimp only; rw [ih,ik,k.plus]
  | scale _ _ ih => dsimp only; rw [ih,k.mul_left]
  | mono _ _ ih => exact ih

theorem dist (h : Linear d r) (q : Int) (xs : List I) (f : X → I → Int) :
    r q (fun x => accum xs (f x)) = accum xs (fun i => r q (fun x => f x i)) := by
  induction xs with
  | nil => exact h.null q
  | cons a xs ih => simp only [accum_cons,h.plus,ih]

theorem congr (h : Linear d r) (q k : Int) (u v : X → Int)
    (eq : ∀ x, ∃ b, u x = v x + k*b) : ∃ b, r q u = r q v + k*b := by
  let b := fun x => Classical.choose (eq x)
  have hb : ∀ x, u x = v x + k*b x := fun x => Classical.choose_spec (eq x)
  exact ⟨r q b,by rw [funext hb,h.plus,h.mul_left]⟩

end Linear

theorem Degree.raise {f : Int → Int} (h : Degree d f) (k : Nat) :
    Degree (k*d) (fun q => f (q^k)) := by
  obtain ⟨a,rfl⟩ := h
  refine ⟨_,Eq.trans ?_ (compress (List.range (d+1)) (fun i => k*i) a ?_)⟩
  · funext q; simp [curve,eval,Int.pow_mul]
  · intro i hi
    exact Nat.mul_le_mul_left k (by simp at hi; omega)

theorem Linear.raise {r : Row X} (h : Linear d r) (k : Nat) :
    Linear (k*d) (fun q f => r (q^k) f) := by
  induction h with
  | zero => exact zero
  | probe x => exact probe _
  | add _ _ ih ik => exact ih.add ik
  | scale a _ ih => rw [Nat.mul_add]; exact scale (a.raise k) ih
  | mono _ le ih => exact ih.mono (Nat.mul_le_mul_left _ le)

end MSSC.Pack
