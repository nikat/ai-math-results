import MSSC.PackVectorFilter

/-! RAM programs for the operations on unused positions. The third
map converts a guess of their colours to the fixed required order. -/
namespace MSSC.Edition2.Rows
open Covering IndexCode
variable {I : Type} {S : Scope I} {k : I → Nat}
    {v w : I → Word} {p : I → List Nat}

theorem inverse_readable (n : Reads S k) (small : Poly S.n k) (a : VectorRead S p) :
    VectorRead S (fun i => inverse (k i) (p i)) := by
  apply (VectorRead.range n small).map (f:=fun i => (p i).idxOf)
  intro J D q h j c _
  exact (a.view h).idxOf (a:=j) c

theorem bucket_readable (a : VectorRead S v) (c : Tint) :
    VectorRead S (fun i => bucket (fun j => (v i)[j]?.getD default)
      (List.range (v i).length) c) := by
  unfold bucket
  apply (VectorRead.range a.length a.size).filter
  intro J D q h j u _
  let x := fun i => (v (q i))[j i]?.getD default
  have r : Reads D (fun i => (x i).val) := a.get h (j:=j) u
  apply (r.ite_eq (.const _ c.val) (.const _ 1) (.const _ 0)).congr
  intro i
  change (if (x i).val = c.val then 1 else 0) = ((x i) == c).toNat
  by_cases e : x i=c
  · simp [e]
  rw [beq_eq_false_iff_ne.mpr e,ite_eq_right (fun t => e (Fin.ext t))]
  rfl

theorem colour_readable (a : VectorRead S v) :
    VectorRead S (fun i => byColour (v i)) :=
  ((bucket_readable a 0).append (bucket_readable a 1)).append (bucket_readable a 2)

theorem assign_readable (a : VectorRead S v) (b : VectorRead S w) (x : VectorRead S p) :
    VectorRead S (fun i => assign (v i) (w i) (p i)) :=
  (inverse_readable b.length b.size (colour_readable b)).readOrder
    ((colour_readable a).readOrder x)

theorem spell_readable {f : I → Tint → Nat}
    (r : ∀ c, Reads S (fun x => f x c)) (bound : ∀ c, Poly S.n (fun x => f x c)) :
    VectorRead S (fun i => spell (f i)) :=
  let part := fun c : Tint =>
    VectorRead.replicate (v:=fun _ => c) (r c) (bound c) (.const _ c.val)
  ((part 0).append (part 1)).append (part 2)

theorem count_readable (a : VectorRead S v) (c : Tint) :
    Reads S (fun i => (v i).count c) :=
  a.count (a:=fun _ => c) (.const _ c.val)

theorem minus_readable (a : VectorRead S v) (b : VectorRead S w) :
    VectorRead S (fun i => minus (v i) (w i)) :=
  spell_readable (f:=fun x c => (v x).count c - (w x).count c)
    (fun c => (count_readable a c).sub (count_readable b c))
    (fun _ => a.size.le (fun _ => Nat.le_trans (Nat.sub_le ..) List.count_le_length))

theorem repeat_readable (a : VectorRead S v) (len : Reads S k) (small : Poly S.n k) :
    VectorRead S (fun i => repeatWord (k i) (v i)) := by
  have b := (VectorRead.range len small).flat (f:=fun i _ => v i)
    a.length a.size (fun _ _ _ => rfl) (fun h _ _ _ => a.view h)
  apply b.congr
  intro i
  rw [List.flatMap_def,List.map_const',List.length_range]
  rfl

theorem ternary_readable {z : I → Nat} (x : Reads S z) (n : Reads S k) (small : Poly S.n k) :
    VectorRead S (fun i => (List.range (k i)).map (ternary (z i))) := by
  apply (VectorRead.range n small).map
  intro J E q h j c mem
  have lt := (small.view h).le (b:=j) (fun i => Nat.le_of_lt (List.mem_range.mp (mem i)))
  exact (x.view h).digit (.const _ 3) (k:=j) c lt

end MSSC.Edition2.Rows
