import MSSC.PackRoundCode

/-! Reading a lane from a packed history is a positional digit read
and a division, including when the enumeration admits composite moduli. -/
namespace MSSC.Edition2.Rounds
open MSSC.FloorFilter MSSC.FloorFilter.Packed

variable {I : Type} {S : Scope I} {n B j : I → Nat} {cs : I → List Lane}

theorem read_trial (size : Reads S n) (small : Poly S.n n) (b : Reads S B)
    (r : Reads S j) (v : ∀ i, j i < trialsPerStep (n i) (B i)) :
    Access S (fun i => (h (n i),trial (n i) (B i) (j i))) := by
  have u := read_side size small b
  have lt := r.add (.const _ 1)
  have q := (lt.sub (.const _ 1)).div u
  exact ⟨read_h size small,lt.sub (u.mul q),q,(small.add (.const _ 1)).le fun _ => h_le _,
    fun i => (inside (v i)).1⟩

private theorem column (f : Lane → Nat)
    (get : ∀ {J : Type} {D : Scope J} {x : J → Lane}, Access D x → Reads D (fun i => f (x i)))
    (size : Reads S n) (small : Poly S.n n) (b : Reads S B)
    (len : Reads S (fun i => (cs i).length)) (cap : Poly S.n (fun i => (cs i).length))
    (code : Reads S (fun i => pack (n i) (B i) (cs i))) (ok : ∀ i, Fits (n i) (B i) (cs i)) :
    VectorRead S (fun i => (cs i).map f) := by
  apply VectorRead.intro (len.congr fun i => (List.length_map _).symm)
    (cap.le fun i => Nat.le_of_eq (List.length_map _))
  intro J D p view k read lt
  have u (i : J) : k i < (cs (p i)).length := by simpa only [List.length_map] using lt i
  have short : Poly D.n k := (cap.view view).le fun i => Nat.le_of_lt (u i)
  have w := read_trials size small b
  have dig := (code.view view).digit (w.view view) read short
  have valid (i : J) : pack (n (p i)) (B (p i)) (cs (p i)) /
      trialsPerStep (n (p i)) (B (p i)) ^ k i % trialsPerStep (n (p i)) (B (p i)) <
      trialsPerStep (n (p i)) (B (p i)) := by
    let a := (cs (p i))[k i]'(u i)
    have t := (ok _ a (List.getElem_mem (u i))).2
    have pos : 0 < side (n (p i)) (B (p i)) := Nat.lt_of_lt_of_le t.1 t.2.1
    exact Nat.mod_lt _ (Nat.mul_pos pos pos)
  have access := read_trial (size.view view) (small.view view) (b.view view) dig valid
  apply (get access).congr
  intro i
  rw [List.getElem?_map,List.getElem?_eq_getElem (u i),unpack (ok _) (u i)]
  rfl

theorem input (size : Reads S n) (small : Poly S.n n) (b : Reads S B)
    (len : Reads S (fun i => (cs i).length)) (cap : Poly S.n (fun i => (cs i).length))
    (code : Reads S (fun i => pack (n i) (B i) (cs i))) (ok : ∀ i, Fits (n i) (B i) (cs i)) :
    Input S cs := by
  refine ⟨column _ (fun a => a.width) size small b len cap code ok,
    column _ (fun a => a.modulus) size small b len cap code ok,
    column _ (fun a => a.factor) size small b len cap code ok,?_,
    fun i a ha => (ok i a ha).2.1⟩
  apply (cap.mul ((small.add (.const _ 1)).add (.const _ 5))).le
  intro i
  have upper (xs : List Lane) (v : Fits (n i) (B i) xs) :
      bits xs ≤ xs.length*(n i+1+5) := by
    induction xs with
    | nil => simp [bits]
    | cons a xs ih =>
      have t := ih (tail_fits v)
      rw [bits_cons,List.length_cons,Nat.succ_mul,(v _ List.mem_cons_self).1]
      have := h_le (n i)
      omega
  exact upper _ (ok i)

end MSSC.Edition2.Rounds
