import MSSC.LetterTensor

/-! A nonzero padding triple for the local tensor. On the chosen
field, the two masks are disjoint. Outside it they are complementary. -/
namespace MSSC.RAM.Flow.LetterK.Spec
open Covering DonorK Kron OrbitK

variable {s r : Nat}

private theorem pick (S : Fin s → Bool) (q : Nat) (le : q ≤ wt S) :
    ∃ E : Index s, (∀ j, bitsOf E j = true → S j = true) ∧ wt (bitsOf E) = q := by
  have pos : 0 < (slice q S).length := by
    rw [slice_length,Quota.ways_pos]
    exact le
  obtain ⟨E,hE⟩ := List.exists_mem_of_length_pos pos
  exact ⟨E,(mem_slice q S E).mp hE⟩

private theorem wt_union (S T : Fin s → Bool) (disj : ∀ j, S j = true → T j = false) :
    wt (fun j => S j || T j) = wt S + wt T := by
  unfold wt
  induction List.finRange s with
  | nil => rfl
  | cons j js ih =>
    rw [List.countP_cons,List.countP_cons,List.countP_cons]
    cases h : S j with
    | true => simp [disj j h]; omega
    | false => simp; omega

private theorem wt_diff (S T : Fin s → Bool) (sub : ∀ j, T j = true → S j = true) :
    wt (fun j => S j && !T j) = wt S - wt T := by
  have eq : (fun j => T j || (S j && !T j)) = S := by
    funext j
    cases h : T j <;> simp [*]
  have sum := wt_union T (fun j => S j && !T j) (fun j hj => by simp [hj])
  rw [eq] at sum
  omega

private theorem wt_other (S : Fin s → Bool) : wt (fun j => !S j) = s - wt S := by
  have full : wt (fun _ : Fin s => true) = s := by
    rw [wt,List.countP_eq_length_filter,List.filter_eq_self.mpr (fun _ _ => rfl),
      List.length_finRange]
  simpa only [Bool.true_and,full] using wt_diff (fun _ => true) S (fun _ _ => rfl)

theorem has_one (L : Spec s r) (room : L.need + L.q ≤ L.h)
    (tail : Nat) (bound : tail ≤ s-L.h) (x : L.x = L.need + (s-L.h-tail))
    (y : L.y = L.q+tail) (zero : ∀ i k, L.action (Mask.zeroAddr L.t) i k = false) :
    ∃ a b c, L.T.tensor a b c = 1 := by
  let i : Fin r := ⟨0,L.splits⟩
  let digit : Fin L.R := ⟨0,L.rows⟩
  let F := L.field i
  have width : wt F = L.h := L.uniform i
  obtain ⟨J,hJ,wJ⟩ := pick F L.q (by rw [width]; exact L.fit)
  obtain ⟨P,hP,wP⟩ := pick (fun k => F k && !bitsOf J k) L.need
    (by rw [wt_diff F _ hJ,width,wJ]; omega)
  obtain ⟨R,hR,wR⟩ := pick (fun k => !F k) tail (by rw [wt_other,width]; exact bound)
  have inP (k : Fin s) (hk : bitsOf P k = true) : F k = true ∧ bitsOf J k = false := by
    simpa only [Bool.and_eq_true,Bool.not_eq_true'] using hP k hk
  have mem : (i,J,P) ∈ L.zs := (mem_choices ..).mpr ⟨hJ,wJ,inP⟩
  have offR (k : Fin s) (hk : F k = true) : bitsOf R k = false :=
    Bool.eq_false_iff.mpr fun hr => by simpa [hk] using hR k hr
  let X := mask fun k => bitsOf P k || (!F k && !bitsOf R k)
  let Y := mask fun k => bitsOf J k || bitsOf R k
  have bx : bitsOf X = (fun k => bitsOf P k || (!F k && !bitsOf R k)) := funext (mask_bit _)
  have by' : bitsOf Y = (fun k => bitsOf J k || bitsOf R k) := funext (mask_bit _)
  have hx : X ∈ L.xs := by
    apply (mem_slice ..).mpr
    refine ⟨fun _ _ => rfl,?_⟩
    rw [bx,wt_union _ _ (fun k h => by simp [(inP k h).1]),wP,wt_diff _ _ hR,wt_other,width,wR,x]
  have hy : Y ∈ L.ys := by
    apply (mem_slice ..).mpr
    refine ⟨fun _ _ => rfl,?_⟩
    rw [by',wt_union _ _ (fun k h => offR k (hJ k h)),wJ,wR,y]
  refine ⟨pairFin (pairFin digit (address L.t (Mask.zeroAddr L.t))) (lookup L.xs L.xs_pos X),
    lookup L.ys L.ys_pos Y,L.emit digit i J P,(L.T.tensor_one _ _ _).mpr ?_⟩
  unfold LocalTensor.Fits
  rw [L.emit_eq digit i J P mem]
  simp only [T,left_eq L.R L.t L.action L.xs digit _ L.xs_pos X hx,
    right_eq L.ys L.ys_pos Y hy]
  have onX (k : Fin s) (hk : F k = true) : bitsOf X k = bitsOf P k := by simp [bx,hk]
  change _ ∧ (List.finRange s).countP (fun j => F j && bitsOf X j) = L.need ∧
    (∀ j, F j = true → bitsOf Y j = bitsOf J j) ∧
    (∀ j, F j = true → bitsOf X j =
      Mask.shiftBit (bitsOf P j) (bitsOf J j) (L.action (Mask.zeroAddr L.t) i j)) ∧
    (∀ j, F j = false → (bitsOf X j && bitsOf Y j) = false ∧ (bitsOf X j || bitsOf Y j) = true)
  refine ⟨trivial,?_,?_,?_,?_⟩
  · rw [←wP,wt]
    apply List.countP_congr
    intro j _
    rw [Bool.and_eq_true]
    exact ⟨fun h => (onX j h.1).symm.trans h.2,fun h =>
      ⟨(inP j h).1,(onX j (inP j h).1).trans h⟩⟩
  · intro j hj
    simp [by',offR j hj]
  · intro j hj
    rw [onX j hj,zero]
    cases bitsOf J j <;> rfl
  · intro j hj
    have jp : bitsOf J j = false :=
      Bool.eq_false_iff.mpr fun h => Bool.false_ne_true (hj.symm.trans (hJ j h))
    have pp : bitsOf P j = false :=
      Bool.eq_false_iff.mpr fun h => Bool.false_ne_true (hj.symm.trans (inP j h).1)
    simp [bx,by',hj,jp,pp]

end MSSC.RAM.Flow.LetterK.Spec
