import MSSC.PackClusterSample

/-! Freeing a common first input by geometric sampling. The inputs of
different copies may be permuted separately once separated. -/
namespace MSSC.Pack
variable {X Y Z A B C I : Type} {w : Nat}
  {S : X → Y → Z → Int} {T : A → B → C → Int}

def copies (w : Nat) (S : X → Y → Z → Int)
    (x : Fin w × X) (y : Fin w × Y) (z : Fin w × Z) :=
  if x.1 = y.1 ∧ y.1 = z.1 then S x.2 y.2 z.2 else 0

def batch (w : Nat) (S : X → Y → Z → Int)
    (x : X) (y : Fin w × Y) (z : Fin w × Z) :=
  if y.1 = z.1 then S x y.2 z.2 else 0

/-- An indexed collection with the same first leg. Only the variables
on the other two legs must have no cross terms. -/
structure Family (w : Nat) (S : X → Y → Z → Int) (T : A → B → C → Int) where
  a : Fin w → A → X
  b : Fin w → B → Y
  c : Fin w → C → Z
  diagonal : ∀ i x y z, S (a i x) (b i y) (c i z) = T x y z
  off : ∀ i j, i ≠ j → ∀ x y z, S x (b i y) (c j z) = 0

def spread (w : Nat) (x : X) (f : Nat → Int → Int) : Row (Fin w × X) :=
  fun q g => accum (List.finRange w) (fun i => f i.val q * g (i,x))

theorem spread_linear (x : X) (f : Nat → Int → Int) {d : Nat}
    (h : ∀ i, i < w → Degree d (f i)) : Linear d (spread w x f) :=
  Linear.sum (List.finRange w) (fun i q g => f i.val q * g (i,x))
    (fun i _ => Linear.scale (h i.val i.isLt) (Linear.probe (i,x)))

theorem spread_copies (q : Int) (x : X) (y : Y) (z : Z)
    (a b c : Nat → Int → Int) :
    spread w x a q (fun i => spread w y b q (fun j => spread w z c q (copies w S i j))) =
      accum (List.range w) (fun r => a r q * b r q * c r q) * S x y z := by
  unfold spread
  rw [← map_finRange,accum_map,← accum_mul]
  apply accum_congr
  intro i _
  have inner : ∀ j : Fin w, accum (List.finRange w)
      (fun k => c k.val q * copies w S (i,x) (j,y) (k,z)) =
      if j = i then c j.val q * S x y z else 0 := by
    intro j
    by_cases e : j = i
    · subst j
      rw [ite_eq_left rfl]
      refine Eq.trans (accum_congr ?_) (sum_one _ _ (List.mem_finRange i) (List.nodup_finRange _)
        (fun k => c k.val q * S x y z))
      intro k _
      by_cases p : k=i
      · simp [copies,p]
      · simp [copies,p,Ne.symm p]
    · simp [copies,Ne.symm e,e]
  simp only [inner]
  have h : accum (List.finRange w) (fun j =>
      b j.val q * (if j = i then c j.val q * S x y z else 0)) = b i.val q * (c i.val q * S x y z) := by
    refine Eq.trans (accum_congr ?_) (sum_one _ _ (List.mem_finRange i) (List.nodup_finRange _)
      (fun j => b j.val q * (c j.val q * S x y z)))
    intro j _
    split <;> simp
  rw [h]
  ac_rfl

def Family.independent (P : Family w S T) : Step (copies (2*w) S) (copies w (batch w T)) where
  deg := Cluster.deg w
  level := Cluster.height w
  a := fun i => spread (2*w) (P.a i.1 i.2) (Cluster.left w i.1.val)
  b := fun i => spread (2*w) (P.b i.1 i.2.2) (Cluster.right w i.1.val i.2.1.val)
  c := fun i => spread (2*w) (P.c i.1 i.2.2) (Cluster.out w i.1.val i.2.1.val)
  ha := fun i => spread_linear _ _ (fun _ h => Cluster.left_deg _ h)
  hb := fun i => spread_linear _ _ (fun _ h => Cluster.right_deg i.1.isLt _ h)
  hc := fun i => spread_linear _ _ (fun r _ => Cluster.out_deg i.1.isLt i.2.1.isLt r)
  matchT := by
    rintro ⟨i,x⟩ ⟨l,j,y⟩ ⟨k,m,z⟩
    simp only [spread_copies]
    by_cases e : l=k
    · subst k
      have h := (Cluster.sample_lead i.isLt l.isLt j.isLt m.isLt).mul
        (Leading.const (S (P.a i x) (P.b l y) (P.c l z)))
      rw [Nat.add_zero] at h
      by_cases p : i = l
      · subst i
        by_cases u : j=m
        · simpa only [copies,batch,P.diagonal,u,ite_true,Int.one_mul,and_self] using h
        · simpa [copies,batch,Fin.val_inj,u] using h
      · simpa [copies,Fin.val_inj,p] using h
    · intro q _
      exact ⟨0,by simp [copies,e,P.off l k e]⟩

end MSSC.Pack
