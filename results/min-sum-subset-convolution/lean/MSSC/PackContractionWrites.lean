import MSSC.PackContractionRead

/-! Turn the probes into an indexed list of signed contributions.
Each output weight is applied once, even on the free leg. -/
namespace MSSC.Edition2.Dense.Contraction
open CyclicBank Sparse

variable {a b c K J digit : Nat} {I : Type} {S : Scope I}
    {t : I → Contraction a b c} {base : I → Nat}
    {Z : CyclicBank.Plan a b c K J digit}

theorem query (t : Contraction a b c) (base : Nat) (j : Fin t.z.n) :
    Sparse.Valid (t.call base) (t.z.item j) :=
  t.back _ (List.mem_ofFn.mpr ⟨j,rfl⟩)

theorem contributions (z : Bundle.Access S (fun i => (t i).m) (fun i => (t i).z))
    (get : Probes S Z (fun i => (t i).call (base i))) :
    Scatter.Contributions S (fun i => (t i).writes Z) := by
  refine ⟨z.count.congr (fun _ => (Bundle.length ..).symm),?_⟩
  intro U D q ctx j idx cap
  let u : ∀ i, Fin (t (q i)).z.n :=
    fun i => ⟨j i,by simpa only [writes,Bundle.length] using cap i⟩
  obtain ⟨f,r⟩ := z.get ctx.extendsTo (j:=u) idx
  have v := get ctx (z:=fun i => (t (q i)).z.item (u i)) f (fun i => query ..)
  have eq (i : U) :
      ((t (q i)).writes Z)[j i]?.getD (0,0) =
      Bundle.emit (t (q i)).x (t (q i)).y (t (q i)).z (2^(t (q i)).e) Z.T
        (t (q i)).d (u i) := by
    rw [List.getElem?_eq_getElem (cap i)]
    simp only [writes,Bundle.writes,List.getElem_ofFn]
    rfl
  simp only [eq]
  exact ⟨r,f.value.mul v⟩

def Inside (t : Contraction a b c) (L : Nat) := ∀ i, t.z.dest i < L

theorem valid {u : Contraction a b c} {L : Nat} (h : u.Inside L)
    (e : Nat × Int) (he : e ∈ u.writes Z) : e.1 < L := by
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp he
  exact h j

end MSSC.Edition2.Dense.Contraction
