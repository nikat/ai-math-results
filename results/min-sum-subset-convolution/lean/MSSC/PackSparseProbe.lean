import MSSC.PackAnswerWidth

/-! End-to-end generation, execution and readout at one tensor call.
All query and input records use the same field convention. -/
namespace MSSC.Edition2.Sparse
open RAM RAM.Flow Kron CyclicBank

variable {I : Type} {S : Scope I} {a b c K J digit : Nat}
    {Z : CyclicBank.Plan a b c K J digit} {f : I → Task a b} {H : I → Nat}

def value (Z : CyclicBank.Plan a b c K J digit) (p : Task a b) (z : Suffix.Record c p.m) :=
  Suffix.answer p.Q Z.T p.xs p.ys p.d z.1 z.2.1 z.2.2.1

def Valid (p : Task a b) (z : Suffix.Record c p.m) :=
  z.2.1 < 2^p.d ∧ ones p.d z.2.1 = p.A+p.B

def Probes (S : Scope I) (Z : CyclicBank.Plan a b c K J digit) (f : I → Task a b) :=
  ∀ {U : Type} {D : Scope U} {q : U → I}, View S D q →
    ∀ {z : ∀ i, Suffix.Record c (f (q i)).m}, Fields D (fun i => (f (q i)).m) z →
      (∀ i, Valid (f (q i)) (z i)) → Read D (fun i => value Z (f (q i)) (z i))

theorem Supply.probes (g : Supply S f) (bin : Binary Z)
    (room : ∀ i, Room Z (f i) (S.h i) (H i)) (init : ∀ i j, j < 80 → S.data i j = 0)
    {out : I → Mem} (result : ∀ i, Result Z (f i) (S.h i) (S.data i) (out i)) :
    Probes ((S.grow H).update out) Z f := by
  intro U D q ctx z fields valid
  have e := Result.extendsTo result room init
  have hdr := (g.header.extend e).extend ctx.extendsTo
  have rd := hdr.address_read Z fields
  let ptr := fun i => address Z (f (q i)) (z i).1 (z i).2.1 (z i).2.2.1
  have hi (i : U) : ptr i < D.h i := by
    rw [ctx.high]
    exact Nat.lt_trans (address_bounds (Z:=Z) ..).2 (room _).last_lt
  have ok (i : U) : D.data i (ptr i) = value Z (f (q i)) (z i) :=
    (congrFun (ctx.data i) (ptr i)).trans
      ((result (q i)).answers _ _ (valid i).1 (valid i).2 _)
  obtain ⟨B,hB,cap⟩ := g.magnitude bin
  have small : Short D.n (fun i => D.data i (ptr i)) := by
    apply short_of_power (a:=fun i => B (q i))
    · obtain ⟨d,p⟩ := hB
      exact ⟨d,fun i => by rw [ctx.size];exact p (q i)⟩
    · intro i
      rw [ok]
      exact cap _ _ _ _
  exact (rd.load hi small).congr ok

theorem Supply.execute (g : Supply S f) (bin : Binary Z)
    (room : ∀ i, Room Z (f i) (S.h i) (H i)) (init : ∀ i j, j < 80 → S.data i j = 0)
    (heap : Poly S.n (fun i => (H i).log2)) :
    ∃ out, Write (S.grow H) out (fun i => time digit J (f i)) ∧
      (∀ i j, j < S.h i ∨ last Z (f i) ≤ j → out i j = S.data i j) ∧
      Probes ((S.grow H).update out) Z f := by
  obtain ⟨out,w,p⟩ := g.run room heap
  refine ⟨out,w,?_,g.probes bin room init p⟩
  intro i j hj
  by_cases low : j < 80
  · exact ((p i).low j low).trans (init i j low).symm
  exact (p i).frame j (Nat.le_of_not_gt low) hj

end MSSC.Edition2.Sparse
