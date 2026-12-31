import MSSC.PackContractionWrites

/-! A compiled contraction updates the caller's array in place.
The bank and both streams occupy only the interval between the
read-only source and that array. -/
namespace MSSC.Edition2.Dense.Contraction
open RAM RAM.Flow CyclicBank Sparse

variable {a b c K J digit : Nat} {I : Type} {S : Scope I}
    {t : I → Contraction a b c} {dest L H w : I → Nat}
    {Z : CyclicBank.Plan a b c K J digit}

def Effect (S : Scope I) (dest L : I → Nat)
    (f : I → Nat → Int) (out : I → Mem) :=
  (∀ i j, j < L i → out i (dest i+j) = S.data i (dest i+j)+f i j) ∧
  (∀ i j, j < S.h i ∨ dest i+L i ≤ j → out i j = S.data i j)

structure Array (S : Scope I) (dest L H : I → Nat) : Prop where
  start : Reads S S.h
  output : Reads S dest
  len : Reads S L
  room : ∀ i, dest i + L i ≤ H i
  reg : ∀ i, 80 ≤ S.h i
  init : ∀ i j, j < 80 → S.data i j = 0
  bound : ∃ w, Poly S.n w ∧ ∀ i j, j < L i → (S.data i (dest i+j)).natAbs ≤ 2^w i

theorem Input.run (h : Input S t) (bin : Sparse.Binary Z)
    (area : Array S dest L H) (enough : ∀ i, (t i).peak digit J K (S.h i) ≤ dest i)
    (ok : ∀ i, (t i).Inside (L i)) :
    ∃ out, Write (S.grow H) out (fun i => (t i).price digit J) ∧
      Effect S dest L (fun i => Scatter.sum ((t i).writes Z)) out := by
  let f := fun i => (t i).call (S.h i)
  have cap (i : I) : Room Z (f i) (S.h i) (dest i) :=
    (t i).room Z (area.reg i) (enough i)
  obtain ⟨mid,bank,fr,probes⟩ :=
    (h.supply area.start).execute bin cap area.init area.output.log_poly
  let D := (S.grow dest).update mid
  let ex : Extends S D id :=
    ⟨id,fun _ _ => rfl,fun _ => rfl,fun i => (cap i).top.2.2.2.2.2.2.1,
      fun i j hj => fr i j (.inl hj)⟩
  have high (i : I) (j : Nat) (hl : dest i ≤ j) : mid i j = S.data i j :=
    fr i j (.inr (Nat.le_trans (Nat.le_of_lt (cap i).last_lt) hl))
  obtain ⟨w,width,bound⟩ := area.bound
  have old (i : I) (j : Nat) (hj : j < L i) : (D.data i (D.h i+j)).natAbs ≤ 2^w i := by
    change (mid i (dest i+j)).natAbs ≤ _
    rw [high i _ (Nat.le_add_right ..)]
    exact bound i j hj
  have gen := contributions (t:=t) (h.z.extend ex) probes
  obtain ⟨out,add,correct,away⟩ := Scatter.scatterAdd gen (area.output.grow ex)
    (area.len.grow ex) width area.room old (fun i => valid (ok i))
  have start := bank.grow (H:=H) fun i => Nat.le_trans (Nat.le_add_right ..) (area.room i)
  refine ⟨out,(start.seq add).mono (fun i => Nat.le_of_eq ((t i).cost Z _)),?_,?_⟩
  · intro i j hj
    exact (correct i j hj).trans (congrArg (fun x => x+_) (high i _ (Nat.le_add_right ..)))
  · intro i j hj
    rcases hj with lo|hi
    · exact (away i j (.inl (Nat.lt_of_lt_of_le lo (ex.high i)))).trans (fr i j (.inl lo))
    · exact (away i j (.inr hi)).trans (high i j (Nat.le_trans (Nat.le_add_right ..) hi))

end MSSC.Edition2.Dense.Contraction
