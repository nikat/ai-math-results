import ClockSpectra.Third

/-! A common section law. We use r for the coefficient of the older
    bit and s for the coefficient of the more recent bit. No boundedness
    or rank hypothesis enters the consequences in this file. -/
namespace ClockSpectra

structure SectionLaw {α : Type} (P : Table α) (r s t : Bool) : Prop where
  flat : ∀ i x, shear P (sweep P x (P i)) = false
  next : ∀ i x, second P (sweep P x (P i)) =
    ((s && parity (sweep P x (P i))) ^^ (r && parity (P i)) ^^ (t && shear P (P i)))

namespace SectionLaw
variable {α : Type} {P : Table α} {r s t : Bool}

/-- Being unmarked after the first step makes the local law multiplicative. -/
theorem product (g : SectionLaw P r s t) (u : List α) (x : Bool) :
    shear P (sweep P x (u.flatMap P)) = false ∧
    second P (sweep P x (u.flatMap P)) = ((s && parity (sweep P x (u.flatMap P))) ^^
      (r && parity (u.flatMap P)) ^^ (t && shear P (u.flatMap P))) := by
  induction u generalizing x with
  | nil => simp [shear,second,sweep]
  | cons i u ih =>
    specialize ih (x ^^ parity (P i))
    rw [List.flatMap_cons,sweep_append,shear_append,g.flat,ih.1,Primitive.second_mul,g.next,
      ih.1,ih.2,parity_append,parity_append,shear_append]
    refine ⟨rfl,?_⟩
    simp only [Bool.and_xor_distrib_left,Bool.and_false,Bool.xor_false]
    simp only [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

theorem recurs (g : SectionLaw P r s t) : Recurs P r s := by
  intro m h n
  obtain ⟨v,hv⟩ := spectrum_drop h n
  have eq := (g.product (stripe false v) false).2
  rw [← sweep_stripe,shear_translates (realizes_step hv false).2] at eq
  have a : parity (sweep P false v) = m (n+1) := hv.2 [false]
  have b : parity (sweep P false (sweep P false v)) = m (n+2) := hv.2 [false,false]
  have c : second P (sweep P false (sweep P false v)) = m (n+3) := hv.2 [false,false,false]
  simpa [a,b,c,Bool.xor_comm] using eq

def Follows (r s : Bool) (u : Mask) := ∀ n, u (n+2) = ((r && u n) ^^ (s && u (n+1)))

/-- Every unmarked product gives the unique solution with its two initial bits. -/
theorem translation (g : SectionLaw P r s t) {u : Mask} (h : Follows r s u) {w : List α}
    (hs : shear P (w.flatMap P) = false) (ha : parity (w.flatMap P) = u 0)
    (hc : second P (w.flatMap P) = u 1) : Translates P (w.flatMap P) u := by
  intro xs
  induction xs generalizing w u with
  | nil => exact ha
  | cons x xs ih =>
    have a : parity (sweep P x (w.flatMap P)) = u 1 := by
      rw [← hc]
      cases x
      · rfl
      · exact (by decide : ∀ a b : Bool, (a ^^ b) = false → b = a) _ _ hs
    obtain ⟨hs',hc'⟩ := g.product w x
    rw [a,ha,hs,Bool.and_false,Bool.xor_false,Bool.xor_comm,← h 0] at hc'
    rw [sweep_stripe] at hs' a hc'
    rw [run,sweep_stripe]
    exact ih (u := shift u) (fun n => h (n+1)) hs' a hc'

theorem of_flat {r s : Bool} (hb : ∀ x w, shear P (sweep P x w) = false)
    (he : Flat.Evolves P r s) : SectionLaw P r s false := by
  refine ⟨fun i x => hb x (P i),?_⟩
  intro i x
  have eq := he [i] x
  have a := congrArg Prod.fst eq
  have c := congrArg Prod.snd eq
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,Flat.sig,Flat.update] at a c
  simp [a,c,Bool.xor_comm]

end SectionLaw
end ClockSpectra
