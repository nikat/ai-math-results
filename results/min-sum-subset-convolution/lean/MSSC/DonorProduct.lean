import MSSC.BundlePart

/-! Reindex pairs of full donor labels by their occurrence records. -/
namespace MSSC.RAM.Flow.DonorK
open Covering

theorem addresses_nodup (d : Nat) : (addresses d).Nodup := by
  induction d with
  | zero => simp [addresses]
  | succ d ih =>
    rw [addresses,List.nodup_append]
    refine ⟨ih.map _ (fun _ _ ne eq => ne (Mask.Addr.cons.inj eq).2),
      ih.map _ (fun _ _ ne eq => ne (Mask.Addr.cons.inj eq).2),?_⟩
    intro x hx y hy eq
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    simp at eq

variable {α β γ : Type} {xs : List α} {ys : List β} {cs : List γ}
  {valid : α × β → Bool} {toPair : γ → α × β}

theorem product_nodup (hx : xs.Nodup) (hy : ys.Nodup) :
    (xs.flatMap fun x => ys.map (Prod.mk x)).Nodup := by
  have all : ys.filter (fun _ => true) = ys := List.filter_eq_self.mpr fun _ _ => rfl
  simpa only [Join.pairs,all] using Join.pairs_nodup (pass:=fun _ _ => true) hx hy

theorem product_perm (hx : xs.Nodup) (hy : ys.Nodup) (hc : cs.Nodup)
    (inj : ∀ c ∈ cs, ∀ d ∈ cs, toPair c = toPair d → c = d)
    (image : ∀ x y, x ∈ xs ∧ y ∈ ys ∧ valid (x,y) = true ↔ ∃ c ∈ cs, toPair c = (x,y)) :
    ((xs.flatMap fun x => ys.map (Prod.mk x)).filter valid).Perm (cs.map toPair) := by
  apply Join.perm_of_nodup (List.filter_sublist.nodup (product_nodup hx hy))
  · rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply hc.imp_of_mem
    exact fun {c d} h k ne eq => ne (inj c h d k eq)
  · rintro ⟨x,y⟩
    simpa [and_assoc] using image x y

end MSSC.RAM.Flow.DonorK
