import MSSC.KronGrouped

/-!
A bounded integral coefficient table is a base-(2L+1) word with one
digit for each of the p^k input words. The enumeration is finite and
includes each such table exactly once. Empty domains and L = 0 both
give singleton lists.
-/
namespace MSSC.Kron
variable {p k L : Nat}

private def decodeMap (p k L : Nat) (i : Fin ((2*L+1)^(p^k))) : Word p k → Int :=
  let a := unindex i
  fun x => (a (index x)).val - (L : Int)

def maps (p k L : Nat) : List (Word p k → Int) :=
  (List.finRange ((2*L+1)^(p^k))).map (decodeMap p k L)

theorem maps_length (p k L : Nat) : (maps p k L).length = (2*L+1)^(p^k) := by
  rw [maps,List.length_map,List.length_finRange]

theorem mem_maps (f : Word p k → Int) (h : ∀ x, (f x).natAbs ≤ L) :
    f ∈ maps p k L := by
  let a : Word (2*L+1) (p^k) := fun i =>
    ⟨(f (unindex i) + L).toNat, by have b := h (unindex i); omega⟩
  refine List.mem_map.mpr ⟨index a,List.mem_finRange _,?_⟩
  funext x
  simp only [decodeMap,unindex_index,a]
  have b := h x
  omega

theorem maps_spec {f : Word p k → Int} :
    f ∈ maps p k L ↔ ∀ x, (f x).natAbs ≤ L := by
  refine ⟨?_,mem_maps f⟩
  intro h x
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  have b := (unindex i (index x)).isLt
  unfold decodeMap
  omega

theorem maps_nodup (p k L : Nat) : (maps p k L).Nodup := by
  rw [maps,List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply List.Pairwise.imp _ (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange _))
  intro i j ne eq
  apply ne
  have h : unindex i = unindex j := by
    funext a
    have e := congrFun eq (unindex a)
    simp only [decodeMap,index_unindex] at e
    apply Fin.ext
    omega
  exact (index_unindex i).symm.trans ((congrArg index h).trans (index_unindex j))

/-- A computed coefficient limit, including the case of no inputs. -/
def mapBound (f : Word p k → Int) : Nat :=
  (0 :: List.ofFn (fun i : Fin (p^k) => (f (unindex i)).natAbs)).max (by simp)

theorem mapBound_spec (f : Word p k → Int) (x : Word p k) :
    (f x).natAbs ≤ mapBound f := by
  apply List.le_max_of_mem
  apply List.mem_cons_of_mem
  exact List.mem_ofFn.mpr ⟨index x, by rw [unindex_index]⟩

theorem maps_bound (f : Word p k → Int) : ∃ L : Nat, ∀ x, (f x).natAbs ≤ L :=
  ⟨mapBound f, mapBound_spec f⟩

end MSSC.Kron
