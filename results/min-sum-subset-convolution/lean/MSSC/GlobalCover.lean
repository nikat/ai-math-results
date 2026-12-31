import MSSC.Families
import MSSC.SqrtChunks
import MSSC.ChunkShapes
import MSSC.ChunkOrders

/-! Global orders from rounded margins and local order families. -/
namespace MSSC.Covering

def arrays : List Nat → List Shape
  | [] => [[]]
  | l::ls => (histograms l).flatMap fun q => (arrays ls).map (List.cons q)

theorem arrays_length (ls : List Nat) :
    (arrays ls).length = (ls.map (fun l => (histograms l).length)).prod := by
  induction ls with
  | nil => rfl
  | cons l ls ih => rw [arrays,map_product_length,ih,List.map_cons,List.prod_cons]

theorem arrays_sizes {ls : List Nat} {qs : Shape} (h : qs ∈ arrays ls) :
    qs.map List.length = ls := by
  induction ls generalizing qs with
  | nil => simp [arrays] at h; subst qs; rfl
  | cons l ls ih =>
    obtain ⟨q,hq,k⟩ := List.mem_flatMap.mp h
    obtain ⟨rest,hr,rfl⟩ := List.mem_map.mp k
    rw [List.map_cons,histogram_size hq,ih hr]

theorem arrays_complete (ls : List Nat) (w : List Tint) (h : ls.sum = w.length) :
    ∃ qs ∈ arrays ls, Arranged qs w := by
  induction ls generalizing w with
  | nil =>
    refine ⟨[],List.mem_cons_self,?_⟩
    exact List.eq_nil_of_length_eq_zero h.symm
  | cons l ls ih =>
    rw [List.sum_cons] at h
    have len : (w.take l).length = l := by rw [List.length_take,Nat.min_eq_left (by omega)]
    have hu := canonical_mem (w.take l)
    rw [len] at hu
    obtain ⟨qs,hqs,k⟩ := ih (w.drop l) (by rw [List.length_drop]; omega)
    exact ⟨_,List.mem_flatMap.mpr ⟨_,hu,List.mem_map.mpr ⟨qs,hqs,rfl⟩⟩,
      w.take l,w.drop l,(List.take_append_drop ..).symm,canonical_perm _,k⟩

theorem FitsChunks.perm {ts : List Triple} {qs : Shape} (h : FitsChunks ts qs) :
    (ts.map (fun t => (tripleShape t).flatten)).flatten.Perm qs.flatten := by
  induction ts generalizing qs with
  | nil => cases qs with
    | nil => exact .refl _
    | cons => contradiction
  | cons t ts ih =>
    cases qs with
    | nil => contradiction
    | cons q qs =>
      rw [FitsChunks] at h
      exact h.1.append (ih h.2)

theorem FitsChunks.arranged {ts : List Triple} {qs : Shape} {w : List Tint}
    (h : FitsChunks ts qs) (k : Arranged qs w) :
    Arranged (ts.map (fun t => (tripleShape t).flatten)) w := by
  induction ts generalizing qs w with
  | nil => cases qs with
    | nil => exact k
    | cons => contradiction
  | cons t ts ih =>
    cases qs with
    | nil => contradiction
    | cons q qs =>
      rw [FitsChunks] at h
      obtain ⟨u,v,rfl,hu,hv⟩ := k
      exact ⟨u,v,rfl,hu.trans h.1.symm,ih h.2 hv⟩

def candidates (t : Triple) (ls : List Nat) : List Shape :=
  (arrays ls).filter fun qs => decide (canonical qs.flatten = canonical (tripleShape t).flatten)

theorem mem_candidates {t : Triple} {ls : List Nat} {qs : Shape} :
    qs ∈ candidates t ls ↔ qs ∈ arrays ls ∧ qs.flatten.Perm (tripleShape t).flatten := by
  simp only [candidates,List.mem_filter,decide_eq_true_eq,canonical_eq_iff]

theorem candidates_bound (t : Triple) (n : Nat) :
    (candidates t (sqrtChunks n)).length ≤ 2^(chunkLoss n) := by
  apply Nat.le_trans (List.length_filter_le _ _)
  rw [arrays_length]
  exact sqrtChunks_product n

def globalOrders (t : Triple) (ls : List Nat) : List (List Nat) :=
  (candidates t ls).flatMap fun qs => chunkOrders (allocate t qs)

def globalFamily (t : Triple) (ls : List Nat) (hlen : ls.sum = (tripleShape t).flatten.length) :
    Family (tripleShape t) where
  orders := globalOrders t ls
  valid := by
    intro p hp
    obtain ⟨qs,hqs,hp⟩ := List.mem_flatMap.mp hp
    have prof := (mem_candidates.mp hqs).2
    have fit := (allocate_spec t qs prof).2.1
    have ok := chunkOrders_perm _ p hp
    rw [(fit.perm.trans prof).length_eq] at ok
    exact ok
  covers := by
    intro w hw
    obtain ⟨qs,hqs,k⟩ := arrays_complete ls w (hlen.trans hw.length_eq.symm)
    have prof := k.flatten_perm.symm.trans hw
    obtain ⟨_,fit,ha,hb,hc⟩ := allocate_spec t qs prof
    obtain ⟨p,hp,u,us,hu,au,v,vs,hv,av,z,zs,hz,az,e⟩ :=
      chunkOrders_cover _ w (fit.arranged k)
    exact ⟨p,List.mem_flatMap.mpr ⟨qs,mem_candidates.mpr ⟨hqs,prof⟩,hp⟩,
      u,us,hu,au.trans ha,v,vs,hv,av.trans hb,z,zs,hz,az.trans hc,e⟩

theorem globalOrders_length (t : Triple) (ls : List Nat) :
    (globalOrders t ls).length =
      ((candidates t ls).map fun qs =>
        ((allocate t qs).map fun s => (splitCover (tripleShape s)).length).prod).sum := by
  simp only [globalOrders,List.length_flatMap,chunkOrders_length]

def regions (U V : List Tint) (B : Shape) (b : Nat) : Triple :=
  (U,V,(fine B b).flatten)

theorem regions_eq (U V : List Tint) (B : Shape) (b : Nat) :
    (tripleShape (regions U V B b)).flatten = (U::V::fine B b).flatten := by
  simp only [regions,tripleShape,List.flatten_cons,List.flatten_nil,List.append_nil]

def taskFamily (U V : List Tint) (B : Shape) (b : Nat) (ls : List Nat)
    (h : ls.sum = (U::V::fine B b).flatten.length) : Family (U::V::fine B b) :=
  Family.refineLast (U:=U) (V:=V)
    (globalFamily (regions U V B b) ls (by rw [regions_eq]; exact h)) (mixedFamily B b)

theorem taskFamily_length (U V : List Tint) (B : Shape) (b : Nat) (ls : List Nat)
    (h : ls.sum = (U::V::fine B b).flatten.length) :
    (taskFamily U V B b ls h).orders.length =
      (globalOrders (regions U V B b) ls).length *
      ((splitCover (coarse B b)).length * (splitCover B).length ^ b) := by
  unfold taskFamily
  exact (Family.refineLast_length (U:=U) (V:=V) (globalFamily (regions U V B b) ls
    (by rw [regions_eq]; exact h)) (mixedFamily B b)).trans
      (congrArg (fun k => (globalOrders (regions U V B b) ls).length * k) (mixedOrders_length B b))

end MSSC.Covering
