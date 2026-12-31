import MSSC.SplitCover

/-!
First order the union of mixed positions into blocks of prescribed type.
Then choose one local split per block independently. Both families are
computed by the same integer selector, with different input histograms.
-/
namespace MSSC.Covering

theorem Arranged.append {B C : Shape} {u v : List Tint} (h : Arranged B u)
    (k : Arranged C v) : Arranged (B++C) (u++v) := by
  induction B generalizing u with
  | nil =>
    change u = [] at h
    subst u
    exact k
  | cons q rest ih =>
    obtain ⟨x,y,rfl,hx,hy⟩ := h
    exact ⟨x,y++v,List.append_assoc ..,hx,ih hy⟩

def tuples {α : Type} (ds : List α) : Nat → List (List α)
  | 0 => [[]]
  | b+1 => ds.flatMap (fun d => (tuples ds b).map (List.cons d))

theorem mem_tuples {α : Type} {ds us : List α} {b : Nat} :
    us ∈ tuples ds b ↔ us.length = b ∧ ∀ d ∈ us, d ∈ ds := by
  induction b generalizing us with
  | zero => cases us <;> simp [tuples]
  | succ b ih =>
    cases us with
    | nil => simp [tuples]
    | cons d us =>
      simp only [tuples,List.mem_flatMap,List.mem_map]
      constructor
      · rintro ⟨x,hx,vs,hv,eq⟩
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        obtain ⟨len,good⟩ := ih.mp hv
        exact ⟨by simp [len], by simpa [hx] using good⟩
      · rintro ⟨len,good⟩
        exact ⟨d,good _ List.mem_cons_self,us,
          ih.mpr ⟨Nat.succ.inj len,fun x hx => good x (List.mem_cons_of_mem _ hx)⟩,rfl⟩

theorem map_product_length {α δ : Type} (xs : List α) (ys : List δ) {γ : Type}
    (F : α → δ → γ) :
    (xs.flatMap (fun x => ys.map (F x))).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, ih,
      List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem tuples_length {α : Type} (ds : List α) (b : Nat) :
    (tuples ds b).length = ds.length ^ b := by
  induction b with
  | zero => simp [tuples]
  | succ b ih =>
    rw [tuples, map_product_length, ih, Nat.pow_succ, Nat.mul_comm]

def coarse (B : Shape) (b : Nat) : Shape := List.replicate b B.flatten
def fine (B : Shape) (b : Nat) : Shape := (List.replicate b B).flatten

theorem fine_flat (B : Shape) (b : Nat) : (fine B b).flatten = (coarse B b).flatten := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [fine,coarse,List.replicate_succ,List.flatten_cons,List.flatten_append] at *
    rw [ih]

theorem coarse_length (B : Shape) (b : Nat) :
    (coarse B b).flatten.length = b * B.flatten.length := by
  rw [coarse,List.length_flatten,List.map_replicate,List.sum_replicate_nat]

theorem coarse_count (B : Shape) (b : Nat) :
    partCount (coarse B b) = (classCount B.flatten)^b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [coarse,List.replicate_succ,partCount,←coarse,ih,Nat.pow_succ,Nat.mul_comm]

def mixedOrders (B : Shape) (b : Nat) : List (List Nat) :=
  (splitCover (coarse B b)).flatMap fun p =>
    (tuples (splitCover B) b).map fun ds => stitch B.flatten.length ds p

theorem mixedOrders_length (B : Shape) (b : Nat) :
    (mixedOrders B b).length =
      (splitCover (coarse B b)).length * (splitCover B).length ^ b := by
  rw [mixedOrders, map_product_length, tuples_length]

theorem mixedOrders_bound (B : Shape) (b : Nat) :
    (mixedOrders B b).length ≤ orderCap (coarse B b) * (orderCap B)^b := by
  rw [mixedOrders_length]
  exact Nat.mul_le_mul (splitCover_spec _).2.2 (Nat.pow_le_pow_left (splitCover_spec _).2.2 b)

private theorem refine_one (B : Shape) {b : Nat} {w : List Tint}
    (h : Arranged (coarse B b) w) :
    ∃ ds ∈ tuples (splitCover B) b,
      Arranged (fine B b) (localRead B.flatten.length ds w) := by
  induction b generalizing w with
  | zero => exact ⟨[], List.mem_singleton_self _, rfl⟩
  | succ b ih =>
    rw [coarse,List.replicate_succ] at h
    obtain ⟨u,v,rfl,perm,tail⟩ := h
    obtain ⟨d,hd,done⟩ := (splitCover_spec B).1 u perm
    obtain ⟨ds,hds,more⟩ := ih tail
    refine ⟨d::ds, List.mem_flatMap.mpr ⟨d,hd,List.mem_map.mpr ⟨ds,hds,rfl⟩⟩,?_⟩
    rw [fine,List.replicate_succ,List.flatten_cons,localRead,←perm.length_eq,
      List.take_left,List.drop_left,perm.length_eq]
    exact done.append more

private theorem inner_orders (B : Shape) {b : Nat} {ds : List (List Nat)} {p : List Nat}
    (hp : p ∈ splitCover (coarse B b)) (hd : ds ∈ tuples (splitCover B) b) :
    (∀ d ∈ ds, (List.range B.flatten.length).Perm d) ∧
    p.length = ds.length * B.flatten.length := by
  obtain ⟨len,good⟩ := mem_tuples.mp hd
  have psize := ((splitCover_spec (coarse B b)).2.1 p hp).length_eq.symm
  exact ⟨fun d h => (splitCover_spec B).2.1 d (good d h),
    by simpa only [slots, List.length_range, coarse_length, len] using psize⟩

theorem mixedOrders_spec (B : Shape) (b : Nat) :
    (∀ w : List Tint, w.Perm (fine B b).flatten →
      ∃ p ∈ mixedOrders B b, Arranged (fine B b) (readOrder p w)) ∧
    (∀ p ∈ mixedOrders B b, (slots (fine B b)).Perm p) := by
  constructor
  · intro w hw
    rw [fine_flat] at hw
    obtain ⟨p,hp,coarseOK⟩ := (splitCover_spec (coarse B b)).1 w hw
    obtain ⟨ds,hd,good⟩ := refine_one B coarseOK
    obtain ⟨localOK,len⟩ := inner_orders B hp hd
    refine ⟨_,List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨ds,hd,rfl⟩⟩,?_⟩
    rw [stitch_read localOK len]
    exact good
  · intro q hq
    obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp hq
    obtain ⟨ds,hd,rfl⟩ := List.mem_map.mp h
    obtain ⟨localOK,len⟩ := inner_orders B hp hd
    rw [slots,fine_flat]
    exact ((splitCover_spec _).2.1 p hp).trans (stitch_perm localOK len)

end MSSC.Covering
