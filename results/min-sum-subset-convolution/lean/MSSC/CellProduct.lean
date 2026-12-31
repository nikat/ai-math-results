import MSSC.CutCover

/-! Cartesian products of word cells. These preserve both the number of
cuts per cell and any common letterwise projection on each factor. -/
namespace MSSC.Covering

def combineCuts (X Y : Shape) : Shape :=
  X.flatMap fun x => Y.map (x ++ ·)

def combineCells (X Y : List Shape) : List Shape :=
  X.flatMap fun x => Y.map (combineCuts x)

theorem mem_combineCuts {w : List Tint} {X Y : Shape} :
    w ∈ combineCuts X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, w = x ++ y := by
  simp only [combineCuts,List.mem_flatMap,List.mem_map,eq_comm]

theorem mem_combineCells {w : List Tint} {X Y : List Shape} :
    w ∈ (combineCells X Y).flatten ↔
      ∃ x ∈ X.flatten, ∃ y ∈ Y.flatten, w = x ++ y := by
  constructor
  · intro h
    obtain ⟨c,hc,hw⟩ := List.mem_flatten.mp h
    obtain ⟨a,ha,k⟩ := List.mem_flatMap.mp hc
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp k
    obtain ⟨x,hx,y,hy,eq⟩ := mem_combineCuts.mp hw
    exact ⟨x,List.mem_flatten.mpr ⟨a,ha,hx⟩,y,List.mem_flatten.mpr ⟨b,hb,hy⟩,eq⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    obtain ⟨a,ha,hx⟩ := List.mem_flatten.mp hx
    obtain ⟨b,hb,hy⟩ := List.mem_flatten.mp hy
    exact List.mem_flatten.mpr ⟨_,List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩,
      mem_combineCuts.mpr ⟨x,hx,y,hy,rfl⟩⟩

theorem combineCells_length (X Y : List Shape) :
    (combineCells X Y).length = X.length * Y.length :=
  map_product_length X Y combineCuts

def Width (X : List Shape) (n : Nat) : Prop := ∀ c ∈ X, c.length = n

theorem Width.combine {X Y : List Shape} {m n : Nat} (x : Width X m) (y : Width Y n) :
    Width (combineCells X Y) (m*n) := by
  intro c hc
  obtain ⟨a,ha,k⟩ := List.mem_flatMap.mp hc
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp k
  rw [combineCuts,map_product_length,x a ha,y b hb]

def Common (f : Tint → Tint) (X : List Shape) : Prop :=
  ∀ c ∈ X, ∀ x ∈ c, ∀ y ∈ c, x.map f = y.map f

theorem Common.combine {f : Tint → Tint} {X Y : List Shape} (x : Common f X) (y : Common f Y) :
    Common f (combineCells X Y) := by
  intro c hc u hu v hv
  obtain ⟨a,ha,k⟩ := List.mem_flatMap.mp hc
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp k
  obtain ⟨r,hr,s,hs,rfl⟩ := mem_combineCuts.mp hu
  obtain ⟨t,ht,w,hw,rfl⟩ := mem_combineCuts.mp hv
  rw [List.map_append,List.map_append,x a ha r hr t ht,y b hb s hs w hw]

def prefixCells (q : List Tint) : List Shape := (typeWords q).map (fun x => [x])

theorem mem_prefixCells {w q : List Tint} : w ∈ (prefixCells q).flatten ↔ w.Perm q := by
  constructor
  · intro h
    obtain ⟨c,hc,k⟩ := List.mem_flatten.mp h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc
    rw [List.mem_singleton.mp k]
    exact mem_typeWords.mp hx
  · intro h
    exact List.mem_flatten.mpr ⟨[w], List.mem_map.mpr ⟨_,mem_typeWords.mpr h,rfl⟩, List.mem_cons_self⟩

theorem prefixCells_width (q : List Tint) : Width (prefixCells q) 1 := by
  intro c hc
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hc
  rfl

theorem prefixCells_common (q : List Tint) (f : Tint → Tint) : Common f (prefixCells q) := by
  intro c hc x hx y hy
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hc
  rw [List.mem_singleton.mp hx,List.mem_singleton.mp hy]

end MSSC.Covering
