import MSSC.BundleCore

/-! Encode open labels and the eight words immediately before a report
tape. The dense sum is stored at offset seven from the report base. -/
namespace MSSC.RAM.Flow.StageK
open Covering

variable {n H W q a M u L w r G F C B endAt : Nat} {m : Mem} {ls : List (Join.Label n)}

def labels (ls : List (Join.Label n)) : List Nat :=
  ls.flatMap fun l => [l.1.val,l.2.val]

theorem labels_length (ls : List (Join.Label n)) :
    (labels ls).length = 2*ls.length := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [List.length_cons,Nat.mul_succ,labels,List.flatMap_cons,List.length_append]
    change 2+(labels ls).length = _
    rw [ih,Nat.add_comm]

theorem labels_fit (bits : 2*n+2 ≤ W) :
    ∀ z ∈ labels ls, Data W (z : Int) := by
  intro z hz
  obtain ⟨l,_,mem⟩ := List.mem_flatMap.mp hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact ShiftK.fit (by omega) (Nat.le_of_lt l.1.isLt)
  · exact ShiftK.fit (by omega) (Nat.le_of_lt l.2.isLt)

theorem labels_pairs (input : QuotaK.Tape m r (labels ls)) :
    OrderK.PairsTape m r (CellSumK.labelPairs ls) := by
  induction ls generalizing r with
  | nil => trivial
  | cons l ls ih =>
    rw [labels,List.flatMap_cons,List.cons_append,List.cons_append,List.nil_append] at input
    exact ⟨input.1,input.2.1,ih input.2.2⟩

def header (a M u L w r G F : Nat) : List Nat := [F,G,r,w,L,u,M,a]

@[simp] theorem header_length (a M u L w r G F : Nat) :
    (header a M u L w r G F).length = 8 := rfl

theorem header_tape (lo : 8 ≤ q) (input : QuotaK.Tape m (q-8) (header a M u L w r G F)) :
    PayK.Header m q a M u L w r G F := by
  obtain ⟨field,dense,ptr,digits,size,base,len,start,_⟩ := input
  have atIndex {i k v : Nat} (read : m i = v) (eq : k = i) : m k = v := eq.symm ▸ read
  exact ⟨atIndex start (by omega),atIndex len (by omega),atIndex base (by omega),
    atIndex size (by omega),atIndex digits (by omega),atIndex ptr (by omega),
    atIndex dense (by omega),field⟩

theorem header_fit (ha : a ≤ q) (hM : M ≤ q) (hu : u ≤ q) (hL : L ≤ q) (hr : r ≤ q)
    (last : Addr H W q) (dg : Data W (G : Int)) (dw : Data W (w : Int))
    (df : Data W (F : Int)) :
    ∀ z ∈ header a M u L w r G F, Data W (z : Int) := by
  intro z hz
  simp only [header,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact df
  · exact dg
  · exact (last.down hr).data
  · exact dw
  · exact (last.down hL).data
  · exact (last.down hu).data
  · exact (last.down hM).data
  · exact (last.down ha).data

open PayK in
theorem header_layout_fit {t : Nat} (field : Fin n → Bool)
    (layout : PayK.ReservedLayout H W n a M L C B endAt)
    (bits : 2*n+t+2 ≤ W) (dg : Data W (G : Int)) :
    ∀ z ∈ StageK.header a M (payWeights a M L) L (2*n+t)
      (payLabels n a M L) G (mask field).val, Data W (z : Int) := by
  have pow := Nat.two_pow_pos n
  have sep := layout.sep
  have past := layout.past
  have next := layout.next
  have last := layout.last.down (j:=reservedTags n a M L B) (by omega)
  apply StageK.header_fit (by omega) (by omega) (by omega) (by omega) (by omega) last dg
  · exact ShiftK.fit bits (Nat.le_of_lt Nat.lt_two_pow_self)
  · exact ShiftK.fit (by omega) (Nat.le_of_lt (mask field).isLt)

theorem layout_fit (s : Tier.Plan n) (field : Fin n → Bool) (opened : Join.Label n → Bool)
    (maps : Nat → MapSpec n) (β k : Nat) (f g h : Table n) (i : Nat) {V : Nat}
    (whole : s.Whole field) (pos : 0 < V) (width : 2*n+2*(maps i).bits+7 ≤ W)
    (layout : PayK.ReservedLayout H W n a (2^(maps i).bits) L C B endAt) :
    ∀ z ∈ header a (2^(maps i).bits) (PayK.payWeights a (2^(maps i).bits) L) L
      (2*n+(maps i).bits) (PayK.payLabels n a (2^(maps i).bits) L)
      (CellSumK.gross s field opened maps β k f g h i V) (mask field).val,
      Data W (z : Int) := by
  exact header_layout_fit field layout (by omega)
    (ShiftK.fit (by omega) (CellSumK.gross_le s field opened maps β k f g h i whole pos))

end MSSC.RAM.Flow.StageK
