import MSSC.DocketLinked

/-! The plan for a blank collection packet occupies four words in
increasing address order. The map reader consumes them in reverse. -/
namespace MSSC.RAM.Flow.MountK
open Covering Covering.Bundle

variable {n H W : Nat} (p : Part n) (i J root pt work B : Nat)
    (ls : List (Join.Label n)) {m : Mem}

def header : List Nat :=
  [PayK.reservedTags n work (2^(p.maps i).bits) ls.length B,
    PayK.payLabels n work (2^(p.maps i).bits) ls.length,2*ls.length,pt]

@[simp] theorem header_length : (header p i pt work B ls).length = 4 := rfl

theorem header_tape (lo : ScoreK.offset J+3 ≤ root)
    (tape : QuotaK.Tape m (root-ScoreK.offset J-3) (header p i pt work B ls)) :
    ScoreK.params m root J pt (2*ls.length)
      (PayK.payLabels n work (2^(p.maps i).bits) ls.length)
      (PayK.reservedTags n work (2^(p.maps i).bits) ls.length B) := by
  obtain ⟨tags,labels,len,ptr,_⟩ := tape
  have atIndex {a b v : Nat} (read : m a = v) (eq : b = a) : m b = v := eq.symm ▸ read
  exact ⟨atIndex ptr (by omega),atIndex len (by omega),atIndex labels (by omega),tags⟩

theorem header_fit (mid : pt ≤ work)
    (last : Addr H W (PayK.reservedLimit n work (2^(p.maps i).bits) ls.length B)) :
    ∀ a ∈ header p i pt work B ls, Data W (a : Int) := by
  have layout := PayK.reserveLayout (Nat.le_refl B) last (Nat.le_refl _)
  have room := layout.next
  have bound := layout.upto
  have before := layout.right
  intro a ha
  simp only [header,List.mem_cons,List.not_mem_nil,or_false] at ha
  exact (last.down (j:=a) (by omega)).data

theorem blank_fit (bits : 2*n+2*(p.maps i).bits+7 ≤ W)
    (last : Addr H W (PayK.reservedLimit n work (2^(p.maps i).bits) ls.length B)) :
    ∀ a ∈ CollectK.blank p i work ls, Data W (a : Int) := by
  intro a ha
  rcases List.mem_append.mp ha with label | info
  · exact StageK.labels_fit (by omega) a label
  · have layout := PayK.reserveLayout (Nat.le_refl B) last (Nat.le_refl _)
    exact StageK.header_layout_fit (t:=(p.maps i).bits) p.field layout (by omega)
      (last.down (Nat.zero_le _)).data a info

end MSSC.RAM.Flow.MountK
