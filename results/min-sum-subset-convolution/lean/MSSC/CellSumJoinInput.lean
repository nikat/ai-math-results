import MSSC.CellSumAggregate

/-! Pack a correction key into one integer. The first stream stores
one positive payment per open key. Each report requests its payment
by supplying the same key and a zero payload. -/
namespace MSSC.RAM.Flow.CellSumK
open Covering Covering.Join OrderK

variable {n w : Nat} (F : Fin n → Bool) (opened : Label n → Bool)
    (pay : Label n → Nat) (keys : List (Label n)) (zs : List Report)

def cellIndex (l : Label n) := l.1.val * 2^n + l.2.val

theorem cellIndex_lt (l : Label n) : cellIndex l < 2^(2*n) := pack_lt _ _

theorem cellIndex_eq (l t : Label n) : cellIndex l = cellIndex t ↔ l = t := by
  change pack l.1 l.2 = pack t.1 t.2 ↔ l = t
  rw [pack_eq,Prod.ext_iff]

def payRaw : List OrderK.Triple :=
  ((keys.filter opened).map fun l => (cellIndex l,0,(pay l : Int))) ++
    zs.map (fun z => (cellIndex (tagLabel F z),0,0))

theorem payRaw_length : (payRaw F opened pay keys zs).length =
    (keys.filter opened).length + zs.length := by
  simp only [payRaw,List.length_append,List.length_map]

theorem payRaw_small (bits : 2*n ≤ w) (bound : ∀ l ∈ keys, pay l ≤ 2^w) :
    Small w (payRaw F opened pay keys zs) := by
  have key (l : Label n) := Nat.lt_of_lt_of_le (cellIndex_lt l)
    (Nat.pow_le_pow_right (by decide) bits)
  intro e he
  rcases List.mem_append.mp he with hl | hr
  · obtain ⟨l,hm,rfl⟩ := List.mem_map.mp hl
    exact ⟨key l,Nat.zero_le _,by simpa using bound l (List.mem_filter.mp hm).1⟩
  · obtain ⟨z,_,rfl⟩ := List.mem_map.mp hr
    exact ⟨key _,Nat.zero_le _,Nat.zero_le _⟩

def payLeft (l : Label n) : Entry := (cellIndex l, pay l)
def payRight (z : Report) : Entry := (cellIndex (tagLabel F z),0)

theorem payRaw_convert :
    (payRaw F opened pay keys zs).map (convert (show 0 < 1 by decide)) =
      (keys.filter opened).map (payLeft pay) ++ zs.map (payRight F) := by
  rw [payRaw,List.map_append,List.map_map,List.map_map]
  have zero (x : Int) : (Cyclic.key (show 0 < 1 by decide) x).val = 0 :=
    Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Fin.isLt _))
  simp only [Function.comp_def,convert,Nat.mul_one,zero,Nat.add_zero]
  rfl

theorem payLeft_pos (positive : ∀ l ∈ keys, 0 < pay l) :
    ∀ e ∈ (keys.filter opened).map (payLeft pay), 0 < e.2 := by
  intro e he
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp he
  simpa [payLeft] using positive l (List.mem_filter.mp hl).1

theorem payRight_nonpos : ∀ e ∈ zs.map (payRight F), e.2 ≤ 0 := by
  intro e he
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
  exact Int.le_refl _

theorem payRaw_signed (positive : ∀ l ∈ keys, 0 < pay l) :
    ((payRaw F opened pay keys zs).map (convert (show 0 < 1 by decide))).Pairwise tagsFirst := by
  rw [payRaw_convert]
  exact tags_append (payLeft_pos opened pay keys positive) (payRight_nonpos F zs)

end MSSC.RAM.Flow.CellSumK
