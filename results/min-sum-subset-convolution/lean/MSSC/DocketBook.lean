import MSSC.MosaicLinked

/-! The batch counter ranges from the number of tasks down to one.
Directory slot zero is unused, and task headers are stored in reverse order. -/
namespace MSSC.RAM.Flow.DocketK

variable {α : Type} (xs : List α) (header : α → List Nat)

def directory := List.replicate 13 0 ++ xs.reverse.flatMap header

theorem directory_length (len : ∀ a ∈ xs, (header a).length = 13) :
    (directory xs header).length = 13*(xs.length+1) := by
  rw [directory,List.length_append,List.length_replicate,List.length_flatMap,
    List.map_congr_left (g:=fun _ => 13) (fun a ha => len a (List.mem_reverse.mp ha)),
    List.map_const',List.sum_replicate_nat,List.length_reverse]
  omega

theorem directory_split (pre : List α) (a : α) (rest : List α) :
    directory (pre ++ a::rest) header =
      directory rest header ++ (header a ++ pre.reverse.flatMap header) := by
  simp only [directory,List.reverse_append,List.reverse_cons,List.flatMap_append,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]

theorem directory_tape (len : ∀ a ∈ xs, (header a).length = 13)
    {b : Nat} {m : Mem} (tape : QuotaK.Tape m b (directory xs header))
    {a : α} {rest : List α} (suffix : (a::rest) <:+ xs) :
    QuotaK.Tape m (b+13*(rest.length+1)) (header a) := by
  have sub : rest ⊆ xs := (List.suffix_cons a rest).subset.trans suffix.subset
  have size := directory_length rest header (fun u hu => len u (sub hu))
  obtain ⟨pre,rfl⟩ := suffix
  rw [directory_split,ShiftK.tape_append_iff,size] at tape
  exact ((ShiftK.tape_append_iff ..).mp tape.2).1

end MSSC.RAM.Flow.DocketK
