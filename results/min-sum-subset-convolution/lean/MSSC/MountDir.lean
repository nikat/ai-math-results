import MSSC.MountSafe

/-! The installed state retains the pointer directory. Its entries and
the reader reset words are disjoint from all collection slots. -/
namespace MSSC.RAM.Flow.MountK.Plan
open Covering Covering.Bundle ScoreK BundleK SweepK CollectK

variable {n β k q i B j J H W d x a b count base : Nat} {f g h : Table n}
    {R : Nat → Prop} {v : Mem} {ps : List (Part n)} {xs : List Nat} {A : Plan n}

variable (s : A.Setup ps i J B base β k q j H W d f g h R v)
    (stored : Stored H W d j a b R v (A.state ps i J B d x count base xs))

include s stored

theorem Setup.directory_updated :
    Directory (A.stable ps i J B R) (A.updated ps i J B d x count base xs v)
      H W d (ps.map A.root) := by
  have rd := directory_transfer (slots:=[]) s.directory (fun _ _ _ => List.not_mem_nil)
    List.not_mem_nil (fun l hl => s.anchor stored l hl.1)
  refine ⟨?_,rd.base,.inl rd.reg,rd.low,fun l lo hi => .inl (rd.static l lo hi),
    rd.len,rd.read,rd.far⟩
  intro l hl
  rcases hl with fixed | written
  · exact rd.safe l fixed
  · have mem : l ∈ (A.state ps i J B d x count base xs).map Prod.fst :=
      in_state l written
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
    have low := (stored.safe e he).1
    omega

theorem Setup.clear :
    ∀ l, d ≤ l → l < d+1+ps.length → l ∉ SweepK.slots ps A.pt A.keys := by
  intro l lo hi hm
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
  exact s.fixed_off stored p hp (s.directory.static _ lo (by rwa [List.length_map]))

omit s stored in
theorem Setup.pad (_s : A.Setup ps i J B base β k q j H W d f g h R v)
    (stored : Stored H W d j a b R v (A.state ps i J B d x count base xs)) :
    ∀ p ∈ ps, A.live ps i J B d x count base xs R (A.root p+2) ∧
      A.root p+2 ∉ SweepK.slots ps A.pt A.keys := by
  intro p hp
  have nt := A.table_nd ps i J B d x count base xs stored.nd
  refine ⟨.inr ?_,A.pad_off ps i J B nt p hp⟩
  apply List.mem_map.mpr
  refine ⟨(A.root p+2,0),?_,rfl⟩
  exact List.mem_append_right _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨p,hp,List.mem_cons_self⟩))

end MSSC.RAM.Flow.MountK.Plan
