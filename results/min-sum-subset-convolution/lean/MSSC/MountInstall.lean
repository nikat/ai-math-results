import MSSC.DocketLinked

/-! Apply writes in tape order. At a repeated address the last write
wins. With distinct addresses every listed assignment is retained. -/
namespace MSSC.RAM.Flow.MountK

variable (v : Mem) (ws : List (Nat × Nat))

def install : Mem := ws.foldl (fun m p => write m p.1 p.2) v

theorem install_append (ys : List (Nat × Nat)) :
    install v (ws ++ ys) = install (install v ws) ys := by
  simp only [install,List.foldl_append]

theorem install_off (j : Nat) (h : j ∉ ws.map Prod.fst) : install v ws j = v j := by
  induction ws generalizing v with
  | nil => rfl
  | cons p ws ih =>
    rw [List.map_cons,List.mem_cons,not_or] at h
    exact (ih (write v p.1 p.2) h.2).trans (write_other h.1 v _)

theorem install_at (nd : (ws.map Prod.fst).Nodup) (p : Nat × Nat) (hp : p ∈ ws) :
    install v ws p.1 = p.2 := by
  induction ws generalizing v with
  | nil => contradiction
  | cons q ws ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    change install (write v q.1 q.2) ws p.1 = _
    rcases List.mem_cons.mp hp with rfl | ht
    · rw [install_off _ _ _ nd.1,write_same]
    · exact ih _ nd.2 ht

theorem install_mem (j : Nat) (h : j ∈ ws.map Prod.fst) :
    ∃ p ∈ ws, p.1 = j ∧ (p.2 : Int) = install v ws j := by
  induction ws generalizing v with
  | nil => contradiction
  | cons p ws ih =>
    change ∃ q ∈ p::ws, q.1 = j ∧ (q.2 : Int) = install (write v p.1 p.2) ws j
    by_cases ht : j ∈ ws.map Prod.fst
    · obtain ⟨q,hq,eq,atq⟩ := ih (write v p.1 p.2) ht
      exact ⟨q,List.mem_cons_of_mem _ hq,eq,atq⟩
    · rw [List.map_cons,List.mem_cons] at h
      have eq := h.resolve_right ht
      refine ⟨p,List.mem_cons_self,eq.symm,?_⟩
      rw [install_off _ _ _ ht,eq,write_same]

theorem install_supplies (R : Nat → Prop) (j : Nat) (hj : R j ∨ j ∈ ws.map Prod.fst) :
    SweepK.Supplies R v ws (install v ws) j := by
  by_cases h : j ∈ ws.map Prod.fst
  · exact .inr (install_mem v ws j h)
  · exact .inl ⟨hj.resolve_right h,(install_off v ws j h).symm⟩

end MSSC.RAM.Flow.MountK
