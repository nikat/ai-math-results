import MSSC.SpliceWrite

/-! The input memory for the startup loop. The tape stores alternating
destinations and values above the archive. The loop leaves the tape
unchanged and installs each value at its destination. -/
namespace MSSC.RAM.Flow.SpliceK
open Covering BundleK MountK

variable {n β k q H W : Nat} {ρ : Roles} {f g h : Table n}
    (v : Mem) (src : Nat) (ws : List (Nat × Nat))

def arm (v : Mem) (src count : Nat) : Mem :=
  write (write (write (write v 2 0) 3 1) 11 src) 12 count

def init : Mem := install (arm v src ws.length) (words src (SweepK.pairs ws))

theorem init_tape : QuotaK.Tape (init v src ws) src (SweepK.pairs ws) :=
  words_tape _ _ _ (install_at _ _ (words_nodup ..))

theorem init_outside (j : Nat) (outside : j < src ∨ src+2*ws.length ≤ j) :
    init v src ws j = arm v src ws.length j := by
  apply install_off
  rw [words_mem,SweepK.pairs_length]
  omega

theorem init_regs (lo : 80 ≤ src) :
    init v src ws 2 = 0 ∧ init v src ws 3 = 1 ∧
    init v src ws 11 = src ∧ init v src ws 12 = ws.length := by
  rw [init_outside v src ws 2 (by omega),init_outside v src ws 3 (by omega),
    init_outside v src ws 11 (by omega),init_outside v src ws 12 (by omega)]
  simp [arm,write]

theorem init_keep (j : Nat) (reg : j ≠ 2 ∧ j ≠ 3 ∧ j ≠ 11 ∧ j ≠ 12)
    (outside : j < src ∨ src+2*ws.length ≤ j) : init v src ws j = v j := by
  rw [init_outside v src ws j outside]
  simp [arm,write,reg.1,reg.2.1,reg.2.2.1,reg.2.2.2]

theorem init_prepared (pos : 1 ≤ n) (rd : AxisK.Prepared β k q f g h ρ v)
    (below : ∀ j, axisKept n j → j < src) :
    AxisK.Prepared β k q f g h ρ (init v src ws) :=
  prepared_transfer pos rd (fun j hj =>
    init_keep v src ws j (by unfold axisKept at hj; omega) (.inl (below j hj)))

theorem pairs_fit (far : Addr H W (src+2*ws.length))
    (safe : ∀ p ∈ ws, 16 ≤ p.1 ∧ p.1 < src ∧ Data W (p.2 : Int)) :
    ∀ x ∈ SweepK.pairs ws, Data W (x : Int) := by
  intro x hx
  obtain ⟨p,hp,hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨_,lt,fit⟩ := safe p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact (far.down (j:=p.1) (by omega)).data
  · exact fit

theorem arm_eval (tape : QuotaK.Tape v src (SweepK.pairs ws)) (z : v 2 = 0) (o : v 3 = 1)
    (lo : 80 ≤ src) (far : Addr H W (src+2*ws.length))
    (safe : ∀ p ∈ ws, 16 ≤ p.1 ∧ p.1 < src ∧ Data W (p.2 : Int))
    (nd : (ws.map Prod.fst).Nodup) :
    ∃ t, Eval H W patch (arm v src ws.length) t (8*ws.length+1) ∧ install t ws = t ∧
      (∀ j, j < 11 ∨ 15 < j → j ∉ ws.map Prod.fst → t j = v j) := by
  have same (j : Nat) (hj : j < 11 ∨ 15 < j) : arm v src ws.length j = v j := by
    by_cases h₂ : j = 2
    · simp [arm,write,h₂,z]
    by_cases h₃ : j = 3
    · simp [arm,write,h₃,o]
    simp [arm,write,h₂,h₃,show j ≠ 11 by omega,show j ≠ 12 by omega]
  have read := QuotaK.tape_congr tape (fun j hj _ => same j (by omega))
  obtain ⟨t,ev,fixed,keep⟩ := patch_eval ((same 2 (by decide)).trans z)
    ((same 3 (by decide)).trans o) (by simp [arm,write]) (write_same ..) read lo far safe nd
  exact ⟨t,ev,fixed,fun j hj away => (keep j hj away).trans (same j hj)⟩

theorem init_eval (lo : 80 ≤ src) (far : Addr H W (src+2*ws.length))
    (safe : ∀ p ∈ ws, 16 ≤ p.1 ∧ p.1 < src ∧ Data W (p.2 : Int))
    (nd : (ws.map Prod.fst).Nodup) :
    ∃ t, Eval H W patch (init v src ws) t (8*ws.length+1) ∧ install t ws = t ∧
      t 2 = 0 ∧ t 3 = 1 ∧ QuotaK.Tape t src (SweepK.pairs ws) ∧
      (∀ j, j < 11 ∨ 15 < j → j ≠ 2 → j ≠ 3 → j < src ∨ src+2*ws.length ≤ j →
        j ∉ ws.map Prod.fst → t j = v j) := by
  obtain ⟨z,o,ptr,len⟩ := init_regs v src ws lo
  have tape := init_tape v src ws
  obtain ⟨t,ev,written,keep⟩ := patch_eval z o ptr len tape lo far safe nd
  have away (j : Nat) (hj : j < 16 ∨ src ≤ j) : j ∉ ws.map Prod.fst := by
    intro h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    obtain ⟨_,_,_⟩ := safe p hp
    omega
  refine ⟨t,ev,written,(keep 2 (by decide) (away 2 (by omega))).trans z,
    (keep 3 (by decide) (away 3 (by omega))).trans o,?_,?_⟩
  · exact QuotaK.tape_congr tape (fun j hj _ => keep j (by omega) (away j (.inr hj)))
  · intro j hj h₂ h₃ outside off
    exact (keep j hj off).trans (init_keep v src ws j (by omega) outside)

theorem prepared_eval (lo : 80 ≤ src) (far : Addr H W (src+2*ws.length))
    (safe : ∀ p ∈ ws, 16 ≤ p.1 ∧ p.1 < src ∧ Data W (p.2 : Int))
    (nd : (ws.map Prod.fst).Nodup) (pos : 1 ≤ n) (rd : AxisK.Prepared β k q f g h ρ v)
    (below : ∀ j, axisKept n j → j < src)
    (off : ∀ j, axisKept n j → j ∉ ws.map Prod.fst) :
    ∃ t, Eval H W patch (init v src ws) t (8*ws.length+1) ∧ install t ws = t ∧
      t 2 = 0 ∧ t 3 = 1 ∧ AxisK.Prepared β k q f g h ρ t ∧
      (∀ j, axisKept n j → t j = v j) ∧ (∀ p ∈ ws, t p.1 = p.2) := by
  obtain ⟨t,ev,fixed,z,o,_,keep⟩ := init_eval v src ws lo far safe nd
  have same (j : Nat) (hj : axisKept n j) : t j = v j := by
    apply keep j _ _ _ (.inl (below j hj)) (off j hj) <;> unfold axisKept at hj <;> omega
  exact ⟨t,ev,fixed,z,o,prepared_transfer pos rd same,same,
    fun p hp => (congrFun fixed p.1).symm.trans (install_at t ws nd p hp)⟩

end MSSC.RAM.Flow.SpliceK
