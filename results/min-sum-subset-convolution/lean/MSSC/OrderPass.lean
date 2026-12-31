import MSSC.OrderBody

/-! A stable filter pass. The frame depends on the actual number
selected, so the second pass may begin immediately after this one. -/
namespace MSSC.RAM.Flow.OrderK

variable {H W K w D v r a b c j i k N : Nat} {m t : Mem} {xs ys : List Entry}

def scan := Cmd.loop 12 2 body

theorem scan_eval (h : Control m D v a b xs.length) (src : Tape m a xs)
    (pos : 0 < D) (small : v ≤ 1) (lo : 80 ≤ a) (hi : 80 ≤ b)
    (last : Addr H W (a+2*xs.length)) (far : Addr H W (b+2*xs.length))
    (sep : a+2*xs.length ≤ b ∨ b+2*xs.length ≤ a) (fit : Fit w xs) (bits : w+4 ≤ W) :
    ∃ t l, l = 15*xs.length+5*(select D v xs).length+1 ∧ Eval H W scan m t l ∧
      t 11 = ↑(b+2*(select D v xs).length : Nat) ∧
      Tape t b (select D v xs) ∧ Keep b (select D v xs).length m t := by
  have reg := last.down (j:=12) (by omega)
  induction xs generalizing m a b with
  | nil =>
    refine ⟨_,1,rfl,.done reg (by rw [h.rem]; simp),?_,by trivial,fun _ _ _ => rfl⟩
    simpa [select] using h.dst
  | cons e xs ih =>
    obtain ⟨K,val⟩ := e
    obtain ⟨key,payload,read⟩ := src
    rw [List.length_cons] at h last far sep ⊢
    obtain ⟨hk,hv⟩ := fit (K,val) List.mem_cons_self
    obtain ⟨s,l,cost,ev,ctrl,write,keep⟩ := body_eval h key payload pos small lo hi last
      (far.down (by omega)) hk hv bits
    have le : takeBit D v K ≤ 1 := by unfold takeBit; split <;> decide
    have first := keep.tape read (by omega) (by omega)
    obtain ⟨t,l',time,run,dst,out,save⟩ := ih ctrl first (by omega) (by omega)
      (last.down (by omega)) (far.down (by omega)) (by omega)
      (fun e he => fit e (List.mem_cons_of_mem _ he))
    have len : (select D v ((K,val)::xs)).length =
        takeBit D v K + (select D v xs).length := by
      by_cases e : K/D%2 = v <;> simp [select,takeBit,e,Nat.add_comm]
    refine ⟨_,_,?_,.again reg (by rw [h.rem]; omega) ev (reg.down (by decide))
      (Int.le_of_eq ctrl.zero) run,?_,?_,?_⟩
    · omega
    · rw [len,Nat.mul_add,←Nat.add_assoc]
      exact dst
    · by_cases eq : K/D%2 = v
      · simp only [takeBit,ite_eq_left eq,Nat.mul_one] at save out
        rw [select,List.filter_cons,ite_eq_left (by simp [eq])]
        exact ⟨(save b (by omega) (by omega)).trans (write eq).1,
          (save (b+1) (by omega) (by omega)).trans (write eq).2,out⟩
      · simp only [takeBit,ite_eq_right eq,Nat.mul_zero,Nat.add_zero] at out
        simpa [select,eq] using out
    · rw [len]
      intro j hj away
      exact (save j hj (by omega)).trans (keep j hj (by omega))

end MSSC.RAM.Flow.OrderK
