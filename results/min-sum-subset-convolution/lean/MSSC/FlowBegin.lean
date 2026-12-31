import MSSC.FlowCurrent

/-! Initialize the prefix minima and the two round counters, preserving
the input headers and both relocated tables. -/
namespace MSSC.RAM.Flow.Refine

def beginRounds : Cmd :=
  .seq clear (.seq (.op (.literal 9 0)) (.op (.add 8 1 9)))

theorem begin_eval {n β H W : Nat} {m : Mem} {f g : Table n}
    (arr : Copy.Arrays β f g m) (high : 256*2^n ≤ H) (bits : n+4*β+14 ≤ W) :
    ∃ t k, k ≤ 4*n+24+15*2^n ∧ Eval H W beginRounds m t k ∧ Current β 0 f g t := by
  have width : n+10 ≤ W := by omega
  obtain ⟨s,k,le,clr,zero,keep⟩ := clear_eval arr.size high width
  have room := Pack.base_room n
  have saved : Copy.Arrays β f g s := by
    apply arr.frame
    intro i hi
    unfold Copy.Protected at hi
    exact keep i (by unfold recordAddr; omega)
  have last := end_addr n high width
  have reg : Addr H W 9 := last.down (by unfold recordAddr; omega)
  have data : Data W (β : Int) := by
    change β.log2+2 ≤ W
    have := Nat.log2_le_self β
    omega
  let u := write s 9 0
  have level : Eval H W (.op (.literal 9 0)) s u 1 :=
    .op (.literal reg (reg.down (j:=0) (by decide)).data)
  have count := Eval.binary .add (m:=u) (reg.down (j:=8) (by decide))
    (reg.down (j:=1) (by decide)) reg data (by simp [u,write,Bin.apply,saved.bits])
  refine ⟨_,_,by omega,clr.seq (level.seq count),?_,write_same ..,?_,?_⟩
  · exact (saved.write_free (i:=9) (by unfold Copy.Protected; omega) 0).write_free
      (i:=8) (by unfold Copy.Protected; omega) β
  · simp [u,write]
  · have init : (fun i : Index n => write u 8 β (recordAddr n i.val)) = fun _ => 0 := by
      funext i
      have := i.isLt
      unfold u
      rw [write_other (show recordAddr n i.val ≠ 8 by unfold recordAddr; omega),
        write_other (show recordAddr n i.val ≠ 9 by unfold recordAddr; omega)]
      exact zero _ (by unfold recordAddr; omega) (by unfold recordAddr; omega)
    rw [init]
    exact prefix_zero β f g

end MSSC.RAM.Flow.Refine
