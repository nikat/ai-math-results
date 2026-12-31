import MSSC.EmitLayout
import MSSC.EmitClients

/-! A single contiguous region holds the raw input, alternate arrays,
stack and output tape. Buffer positions are computed by the program. -/
namespace MSSC.RAM.Flow.OrderK
open List

variable {H W w a b c r i j N T : Nat} {m s t : Mem}
  {act : Cmd} {ds expected : List Report} {ps : List Int} {x y : Int}
  {R : Mem → List Report → Prop} {work : Nat → Prop}

variable {xs : List Triple} {Q k z : Nat}

def linear := Cmd.seq locate (deliver writePair)

def protectedReg (j : Nat) := kept j ∧ locateSafe j

def Limits (a N C : Nat) (m t : Mem) :=
  ∀ j, protectedReg j → j < a+3*N ∨ a+12*N+2*C ≤ j → t j = m j

def workSteps (d N C : Nat) := d*(40*N+16)+41*N+26+9*C

theorem linear_eval (pos : 0 < Q) (src : m 28 = a) (size : m 30 = xs.length)
    (digits : m 32 = ↑(w+k : Nat)) (modulus : m 46 = Q)
    (lo : 80 ≤ a) (last : Addr H W (a+12*xs.length+2*residualCount Q xs))
    (read : Raw m a xs) (small : Small w xs) (fits : Q ≤ 2^k) (bits : w+k+4 ≤ W)
    (signed : (xs.map (convert pos)).Pairwise tagsFirst)
    (fit : ∀ e ∈ reports (sortedRows pos xs (w+k)), Data W e.1 ∧ Data W e.2) :
    ∃ t l, l ≤ workSteps (w+k) xs.length (residualCount Q xs) ∧ Eval H W linear m t l ∧
      t 34 = ↑(a+12*xs.length+2*residualCount Q xs : Nat) ∧
      PairsTape t (a+12*xs.length) (reports (sortedRows pos xs (w+k))) ∧
      Raw t a xs ∧ Limits a xs.length (residualCount Q xs) m t := by
  have near := last.down (j:=a+12*xs.length) (by omega)
  obtain ⟨s,init,b,c,ptr,dst,fr⟩ := locate_eval src size lo near
  have h : Header s Q a (a+3*xs.length) (a+7*xs.length) xs.length (w+k) :=
    ⟨(fr _ (by decide)).trans src,b,(fr _ (by decide)).trans size,c,
      (fr _ (by decide)).trans digits,(fr _ (by decide)).trans modulus⟩
  have fresh := raw_congr read (t:=s) (fun j hj _ => fr j (by unfold locateSafe; omega))
  obtain ⟨t,l,time,run,out,tape,save⟩ := written_eval pos h (layout_linear lo near)
    fresh small fits bits signed ptr (space_linear lo near) dst (by omega) last (by omega) fit
  have eq := (reports_length (sortedRows pos xs (w+k))).trans
    (sortedRows_spec pos small fits signed).2.2.2
  have frame : Limits a xs.length (residualCount Q xs) m t := by
    intro j hj away
    obtain ⟨keep,ok⟩ := hj
    have off : ¬writeWork (a+12*xs.length) (reports (sortedRows pos xs (w+k))) j := by
      unfold writeWork
      rw [eq]
      unfold locateSafe at ok
      omega
    exact (save j keep (by unfold Away; omega) (by unfold Away; omega)
      (by unfold Away; omega) off).trans (fr j ok)
  refine ⟨_,_,?_,init.seq run,out,tape,?_,frame⟩
  · unfold listCost at time
    unfold workSteps
    rw [Nat.mul_comm (residualCount Q xs)] at time
    omega
  · exact raw_congr read (fun j hj top =>
      frame j (by unfold protectedReg kept locateSafe; omega) (.inl top))

end MSSC.RAM.Flow.OrderK
