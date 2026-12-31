import MSSC.CellSumSwap
import MSSC.CellSumMatched
import MSSC.CellSumScale

/-! The adjustment restores the trial modulus and axis width. -/
namespace MSSC.RAM.Flow.CellSumK
open Covering Covering.Tier Mixed ExactFilter

variable {n β k J t i V H W T d b : Nat} {f g h : Table n} {v m : Mem}
    {R : Nat → Prop} {c : Cmd}
    (s : Tier.Plan n) (F : Fin n → Bool) (opened : Join.Label n → Bool)
    (maps : Nat → MapSpec n)


variable {a w D K G : Nat} (pay : Join.Label n → Nat) (keys : List (Join.Label n))
    (zs : List OrderK.Report)

def adjust := Cmd.seq saveJoin (.seq matched (.seq finishSum restoreJoin))

def adjustTime (w N C : Nat) := matchTime w N C + 8

theorem adjust_eval
    (positive : ∀ l ∈ keys, 0 < pay l) (nd : keys.Nodup)
    (cover : ∀ z ∈ zs, tagLabel F z ∈ keys) (bound : ∀ l ∈ keys, pay l ≤ 2^w)
    (large : 2*n ≤ w) (bits : w+4 ≤ W)
    (zero : m 2 = 0) (one : m 3 = 1)
    (src : m 28 = a) (size : m 30 = (payRaw F opened pay keys zs).length)
    (digits : m 31 = w) (axis : Data W (m 32)) (modulus : Data W (m 46))
    (dense : m 35 = D) (kernel : m 36 = K) (pos : 0 < K)
    (lo : 80 ≤ a) (last : Addr H W (a+12*(payRaw F opened pay keys zs).length+2*zs.length))
    (read : OrderK.Raw m a (payRaw F opened pay keys zs))
    (eq : D = K*G+(zs.map (costTag F opened pay)).sum)
    (fit : Data W (D : Int)) :
    let N := (payRaw F opened pay keys zs).length
    ∃ t l, l ≤ adjustTime w N zs.length ∧ Eval H W adjust m t l ∧
      t 2 = 0 ∧ t 3 = 1 ∧ t 27 = G ∧
      (∀ j, QuotaK.retained j → j < a ∨ a+12*N+2*zs.length ≤ j → t j = m j) := by
  have regs := last.down (j:=79) (by omega)
  have wd : Data W (m 31) := by
    rw [digits]
    exact ShiftK.fit (p:=w) (by omega) (Nat.le_of_lt Nat.lt_two_pow_self)
  obtain ⟨u,save,ax,mod,dig,q,fr⟩ := saveJoin_eval zero one regs axis modulus wd
  have same : OrderK.Raw u a (payRaw F opened pay keys zs) :=
    OrderK.raw_congr read (fun j hj _ => fr j (by omega) (by omega) (by omega) (by omega))
  obtain ⟨x,l,time,run,z,o,acc,limits⟩ := matched_eval F opened pay keys zs positive nd cover
    bound large bits ((fr 28 (by decide) (by decide) (by decide) (by decide)).trans src)
    ((fr 30 (by decide) (by decide) (by decide) (by decide)).trans size) (dig.trans digits)
    q lo last same (ScoreK.data_le fit (by omega))
  have fixes (j : Nat) (hj : j = 35 ∨ j = 36 ∨ j = 44 ∨ j = 45) : x j = u j :=
    limits j (by unfold OrderK.protectedReg OrderK.kept OrderK.locateSafe; omega) (by omega)
  have dn := (fixes 35 (by decide)).trans
    ((fr 35 (by decide) (by decide) (by decide) (by decide)).trans dense)
  have kr := (fixes 36 (by decide)).trans
    ((fr 36 (by decide) (by decide) (by decide) (by decide)).trans kernel)
  obtain ⟨y,fin,ans,p⟩ := finishSum_eval acc dn kr pos eq regs fit
  have da := (p 44 (by decide)).trans ((fixes 44 (by decide)).trans ax)
  have dm := (p 45 (by decide)).trans ((fixes 45 (by decide)).trans mod)
  have z' := (p 2 (by decide)).trans z
  have o' := (p 3 (by decide)).trans o
  obtain ⟨t,back,ax',mod',keep⟩ := restoreJoin_eval z' o' regs
    (by rw [da]; exact axis) (by rw [dm]; exact modulus)
  refine ⟨_,_,?_,save.seq (run.seq (fin.seq back)),(keep 2 (by decide) (by decide)).trans z',
    (keep 3 (by decide) (by decide)).trans o',(keep 27 (by decide) (by decide)).trans ans,?_⟩
  · unfold adjustTime
    omega
  · intro j hj out
    by_cases h : j = 32
    · subst j; exact ax'.trans da
    by_cases r : j = 46
    · subst j; exact mod'.trans dm
    unfold QuotaK.retained at hj
    rw [keep j h r,p j (by omega),limits j
      (by unfold OrderK.protectedReg OrderK.kept OrderK.locateSafe; omega) (by omega)]
    exact fr j (by omega) (by omega) h r

end MSSC.RAM.Flow.CellSumK
