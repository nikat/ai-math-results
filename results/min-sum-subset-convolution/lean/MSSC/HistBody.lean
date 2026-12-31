import MSSC.HistLoad
import MSSC.HistAddress
import MSSC.HistState
import MSSC.SliceState

/-! One update from a raw word index and two signed integers.
The test modulus is read from the current trial. -/
namespace MSSC.RAM.Flow.HistK
open Kron Cyclic

variable {p q n H W y a b i r P Q w k B u L V R : Nat} {m t : Mem}

def body := Cmd.seq fetch (.seq address update)

theorem body_eval {value delta : Int}
    (pos : 0 < Q) (h : Head m a y P Q (r+1))
    (src : m a = i) (keyIn : m (a+1) = value) (weight : m (a+2) = delta)
    (hi : i < P) (lo : 80 ≤ y) (far : 80 ≤ a)
    (last : Addr H W (y+Q*P)) (end1 : Addr H W (a+3*(r+1)))
    (bound : value.natAbs ≤ 2^w) (fits : Q ≤ 2^k) (bits : w+k+4 ≤ W)
    (inc : Data W delta)
    (old : Data W (m (y+(key pos value).val*P+i)))
    (sum : Data W (m (y+(key pos value).val*P+i)+delta)) :
    ∃ t, Eval H W body m t 16 ∧ Head t (a+3) y P Q r ∧
      (∀ j, Keep j → t j = m j + (if j = y+(key pos value).val*P+i then delta else 0)) := by
  let d := y+(key pos value).val*P+i
  have lt := SliceK.column_lt (key pos value) hi
  have da : Addr H W d := last.down (by unfold d; omega)
  have high : 80 ≤ d := by unfold d; omega
  obtain ⟨m₁,l,idx,v,c,next,fr⟩ := fetch_eval h.ptr h.one src keyIn weight far
    (end1.down (by omega)) (last.down (j:=i) (by omega)).data
    (Nat.le_trans (width_of_pow bound) (by omega)) inc
  obtain ⟨m₂,adr,dst,keep⟩ := address_eval idx v
    ((fr 20 (by decide) (by decide)).trans h.base)
    ((fr 21 (by decide) (by decide)).trans h.stride)
    ((fr 46 (by decide) (by decide)).trans h.modulus) pos hi lo last bound fits bits
  have same (j : Nat) (hj : j < 10 ∨ 19 < j) (notPtr : j ≠ 22) : m₂ j = m j :=
    (keep j (by omega)).trans (fr j hj notPtr)
  have eq := same d (by omega) (by omega)
  obtain ⟨t,ev,rem,result,frame⟩ := update_eval (b:=d) dst ((keep 12 (by decide)).trans c)
    ((same 23 (by decide) (by decide)).trans h.rem) ((same 3 (by decide) (by decide)).trans h.one)
    high da (end1.down (by omega)) (by rw [eq]; exact old) (by rw [eq]; exact sum)
  have fix (j : Nat) (hj : Keep j) (away : j ≠ d) : t j = m j := by
    unfold Keep at hj
    exact (frame j (by omega) (by omega) away).trans (same j (by omega) (by omega))
  have ptr := (frame 22 (by decide) (by decide) (by omega)).trans
    ((keep 22 (by decide)).trans next)
  refine ⟨_,l.seq (adr.seq ev),h.next ptr rem (fun j hj low => fix j hj (by omega)),?_⟩
  intro j hj
  change t j = m j + (if j = d then delta else 0)
  by_cases e : j = d
  · subst j
    rw [ite_eq_left rfl,result,eq]
  · rw [ite_eq_right e,Int.add_zero,fix j hj e]

end MSSC.RAM.Flow.HistK
