import MSSC.CollectAdd
import MSSC.CollectFetch
import MSSC.CollectLookup
import MSSC.CollectData

/-! Read the four fields of a request, find its residue entry and
add the weighted count. The destination may be shared by requests. -/
namespace MSSC.RAM.Flow.CollectK
open Covering Covering.Bundle

variable {H W V a b n r : Nat} {m t : Mem}

variable {e : Request} {v : Nat} {pos : 0 < V}

def step := Cmd.seq (.seq fetch lookup) add

theorem step_eval (one : m 3 = 1) (ptr : m 24 = a) (rem : m 25 = ↑(r+1 : Nat))
    (base : m 29 = b) (mod : m 46 = V) (rd : Ready H W b pos m e)
    (input : QuotaK.Tape m a e.words) (lo : 80 ≤ a)
    (last : Addr H W (a+4)) (ctr : Addr H W r)
    (acc : m e.dst = v) (fits : Data W (↑(v+e.value : Nat))) :
    ∃ t, Eval H W step m t 21 ∧ t 24 = ↑(a+4 : Nat) ∧ t 25 = r ∧
      (∀ j, safe j → t j = m j + ↑(if j = e.dst then e.value else 0 : Nat)) := by
  obtain ⟨s,load,row,addr,weight,dst,next,len,keep⟩ := fetch_eval one ptr rem input
    rd.row rd.addr.data rd.weight rd.dst.data lo last ctr
  have src := rd.read
  have bank := rd.bank
  have out := rd.high
  have high (j : Nat) (hj : 80 ≤ j) := keep j (by omega) (by omega) (by omega)
  obtain ⟨u,get,count,save⟩ := lookup_eval row addr
    ((keep 29 (by decide) (by decide) (by decide)).trans base)
    ((keep 46 (by decide) (by decide) (by decide)).trans mod) pos
    ((high e.addr src).trans rd.target) ((high _ bank).trans rd.output)
    (last.down (by omega)) rd.addr bank rd.ptr rd.count rd.word rd.div rd.mul
  obtain ⟨t,put,total,fr⟩ := add_eval ((save 17 (by decide) (by decide)).trans weight)
    ((save 18 (by decide) (by decide)).trans dst) count
    ((save _ (by omega) (by omega)).trans ((high _ out).trans acc)) rd.dst out fits
  refine ⟨t,(load.seq get).seq put,
    (fr 24 (by decide) (by omega)).trans ((save 24 (by decide) (by decide)).trans next),
    (fr 25 (by decide) (by omega)).trans ((save 25 (by decide) (by decide)).trans len),?_⟩
  intro j hj
  unfold safe at hj
  by_cases eq : j = e.dst
  · subst j
    rw [ite_eq_left rfl,acc,← Int.natCast_add]
    exact total
  rw [ite_eq_right eq,Int.natCast_zero,Int.add_zero]
  exact (fr j (by omega) eq).trans ((save j (by omega) (by omega)).trans
    (keep j (by omega) (by omega) (by omega)))

end MSSC.RAM.Flow.CollectK
