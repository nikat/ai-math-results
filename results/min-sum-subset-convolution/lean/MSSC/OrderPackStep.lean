import MSSC.OrderStream
import MSSC.OrderStore
import MSSC.OrderKey
import MSSC.HistLoad

/-! Read one triple, form the canonical combined key, and append
the key and payload to the packed array. -/
namespace MSSC.RAM.Flow.OrderK

variable {H W w D r a b c j i k N Q L : Nat} {m t : Mem}

def packBody := Cmd.seq HistK.fetch (.seq makeKey storePair)

theorem packBody_eval {v d : Int} (pos : 0 < Q) (h : Cursor m Q a b (r+1))
    (src : m a = i) (val : m (a+1) = v) (tag : m (a+2) = d)
    (lo : 80 ≤ a) (hi : 80 ≤ b) (last : Addr H W (a+3*(r+1))) (far : Addr H W (b+2*(r+1)))
    (idx : i < 2^w) (bound : v.natAbs ≤ 2^w) (weight : d.natAbs ≤ 2^w)
    (fits : Q ≤ 2^k) (bits : w+k+4 ≤ W) :
    ∃ t, Eval H W packBody m t 16 ∧ Cursor t Q (a+3) (b+2) r ∧
      t b = ↑(i*Q+(Cyclic.key pos v).val : Nat) ∧ t (b+1) = d ∧
      (∀ j, spared j → j ≠ b → j ≠ b+1 → t j = m j) := by
  have fit (x : Int) (hx : x.natAbs ≤ 2^w) : Data W x :=
    Nat.le_trans (Kron.width_of_pow hx) (by omega)
  obtain ⟨s,ev,si,sv,sd,next,save⟩ := HistK.fetch_eval h.src h.one src val tag lo
    (last.down (by omega)) (fit i (by simpa using Nat.le_of_lt idx)) (fit v bound) (fit d weight)
  obtain ⟨u,enc,key,hold⟩ := makeKey_eval si sv
    ((save 46 (by decide) (by decide)).trans h.modulus) pos (last.down (by omega)) idx bound fits bits
  have same (j : Nat) (hj : j < 10 ∨ 19 < j) (ne : j ≠ 22) : u j = m j :=
    (hold j (by omega) (by omega)).trans (save j hj ne)
  obtain ⟨t,emit,out,pay,dst,rem,frame⟩ := store_eval
    ((same 20 (by decide) (by decide)).trans h.dst) key ((hold 12 (by decide) (by decide)).trans sd)
    ((same 23 (by decide) (by decide)).trans h.rem) ((same 3 (by decide) (by decide)).trans h.one)
    hi far (Nat.le_trans (Kron.width_of_pow (m:=w+k)
      (by simpa only [Int.natAbs_natCast] using Nat.le_of_lt (code_lt pos v idx fits))) (by omega)) (fit d weight)
  have keep (j : Nat) (hj : spared j) (f : j ≠ b) (g : j ≠ b+1) : t j = m j := by
    unfold spared at hj
    exact (frame j (by omega) (by omega) f g).trans (same j (by omega) (by omega))
  have ptr := (frame 22 (by decide) (by decide) (by omega) (by omega)).trans
    ((hold 22 (by decide) (by decide)).trans next)
  exact ⟨_,ev.seq (enc.seq emit),⟨(keep 2 (by decide) (by omega) (by omega)).trans h.zero,
    (keep 3 (by decide) (by omega) (by omega)).trans h.one,ptr,dst,rem,
    (keep 46 (by decide) (by omega) (by omega)).trans h.modulus⟩,out,pay,keep⟩

end MSSC.RAM.Flow.OrderK
