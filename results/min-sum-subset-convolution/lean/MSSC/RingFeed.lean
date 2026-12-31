import MSSC.RingRegisters
import MSSC.RingTransfer

/-! Bring the two rows into the same reusable work area. -/
namespace MSSC.RAM.Flow.RingK
open SliceK FoldK

variable {H W a b c d x y z v R V N Q i r k w u n : Nat} {m t : Mem}

def feed := Cmd.seq restore (.seq (transfer 72 64 70) (transfer 73 66 70))

theorem feed_eval {f g : Fin Q → Int}
    (room : Scratch H W x y z v V) (cap : Q ≤ V)
    (ptr : Pointers x y z v m) (len : m 46 = Q)
    (src : m 72 = a) (other : m 73 = c)
    (ax : v+2*V ≤ a) (cx : v+2*V ≤ c)
    (ha : Addr H W (a+Q)) (hc : Addr H W (c+Q))
    (hf : ∀ i, Data W (f i)) (hg : ∀ i, Data W (g i))
    (left : ∀ i : Fin Q, m (a+i.val) = f i) (right : ∀ i : Fin Q, m (c+i.val) = g i) :
    ∃ t, Eval H W feed m t (14*Q+22) ∧
      t 26 = x ∧ t 27 = y ∧ t 28 = z ∧ t 30 = v ∧
      (∀ i : Fin Q, t (x+i.val) = f i) ∧ (∀ i : Fin Q, t (z+i.val) = g i) ∧
      (∀ j, Cell j → Outside x v V j → t j = m j) := by
  have lx := room.start
  obtain ⟨ly,lz,lv⟩ := room.low
  have xy := room.xy
  have yz := room.yz
  have zv := room.zv
  have regs := room.regs
  obtain ⟨sx,sy,sz,sv⟩ := ptr
  obtain ⟨u₀,rs,_,one,tx,ty,tz,tv,save⟩ := restore_eval regs sx sy sz sv
    (ha.down (j:=x) (by omega)) (ha.down (j:=y) (by omega)) (ha.down (j:=z) (by omega)) (ha.down (j:=v) (by omega))
  have low (j : Nat) (h : 46 = j ∨ 64 ≤ j ∧ j ≠ 70) : u₀ j = m j :=
    save j (by unfold Cell reserved; omega)
  obtain ⟨u₁,copy₁,first,keep₁⟩ :=
    transfer_eval regs (s:=72) (d:=64) (l:=70) (by decide) (by decide) (by decide)
      ((low 72 (by decide)).trans src) ((low 64 (by decide)).trans sx)
      (N:=1) one ((low 46 (by decide)).trans len) (by omega) lx ha
      (ha.down (by omega)) (.inr (by omega)) (by decide) (regs.down (by decide))
      (fun j => (low _ (by omega)).trans (left j)) hf
  simp only [Nat.mul_one] at first keep₁
  have header (j : Nat) (hj : 19 < j ∧ j < 80) : u₁ j = u₀ j :=
    keep₁ j (by omega) (by intro i; omega)
  obtain ⟨t,copy₂,second,keep₂⟩ :=
    transfer_eval regs (s:=73) (d:=66) (l:=70) (by decide) (by decide) (by decide)
      ((header 73 (by decide)).trans ((low 73 (by decide)).trans other))
      ((header 66 (by decide)).trans ((low 66 (by decide)).trans sz))
      (N:=1) ((header 70 (by decide)).trans one)
      ((header 46 (by decide)).trans ((low 46 (by decide)).trans len))
      (by omega) lz hc (hc.down (by omega)) (.inr (by omega)) (by decide)
      (regs.down (by decide)) (fun j => (keep₁ _ (by omega) (by intro i; omega)).trans
        ((low _ (by omega)).trans (right j))) hg
  simp only [Nat.mul_one] at second keep₂
  have last (j : Nat) (hj : 19 < j ∧ j < 80) : t j = u₀ j :=
    (keep₂ j (by omega) (by intro i; omega)).trans (header j hj)
  rw [show 14*Q+22 = 6+(7*Q+8+(7*Q+8)) by omega]
  refine ⟨_,rs.seq (copy₁.seq copy₂),(last _ (by decide)).trans tx,
    (last _ (by decide)).trans ty,(last _ (by decide)).trans tz,
    (last _ (by decide)).trans tv,?_,second,?_⟩
  · intro i
    exact (keep₂ _ (by omega) (by intro j; omega)).trans (first i)
  · intro j hj away
    have good : j < 10 ∨ 19 < j := by unfold Cell reserved at hj; omega
    unfold Outside at away
    exact (keep₂ _ good (by intro i; omega)).trans
      ((keep₁ _ good (by intro i; omega)).trans (save _ hj))

end MSSC.RAM.Flow.RingK
