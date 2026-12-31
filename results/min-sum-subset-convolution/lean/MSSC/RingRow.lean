import MSSC.RingFeed
import MSSC.RingValues

/-! Compute one row and transpose it while copying it back.
Only this column can change outside the scratch area and registers. -/
namespace MSSC.RAM.Flow.RingK
open SliceK FoldK

variable {H W a b c d x y z v R V N Q i r k w u n : Nat} {m t : Mem}

def row (u : Nat) := Cmd.seq feed (.seq (kernel u) (transfer 65 74 69))

theorem row_eval {f g : Fin Q → Int}
    (room : Scratch H W x y z v V) (cap : block u Q ≤ V)
    (ptr : Pointers x y z v m) (len : m 46 = Q)
    (src : m 72 = a) (other : m 73 = c) (dst : m 74 = b) (stride : m 69 = N)
    (ax : v+2*V ≤ a) (cx : v+2*V ≤ c) (bx : v+2*V ≤ b)
    (ha : Addr H W (a+Q)) (hc : Addr H W (c+Q)) (hb : Addr H W (b+Q*N))
    (pos : 0 < Q) (digit : 0 < u) (rows : 0 < N)
    (hf : ∀ i, (f i).natAbs ≤ 2^w) (hg : ∀ i, (g i).natAbs ≤ 2^w)
    (left : ∀ i : Fin Q, m (a+i.val) = f i) (right : ∀ i : Fin Q, m (c+i.val) = g i)
    (dim : Cyclic.size (2^u) ≤ 2^k) (fits : Q ≤ 2^k) (bits : rowWidth u Q k w ≤ W) :
    ∃ t l, l ≤ rowCost u Q k ∧ Eval H W (row u) m t l ∧
      (∀ i : Fin Q, t (b+i.val*N) = Cyclic.convolution f g i) ∧
      (∀ j, Cell j → Outside x v V j → (∀ i : Fin Q, j ≠ b+i.val*N) → t j = m j) := by
  have small := fits_scratch digit cap
  obtain ⟨width,data⟩ := Nat.max_le.mp bits
  have val {a : Int} (h : a.natAbs ≤ 2^w) : Data W a :=
    Nat.le_trans (Kron.width_of_pow h) (by omega)
  obtain ⟨t₁,input,sx,sy,sz,sv,p,q,first⟩ :=
    feed_eval room small ptr len src other ax cx ha hc
      (fun i => val (hf i)) (fun i => val (hg i)) left right
  have lx := room.start
  obtain ⟨ly,lz,lv⟩ := room.low
  have yz := room.yz
  have zv := room.zv
  have lo (j : Nat) (h : j < 80) : Outside x v V j := .inl (by omega)
  obtain ⟨t₂,l,time,work,prod,keep⟩ := kernel_eval room.free cap sx sy sz sv
    ((first 46 (by decide) (lo _ (by decide))).trans len) pos digit hf hg p q dim fits width
  have kept (j : Nat) (hj : Cell j) (away : Outside x v V j) : t₂ j = m j :=
    (keep _ hj.1 (room.away away)).trans (first j hj away)
  have fixed (j : Nat) (hj : Cell j) (small : j < 80) := kept j hj (lo _ small)
  have strideFit := Nat.le_mul_of_pos_left N pos
  obtain ⟨t,back,out,frame⟩ :=
    transfer_eval room.regs (s:=65) (d:=74) (l:=69) (by decide) (by decide) (by decide)
      ((fixed _ (by decide) (by decide)).trans ptr.2.1)
      ((fixed _ (by decide) (by decide)).trans dst)
      ((fixed _ (by decide) (by decide)).trans stride)
      ((fixed _ (by decide) (by decide)).trans len) ly (by omega)
      (hb.down (by omega)) hb (.inl (by omega)) rows (hb.down (by omega)) prod
      (fun i => Nat.le_trans (Kron.width_of_pow (conv_bound fits hf hg i)) data)
  refine ⟨_,_,?_,input.seq (work.seq back),out,?_⟩
  · unfold rowCost
    omega
  · intro j hj away miss
    exact (frame j (by unfold Cell reserved at hj; omega) miss).trans (kept j hj away)

end MSSC.RAM.Flow.RingK
