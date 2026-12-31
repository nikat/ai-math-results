import MSSC.FlowUnpack
import MSSC.FlowBank

/-! Decode one saved pair and write it to a fresh destination. The
pointer moves by two and the remaining packed pairs are preserved. -/
namespace MSSC.RAM.Flow.Pack
variable {H W w i ptr : Nat} {m : Mem} {x y : Int}

def putPair : Cmd :=
  .seq (.op (.store 25 13))
  (.seq (.op (.add 25 25 5))
  (.seq (.op (.store 25 15)) (.op (.add 25 25 5))))

def movePair (i : Nat) : Cmd := .seq (.op (.add 21 i 3)) (.seq decode putPair)

theorem putPair_eval (far : 25 < ptr) (last : Addr H W (ptr+2)) (dest : m 25 = ptr)
    (one : m 5 = 1) (fx : m 13 = x) (fy : m 15 = y) (dx : Data W x) (dy : Data W y) :
    ∃ t, Eval H W putPair m t 4 ∧ t ptr = x ∧ t (ptr+1) = y ∧ t 25 = ↑(ptr+2 : Nat) ∧
      (∀ j, j ≠ 25 → j ≠ ptr → j ≠ ptr+1 → t j = m j) := by
  have a : Addr H W 25 := last.down (by omega)
  have b : Addr H W 5 := last.down (by omega)
  have c : Addr H W (ptr+1) := last.down (by omega)
  have fst := Eval.store a (show Addr H W 13 from last.down (by omega)) (last.down (by omega)) dx dest fx
  let s := write m ptr x
  have inc := Eval.binary .add (m:=s) a a b c.data (by
    simp [s,Bin.apply,write,show 25 ≠ ptr by omega,show 5 ≠ ptr by omega,dest,one])
  let u := write s 25 ((ptr+1 : Nat) : Int)
  have snd := Eval.store (m:=u) a (show Addr H W 15 from last.down (by omega)) c dy
    (by simp [u]) (by simp [u,s,write,show 15 ≠ ptr by omega,fy])
  let v := write u (ptr+1) y
  have inc' := Eval.binary .add (m:=v) a a b last.data (by
    simp [v,u,s,Bin.apply,write,show 25 ≠ ptr+1 by omega,
      show 5 ≠ ptr+1 by omega,show 5 ≠ ptr by omega,one] <;> omega)
  refine ⟨_,fst.seq (inc.seq (snd.seq inc')),?_,?_,by simp,?_⟩
  · simp [v,u,s,write,show ptr ≠ 25 by omega]
  · simp [v,write,show ptr+1 ≠ 25 by omega]
  · intro j u₁ u₂ u₃
    simp [v,u,s,write,u₁,u₂,u₃]

theorem movePair_eval (far : 25 < ptr) (last : Addr H W (ptr+2))
    (src : Addr H W i) (z : m 3 = 0) (packed : m i = pair x y) (dest : m 25 = ptr)
    (bits : 4*w+14 ≤ W) (hx : x.natAbs ≤ 2^w) (hy : y.natAbs ≤ 2^w) :
    ∃ t k, k ≤ 22*w+83 ∧ Eval H W (movePair i) m t k ∧
      t ptr = x ∧ t (ptr+1) = y ∧ t 25 = ↑(ptr+2 : Nat) ∧ t 3 = 0 ∧
      (∀ j, Kept j → j ≠ 25 → j ≠ ptr → j ≠ ptr+1 → t j = m j) := by
  have word : Data W (pair x y) :=
    Nat.le_trans (Kron.width_of_pow (pair_bound hx hy)) (by omega)
  have read := Eval.binary .add (m:=m) (show Addr H W 21 from last.down (by omega))
    src (show Addr H W 3 from last.down (by omega)) word (by simp only [Bin.apply,packed,z,Int.add_zero])
  let s := write m 21 (pair x y)
  obtain ⟨u,k,cap,unpack',a,b,zero,one,keep⟩ := decode_eval
    (show s 21 = pair x y from write_same ..) (last.down (by omega)) bits hx hy
  have ptr' : u 25 = ptr := by
    rw [keep 25 (Or.inr (Or.inr (by decide)))]
    simp [s,write,dest]
  obtain ⟨t,store,left,right,next,kept⟩ := putPair_eval far last ptr' one a b
    (Nat.le_trans (Kron.width_of_pow hx) (by omega)) (Nat.le_trans (Kron.width_of_pow hy) (by omega))
  refine ⟨t,1+(k+4),by omega,read.seq (unpack'.seq store),left,right,next,?_,?_⟩
  · rw [kept 3 (by decide) (by omega) (by omega),zero]
  · intro j hj ne p q
    rw [kept j ne p q,keep j hj]
    unfold Kept at hj
    exact write_other (by omega) _ _

end MSSC.RAM.Flow.Pack
