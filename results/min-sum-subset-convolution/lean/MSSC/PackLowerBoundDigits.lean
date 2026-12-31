import MSSC.PackContext
import MSSC.PackLowerBoundBits

/-! The bit length can be read even when the size parameter of
the scope is unavailable to the program. -/
namespace MSSC.Edition2
open RAM RAM.Flow RAM.Flow.Exact
namespace Significant

def cmd (r : Nat) : Cmd :=
  .seq (.op (.literal r 0)) (.seq (.op (.literal (r+2) 0))
    (.seq (.op (.literal (r+3) 1)) (.seq (.op (.literal (r+4) 2))
      (.loop (r+1) (r+2) (body r)))))

theorem eval {m : Mem} {n r H W b : Nat} (ready : Addr H W (r+4))
    (fit : bits n+2 ≤ W) (arg : m (r+1) = n) (room : r+4 < b) :
    ∃ t, Eval H W (cmd r) m t (4*bits n+5) ∧ t r = ↑(bits n) ∧ Keep r b m t := by
  let u := write m r 0
  let v := write u (r+2) 0
  let w := write v (r+3) 1
  let s := write w (r+4) 2
  have z : Data W 0 := (ready.down (j:=0) (by omega)).data
  have a : Eval H W (.op (.literal r 0)) m u 1 :=
    .op (.literal (ready.down (by omega)) z)
  have c : Eval H W (.op (.literal (r+2) 0)) u v 1 :=
    .op (.literal (ready.down (by omega)) z)
  have d : Eval H W (.op (.literal (r+3) 1)) v w 1 :=
    .op (.literal (ready.down (by omega)) (ready.down (j:=1) (by omega)).data)
  have e : Eval H W (.op (.literal (r+4) 2)) w s 1 :=
    .op (.literal ready (ready.down (j:=2) (by omega)).data)
  obtain ⟨t,loop,out,save⟩ := run (n:=n) (i:=0) (m:=s) ready (by omega)
    (by simp [s,w,v,u,write]) (by simp [s,w,v,u,write,arg])
    (by simp [s,w,v,write]) (by simp [s,w,write]) (write_same ..)
  refine ⟨t,?_,by simpa using out,?_⟩
  · rw [show 4*bits n+5 = 1+(1+(1+(1+(4*bits n+1)))) by omega]
    exact a.seq (c.seq (d.seq (e.seq loop)))
  · intro j hj
    rw [save _ (by omega) (by omega)]
    simp [s,w,v,u,write,show j ≠ r by omega,show j ≠ r+2 by omega,
      show j ≠ r+3 by omega,show j ≠ r+4 by omega]

end Significant

open Significant
variable {I : Type} {S : Scope I} {n : I → Nat}

theorem Reads.bits_poly (read : Reads S n) : Poly S.n (fun i => bits (n i)) :=
  read.short.le fun i => by
    change bits (n i) ≤ (n i).log2+2
    have := bits_le (n i)
    omega

theorem Reads.significant (read : Reads S n) : Reads S (fun i => bits (n i)) := by
  intro P
  obtain ⟨R,_,res⟩ := read (P.up 1)
  refine ⟨max R (P.r+5),by omega,?_⟩
  intro b hb
  obtain ⟨c,F,small,run⟩ := res b (by omega)
  let W := fun i => F i+4*bits (n i)+(b+7)
  refine ⟨.seq c (Significant.cmd P.r),W,
    (small.add ((Poly.const S.n 4).mul read.bits_poly)).add (Poly.const _ _),?_⟩
  intro i
  have cap : bits (n i)+2 ≤ W i := by unfold W; omega
  refine ⟨setup_nat_data cap,?_⟩
  intro m h
  obtain ⟨u,l,price,ev,save,out⟩ := (run i).2 m (h.up 1)
  have ready : Addr (b+S.h i) (W i) (P.r+4) := reg_room (by unfold W; omega) (by omega)
  obtain ⟨t,loop,last,keep⟩ := Significant.eval ready cap out (b:=b) (by omega)
  exact ⟨t,_,by unfold W; omega,
    (ev.mono (Nat.le_refl _) (show F i ≤ W i by unfold W; omega)).seq loop,
    (save.lower (Nat.le_succ _)).trans keep,last⟩

end MSSC.Edition2
