import MSSC.WalkFlags
import MSSC.WalkDecode
import MSSC.WalkLimit

/-! Decrement before decoding so every counter is a valid code. -/
namespace MSSC.RAM.Flow.Walk

variable {n β k r H W : Nat} {f g : Table n} {m : Mem}

def visit : Cmd := .seq (.op (.sub 13 13 3)) (.seq decode mark)
def walk : Cmd := .loop 13 2 visit

theorem visit_eval (rd : Ready β k f g m) (hk : k ≤ β)
    (num : m 13 = ↑(r+1 : Nat)) (lt : r < 3^n) (flags : FlagsOk β k f g m (r+1))
    (high : 256*2^n ≤ H) (bits : 2*n+4*β+14 ≤ W) :
    ∃ t l, l ≤ 15*n+31 ∧ Eval H W visit m t l ∧ Ready β k f g t ∧
      t 13 = r ∧ FlagsOk β k f g t r := by
  have a : Addr H W 13 := (Refine.end_addr n high (W:=W) (by omega)).down
    (by unfold recordAddr; omega)
  have bd : 2*n+14 ≤ W := by omega
  let s := write m 13 r
  have dec := Eval.binary .sub (m:=m) a a (a.down (j:=3) (by decide))
    (triple_data bd r (Nat.le_of_lt lt)) (by simp [Bin.apply,num,rd.o])
  have next : Ready β k f g s := rd.frame
    (fun j hj => write_other (by have := hj.range; omega) _ _)
  obtain ⟨u,code,x,y,keep⟩ := decode_exact next.arrays.size next.z next.o
    (show s 13 = r from write_same ..) lt high bd
  have active : Ready β k f g u := next.frame
    (fun j hj => keep _ (by have := hj.range; omega))
  have same (j : Nat) (hj : 64 ≤ j) : u j = m j :=
    (keep j (by omega)).trans (write_other (by omega) _ _)
  obtain ⟨t,l,cost,hit,post⟩ := mark_eval active.toScaled hk (cut_valid n r)
    active.z active.o active.lf active.rg active.dest active.stride x y high (W:=W) (by omega)
  have upd : Marked β k f g u t r := fun j hj => post j (by omega)
  refine ⟨_,_,by omega,dec.seq (code.seq hit),active.frame upd.same,?_,
    upd.flags active.toScaled lt (flags.frame same)⟩
  rw [post 13 (by omega),ite_eq_right (by unfold recordAddr; omega),keep 13 (by omega)]
  rfl

theorem walk_eval (rd : Ready β k f g m) (hk : k ≤ β)
    (num : m 13 = r) (le : r ≤ 3^n) (flags : FlagsOk β k f g m r)
    (high : 256*2^n ≤ H) (bits : 2*n+4*β+14 ≤ W) :
    ∃ t l, l ≤ r*(15*n+33)+1 ∧ Eval H W walk m t l ∧ Refine.Counts W β k f g t := by
  have a : Addr H W 13 := (Refine.end_addr n high (W:=W) (by omega)).down
    (by unfold recordAddr; omega)
  induction r generalizing m with
  | zero =>
    exact ⟨_,1,by simp,.done a (by rw [num]; decide),flags.counts rd.toScaled (by omega)⟩
  | succ r ih =>
    obtain ⟨s,l,cost,ev,next,rem,ok⟩ := visit_eval rd hk num le flags high bits
    obtain ⟨t,j,cap,more,cnt⟩ := ih next rem (by omega) ok
    refine ⟨_,_,?_,.again a (by rw [num]; omega) ev (a.down (by decide))
      (by rw [next.z]; decide) more,cnt⟩
    rw [Nat.succ_mul]
    omega

end MSSC.RAM.Flow.Walk
