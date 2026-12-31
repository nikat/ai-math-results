import MSSC.PackRebaseOp
import MSSC.PackStore

/-! Embed any verified command in a compiled loop. Logical address
zero starts above the caller's registers and both temporary cells. -/
namespace MSSC.Edition2.Rebase
open RAM RAM.Flow

def move (b : Nat) : Cmd → Cmd
  | .skip => .skip
  | .op o => atomic b o
  | .seq x y => .seq (move b x) (move b y)
  | .branch i j x y => .branch (b+i) (b+j) (move b x) (move b y)
  | .loop i j x => .loop (b+i) (b+j) (move b x)

theorem move_eval {b W H k : Nat} {c : Cmd} {m u t : Mem}
    (hb : 2 ≤ b) (h : Eval H W c m t k) (same : matchesAt b m u) :
    ∃ v l, l ≤ 6*k ∧ Eval (b+H) (widths W b) (move b c) u v l ∧
      protectedAt b u v ∧ matchesAt b t v := by
  induction h generalizing u with
  | skip m => exact ⟨_,0,Nat.zero_le _,.skip _,stay _ _,same⟩
  | op a => exact atomic_eval hb a same
  | seq _ _ left right =>
    obtain ⟨v,i,p,e,a,h⟩ := left same
    obtain ⟨t,j,q,f,c,g⟩ := right h
    exact ⟨_,i+j,by omega,e.seq f,a.trans c,g⟩
  | thenPos r pos _ back ok ih =>
    obtain ⟨v,i,p,e,a,h⟩ := ih same
    exact ⟨_,1+i+1,by omega,.thenPos (room r b) (by rwa [same]) e
      (room back b) (by rwa [h]),a,h⟩
  | elseNonpos r no _ ih =>
    obtain ⟨v,i,p,e,a,h⟩ := ih same
    exact ⟨_,1+i,by omega,.elseNonpos (room r b) (by rwa [same]) e,a,h⟩
  | done r no => exact ⟨_,1,by decide,.done (room r b) (by rwa [same]),stay _ _,same⟩
  | again r pos _ back ok _ left right =>
    obtain ⟨v,i,p,e,a,h⟩ := left same
    obtain ⟨t,j,q,f,c,g⟩ := right h
    exact ⟨_,1+i+1+j,by omega,.again (room r b) (by rwa [same]) e
      (room back b) (by rwa [h]) f,a.trans c,g⟩

theorem program {I : Type} {S : Scope I} {W T : I → Nat} {d : I → Mem}
    (c : Cmd) (small : Poly S.n W)
    (run : ∀ x, ∃ l, l ≤ T x ∧ Eval (S.h x) (W x) c (S.data x) (d x) l) :
    Write S d T := by
  intro P
  refine ⟨P.r+2,by omega,fun b hb =>
    ⟨move b c,fun x => widths (W x) b+6,
      ((small.add (.const _ _)).add (.const _ _)).add (.const _ _),?_⟩⟩
  intro x m hm
  obtain ⟨l,cost,ev⟩ := run x
  obtain ⟨v,k,time,exec,keep,endMem⟩ := move_eval (b:=b) (u:=m) (by omega) ev hm.heap
  refine ⟨_,k,?_,exec.mono (Nat.le_refl _) (Nat.le_add_right ..),
    fun i hi => keep i (by omega),endMem⟩
  dsimp
  rw [Nat.add_mul]
  omega

end MSSC.Edition2.Rebase
