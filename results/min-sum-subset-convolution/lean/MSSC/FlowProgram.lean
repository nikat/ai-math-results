import MSSC.FlowPrimitive

/-! Structured code with literal registers and an explicit back jump.
The register for an unconditional jump must be nonpositive at that
point. Its value need not be preserved by the intermediate code. -/
namespace MSSC.RAM.Flow

inductive Cmd where
  | skip
  | op (inst : Op)
  | seq (x y : Cmd)
  | branch (i back : Nat) (pos nonpos : Cmd)
  | loop (i back : Nat) (body : Cmd)

def Cmd.size : Cmd → Nat
  | .skip => 0
  | .op _ => 1
  | .seq x y => x.size + y.size
  | .branch _ _ x y => 1 + x.size + 1 + y.size
  | .loop _ _ b => 1 + b.size + 1

def Cmd.emit : Cmd → Nat → Program
  | .skip,_ => []
  | .op inst,_ => [inst]
  | .seq x y,pc => x.emit pc ++ y.emit (pc+x.size)
  | .branch i back x y,pc =>
    let alt := pc+1+x.size+1
    (([.jumpLE i alt] ++ x.emit (pc+1)) ++ [.jumpLE back (alt+y.size)]) ++ y.emit alt
  | .loop i back b,pc =>
    ([.jumpLE i (pc+1+b.size+1)] ++ b.emit (pc+1)) ++ [.jumpLE back pc]

@[simp] theorem Cmd.length (x : Cmd) (pc : Nat) : (x.emit pc).length = x.size := by
  induction x generalizing pc <;> simp [emit,size, *] <;> omega

inductive Eval (H W : Nat) : Cmd → Mem → Mem → Nat → Prop where
  | skip (m) : Eval H W .skip m m 0
  | op {o m t} (action : Single H W o m t) : Eval H W (.op o) m t 1
  | seq {x y m t u k l} (first : Eval H W x m t k) (second : Eval H W y t u l) :
      Eval H W (.seq x y) m u (k+l)
  | thenPos {i back : Nat} {x y : Cmd} {m t : Mem} {k : Nat} (reg : Addr H W i) (yes : 0 < m i)
      (first : Eval H W x m t k) (ret : Addr H W back) (ok : t back ≤ 0) :
      Eval H W (.branch i back x y) m t (1+k+1)
  | elseNonpos {i back : Nat} {x y : Cmd} {m t : Mem} {k : Nat} (reg : Addr H W i) (no : m i ≤ 0)
      (second : Eval H W y m t k) : Eval H W (.branch i back x y) m t (1+k)
  | done {i back : Nat} {body : Cmd} {m : Mem} (reg : Addr H W i) (no : m i ≤ 0) :
      Eval H W (.loop i back body) m m 1
  | again {i back : Nat} {body : Cmd} {m t u : Mem} {k l : Nat} (reg : Addr H W i) (yes : 0 < m i)
      (first : Eval H W body m t k) (ret : Addr H W back) (ok : t back ≤ 0)
      (rest : Eval H W (.loop i back body) t u l) :
      Eval H W (.loop i back body) m u (1+k+1+l)

end MSSC.RAM.Flow
