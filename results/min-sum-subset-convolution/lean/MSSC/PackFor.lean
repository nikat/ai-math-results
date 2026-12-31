import MSSC.PackCounter

/-! A variable-length traversal. Each iteration may have a different
price. The body is one fixed command, even when the number of
iterations is exponential. -/
namespace MSSC.Edition2
open RAM RAM.Flow

variable {I : Type}

abbrev Cursor (k : I → Nat) := (x : I) × Fin (k x)

def Scope.within (S : Scope I) (k : I → Nat) (d : I → Nat → Mem) : Scope (Cursor k) :=
  (((S.pre Sigma.fst).update (fun i => d i.1 i.2.val))).bind (fun i => ↑i.2.val)

def charges (C : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => C i + 1 + charges C (i+1) k

def forCmd (r : Nat) (body : Cmd) : Cmd := .loop r (r+2) (.seq body (tick r))

variable {S : Scope I} {k : I → Nat} {d : I → Nat → Mem} {C : I → Nat → Nat}

def Ports.inner (P : Ports S) (k : I → Nat) (d : I → Nat → Mem) :
    Ports (S.within k d) where
  r := P.r+2
  get := fun v => Option.elim v (P.r+1) P.get
  low := by
    intro v
    change Option S.Vars at v
    cases v with
    | none => exact Nat.lt_succ_self _
    | some v => exact Nat.lt_of_lt_of_le (P.low v) (Nat.le_add_right ..)

theorem for_run {P : Ports S} {b : Nat} {body : Cmd} {W : Cursor k → Nat}
    (per : Transform (P.inner k d) b (fun a => d a.1 (a.2.val+1))
      (fun a => C a.1 a.2.val) body W)
    (x : I) (G : Nat) (big : ∀ j : Fin (k x), W ⟨x,j⟩ ≤ G)
    (room : P.r+2 < b) (bits : b+2 ≤ G) (fit : Data G (k x))
    (i z : Nat) (count : i+z = k x) (m : Mem)
    (vars : ∀ j, m (P.get j) = S.arg x j)
    (values : ∀ j, m (b+j) = d x i j)
    (left : m P.r = z) (index : m (P.r+1) = i) :
    ∃ t l, l ≤ (G+6)*charges (C x) i z + 1 ∧
      Eval (b+S.h x) G (forCmd P.r body) m t l ∧
      Change P.r b (d x (k x)) m t := by
  have top : Addr (b+S.h x) G (P.r+2) := reg_room bits room
  have low := top.down (show P.r ≤ P.r+2 by omega)
  induction z generalizing i m with
  | zero =>
    refine ⟨m,1,by simp [charges],.done low (by omega),fun _ _ => rfl,?_⟩
    simpa [count.symm] using values
  | succ z ih =>
    let j : Fin (k x) := ⟨i,by omega⟩
    have src : Source (P.inner k d) b ⟨x,j⟩ m := by
      refine ⟨?_,values⟩
      intro v
      change Option S.Vars at v
      cases v with
      | none => exact index
      | some v => exact vars v
    obtain ⟨a,l,le,run,ok⟩ := per ⟨x,j⟩ m src
    have step : Eval (b+S.h x) G body m a l :=
      run.mono (Nat.le_refl _) (big j)
    have hi (u : Nat) (hu : u < P.r+2) := ok.regs u hu
    have cur : a P.r = ↑(z+1 : Nat) := (hi _ (by omega)).trans left
    have idx : a (P.r+1) = i := (hi _ (by omega)).trans index
    obtain ⟨s,ev,sz,si,back,frame⟩ := tick_run top
      (show Data G (↑(i+z+1 : Nat)) by rw [show i+z+1 = k x by omega]; exact fit) cur idx
    have same (u : Nat) (hu : u < P.r) : s u = m u :=
      (frame u (.inl hu)).trans (hi u (by omega))
    have mem (u : Nat) : s (b+u) = d x (i+1) u :=
      (frame _ (.inr (by omega))).trans (ok.heap u)
    obtain ⟨t,r,hc,rest,done⟩ := ih (i+1) (by omega) s
      (fun w => (same _ (P.low w)).trans (vars w)) mem sz si
    refine ⟨t,1+(l+4)+1+r,?_,.again low (by omega) (step.seq ev) top (by omega) rest,
      fun u hu => (done.regs u hu).trans (same u hu),done.heap⟩
    have one : l ≤ G*(C x i+1) := Nat.le_trans le (Nat.mul_le_mul_right _ (big j))
    rw [charges,Nat.mul_add,Nat.add_mul G 6]
    omega

end MSSC.Edition2
