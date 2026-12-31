import MSSC.PackTest

/-! A scalar loop returns its final accumulator in the original
result register. The counter and temporary result are local to the
loop. -/
namespace MSSC.Edition2
open RAM RAM.Flow
variable {I : Type} {S : Scope I} {k : I → Nat} {d : I → Nat → Int}

def Scope.fold (S : Scope I) (k : I → Nat) (d : I → Nat → Int) : Scope (Cursor k) :=
  ((S.pre Sigma.fst).bind (fun i => ↑i.2.val)).bind (fun i => d i.1 i.2.val)

def Ports.fold (P : Ports S) (k : I → Nat) (d : I → Nat → Int) : Ports (S.fold k d) where
  r := P.r + 3
  get := fun j => Option.elim j P.r (fun i => Option.elim i (P.r+2) P.get)
  low := by
    intro j
    change Option (Option S.Vars) at j
    cases j with
    | none => exact Nat.lt_add_of_pos_right (by decide)
    | some u =>
      cases u with
      | none => exact Nat.lt_succ_self _
      | some u => exact Nat.lt_of_lt_of_le (P.low u) (Nat.le_add_right ..)

def copyResult (r : Nat) : Cmd :=
  .seq (.op (.literal r 0)) (.op (.add r r (r+3)))

def foldCmd (r : Nat) (body : Cmd) : Cmd :=
  forCmd (r+1) (.seq body (copyResult r))

theorem copy_eval {r H W : Nat} {m : Mem} (top : Addr H W (r+3))
    (fit : Data W (m (r+3))) :
    Eval H W (copyResult r) m (write m r (m (r+3))) 2 := by
  have reg := top.down (show r ≤ r+3 by omega)
  have zero : Data W 0 := (reg.down (show 0 ≤ r by omega)).data
  let a := write m r 0
  have one : Eval H W (.op (.literal r 0)) m a 1 := .op (.literal reg zero)
  have sum : Bin.add.apply (a r) (a (r+3)) = m (r+3) := by simp [a,write,Bin.apply]
  have same : write m r (m (r+3)) = write a r (m (r+3)) := by
    funext j
    by_cases h : j = r <;> simp [a,write,h]
  rw [same,← sum]
  exact one.seq (.op (.binary .add reg reg top (by rw [sum]; exact fit)))

theorem fold_run {P : Ports S} {b : Nat} {body : Cmd} {W : Cursor k → Nat}
    (per : Computes (P.fold k d) b (fun a => d a.1 (a.2.val+1)) body W)
    (x : I) (G : Nat) (big : ∀ j : Fin (k x), W ⟨x,j⟩ ≤ G)
    (room : P.r+3 < b) (bits : b+2 ≤ G) (fit : Data G (k x))
    (i z : Nat) (count : i+z = k x) (m : Mem) (src : Source P b x m)
    (acc : m P.r = d x i) (left : m (P.r+1) = z) (index : m (P.r+2) = i) :
    ∃ t l, l ≤ (G+8)*z + 1 ∧ Eval (b+S.h x) G (foldCmd P.r body) m t l ∧
      Keep P.r b m t ∧ t P.r = d x (k x) := by
  have top : Addr (b+S.h x) G (P.r+1+2) := reg_room bits room
  have low := top.down (show P.r+1 ≤ P.r+1+2 by omega)
  induction z generalizing i m with
  | zero =>
    exact ⟨m,1,by simp,.done low (by omega),fun _ _ => rfl,by rw [← count]; exact acc⟩
  | succ z ih =>
    let j : Fin (k x) := ⟨i,by omega⟩
    have input : Source (P.fold k d) b ⟨x,j⟩ m := by
      refine ⟨?_,src.heap⟩
      intro v
      change Option (Option S.Vars) at v
      cases v with
      | none => exact acc
      | some v =>
        cases v with
        | none => exact index
        | some v => exact src.regs v
    obtain ⟨a,l,le,run,keep,val⟩ := (per ⟨x,j⟩).2 m input
    have step : Eval (b+S.h x) G body m a l := run.mono (Nat.le_refl _) (big j)
    change a (P.r+3) = d x (i+1) at val
    change Keep (P.r+3) b m a at keep
    have out : Data G (a (P.r+3)) := by rw [val]; exact (per ⟨x,j⟩).1.mono (big j)
    let u := write a P.r (a (P.r+3))
    have hi (w : Nat) (lo : P.r < w) (lt : w < P.r+3) : u w = m w :=
      (write_other (Nat.ne_of_gt lo) a _).trans (keep w (.inl lt))

    have cur : u (P.r+1) = ↑(z+1 : Nat) := (hi _ (by omega) (by omega)).trans left
    have idx : u (P.r+1+1) = i := (hi _ (by omega) (by omega)).trans index
    obtain ⟨s,ev,sz,si,back,frame⟩ := tick_run top
      (show Data G (↑(i+z+1 : Nat)) by rw [show i+z+1 = k x by omega]; exact fit) cur idx
    have same : Keep P.r b m s := by
      intro w hw
      exact (frame w (by omega)).trans
        ((write_other (show w ≠ P.r by omega) _ _).trans (keep w (by omega)))
    have next : s P.r = d x (i+1) :=
      (frame _ (.inl (Nat.lt_succ_self _))).trans ((write_same ..).trans val)
    obtain ⟨t,r,hc,rest,done,final⟩ := ih (i+1) (by omega) s (src.kept same) next sz si
    have first := step.seq (copy_eval top out)
    refine ⟨t,1+(l+2+4)+1+r,?_,.again low (by omega) (first.seq ev) top (by omega) rest,
      same.trans done,final⟩
    have := big j
    rw [Nat.mul_succ]
    omega

end MSSC.Edition2
