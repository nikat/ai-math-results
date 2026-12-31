import MSSC.PackScan

/-! Scalar scans with a uniform price bound per iteration. -/
namespace MSSC.Edition2
open RAM RAM.Flow
variable {I : Type} {S : Scope I} {k : I → Nat} {d : I → Nat → Int}
theorem scan_fold_run {T : I → Nat} {P : Ports S} {b : Nat} {body : Cmd} {W : Cursor k → Nat}
    (per : Evaluates (P.fold k d) b (fun a => d a.1 (a.2.val+1)) (fun a => T a.1) body W)
    (x : I) (G : Nat) (big : ∀ j : Fin (k x), W ⟨x,j⟩ ≤ G)
    (room : P.r+3 < b) (bits : b+2 ≤ G) (fit : Data G (k x))
    (i z : Nat) (count : i+z = k x) (m : Mem) (src : Source P b x m)
    (acc : m P.r = d x i) (left : m (P.r+1) = z) (index : m (P.r+2) = i) :
    ∃ t l, l ≤ (G+8)*((T x+1)*z) + 1 ∧ Eval (b+S.h x) G (foldCmd P.r body) m t l ∧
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
    have le1 : l ≤ G*(T x+1) := Nat.le_trans le (Nat.mul_le_mul_right _ (big j))
    rw [Nat.mul_succ (T x+1) z,Nat.mul_add,Nat.add_mul G 8 (T x+1)]
    omega

end MSSC.Edition2
