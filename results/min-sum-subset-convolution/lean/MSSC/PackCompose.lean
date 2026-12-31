import MSSC.PackScanFold

/-! Store the result of one scan in a protected register for the
duration of another. A nested scan can access the current accumulator
without reevaluating its prefix. -/
namespace MSSC.Edition2
open RAM RAM.Flow

variable {I : Type} {S : Scope I} {v w u : I → Int} {T U : I → Nat}

def Ports.push (P : Ports S) (v : I → Int) : Ports (S.bind v) where
  r := P.r+1
  get := fun j => Option.elim j P.r P.get
  low := by
    intro j
    change Option S.Vars at j
    cases j with
    | none => exact Nat.lt_succ_self _
    | some j => exact Nat.lt_succ_of_lt (P.low j)

theorem Scan.next (first : Scan S v T) (second : Scan (S.bind v) w U) :
    Scan S w (fun x => T x+U x) := by
  intro P
  obtain ⟨i,hi,run⟩ := first P
  obtain ⟨j,hj,next⟩ := second (P.push v)
  change P.r+1 < j at hj
  refine ⟨max i j,by omega,?_⟩
  intro b hb
  obtain ⟨c,F,hF,ev⟩ := run b (by omega)
  obtain ⟨e,G,hG,eu⟩ := next b (by omega)
  let W := fun x => F x+G x+(b+2)
  refine ⟨.seq c (.seq e (.seq (.op (.literal P.r 0)) (.op (.add P.r P.r (P.r+1))))),
    W,(hF.add hG).add (Poly.const _ _),?_⟩
  intro x
  have lo : F x ≤ W x := by unfold W; omega
  have hi : G x ≤ W x := by unfold W; omega
  have ok := (eu x).1.mono hi
  refine ⟨ok,?_⟩
  intro m hm
  obtain ⟨a,l,le,work,keep,res⟩ := (ev x).2 m hm
  have src : Source (P.push v) b x a := by
    refine ⟨?_,(hm.kept keep).heap⟩
    intro j
    change Option S.Vars at j
    cases j with
    | none => exact res
    | some j => exact (hm.kept keep).regs j
  obtain ⟨s,r,ke,act,safe,value⟩ := (eu x).2 a src
  change s (P.r+1) = w x at value
  have reg : Addr (b+S.h x) (W x) (P.r+1) := reg_room (by unfold W; omega) (by omega)
  have dst := reg.down (Nat.le_succ _)
  have zero : Data (W x) 0 := (dst.down (Nat.zero_le _)).data
  let t := write s P.r 0
  have clear : Eval (b+S.h x) (W x) (.op (.literal P.r 0)) s t 1 :=
    .op (.literal dst zero)
  have eq : Bin.add.apply (t P.r) (t (P.r+1)) = w x := by simp [t,Bin.apply,write,value]
  have fit : Data (W x) (Bin.add.apply (t P.r) (t (P.r+1))) := by rw [eq]; exact ok
  have saved : Keep P.r b m t :=
    (keep.trans (safe.lower (Nat.le_succ _))).trans (Keep.save (Nat.le_refl _) (by omega) _)
  refine ⟨_,l+(r+(1+1)),?_,(work.mono (Nat.le_refl _) lo).seq
    ((act.mono (Nat.le_refl _) hi).seq (clear.seq (.op (.binary .add dst dst reg fit)))),
    saved.trans (Keep.save (Nat.le_refl _) (by omega) _),(write_same ..).trans eq⟩
  dsimp only [W]
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.le_trans (by omega : l+(r+(1+1)) ≤ (l+r)+2)
    (Nat.add_le_add (Nat.add_le_add
      (Nat.le_trans le (Nat.mul_le_mul_left _ (by omega)))
      (Nat.le_trans ke (Nat.mul_le_mul_left _ (by omega))))
      (Nat.le_trans (by omega : 2 ≤ b+2) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))))

theorem Scan.use (a : Scan S v T) (b : Read (S.bind v) w) : Scan S w T :=
  (a.next b.scan).mono (fun _ => Nat.le_refl _)

theorem Scan.pair (a : Scan S v T) (b : Scan S w T)
    (join : Read ((S.bind v).bind w) u) : Scan S u T :=
  (a.next ((b.bind v).use join)).reprice (Poly.const S.n 2) fun _ => by omega

theorem Scan.add (a : Scan S v T) (b : Read S w) :
    Scan S (fun x => v x+w x) T :=
  a.use ((Read.bound_arg S a.short).add (b.bind v))

end MSSC.Edition2
