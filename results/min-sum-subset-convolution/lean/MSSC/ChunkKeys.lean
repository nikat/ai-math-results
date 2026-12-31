import MSSC.ChunkContract

/-! Visit structural keys in descending order, carrying the credit and
a multiset of unconsumed reports through each iteration. -/
namespace MSSC.RAM.Flow.ChunkK
open Covering Covering.Tier AxisK

variable {n β k q Q d H W r a y B price : Nat} {f g h : Table n} {m : Mem}
    {s : Plan n} {c : Cmd} {pos : 0 < Q}
    (C : Contract s β k q Q f g h pos H W d y a B price c)
    (u : Mask.Addr s.D.bits) {ys : List OrderK.Report}

def keys (c : Cmd) := Cmd.loop 43 2 c

theorem Contract.keys (rd : KeyK.KeyReady s u β k q Q f g h m d)
    (zero : m 2 = 0) (one : m 3 = 1) (key : m 43 = r) (small : r ≤ 2^n)
    (dst : m (d-1) = y) (far : Addr H W (KeyK.within s d))
    (inv : C.I m (PayK.keySlice s u β k q pos f g h r ++ ys)) :
    ∃ t l, l + C.credit t ≤ 12*KeyK.work s (digits n β q) u r +
        price*(PayK.keySlice s u β k q pos f g h r).length + C.credit m ∧
      Eval H W (ChunkK.keys c) m t l ∧ t 2 = 0 ∧ t 3 = 1 ∧ C.I t ys ∧
      PayK.KeyFrame s d a B m t := by
  have pow := Nat.two_pow_pos n
  have lo := C.low
  have sep := C.endAt
  have reg := far.down (j:=43) (by rw [KeyK.within_eq]; omega)
  have base := ShapeK.base_eq (s:=s) (d:=d)
  induction r generalizing m with
  | zero =>
    exact ⟨m,1,by simp [KeyK.work,PayK.keySlice],.done reg (by simp [key]),zero,one,
      inv,fun _ _ _ _ _ _ => rfl⟩
  | succ r ih =>
    rw [PayK.keySlice_more] at inv ⊢
    have rem := C.perm inv
      (List.perm_append_comm.append_right ys |>.trans (List.Perm.of_eq (List.append_assoc ..)))
    obtain ⟨v,l,time,ev,z,o,next,rest,fr⟩ :=
      C.step u rd zero one key (by omega) dst rem
    have saved : v (d-1) = y := (fr _ (by unfold KeyK.kept QuotaK.retained; omega)
      (by omega) (by omega) (by omega) (by omega)).trans dst
    obtain ⟨t,j,lim,run,z',o',done,last⟩ :=
      ih (PayK.KeyFrame.carry s u rd lo (by omega) fr) z o next (by omega) saved rest
    refine ⟨_,_,?_,.again reg (by rw [key]; omega) ev (reg.down (by decide))
      (Int.le_of_eq z) run,z',o',done,fun i hi ne nd off away =>
        (last i hi ne nd off away).trans (fr i hi ne nd off away)⟩
    rw [KeyK.work_more,List.length_append,Nat.mul_add price]
    omega

def address (c : Cmd) := Cmd.seq KeyK.start (keys c)

theorem Contract.address (rd : KeyK.KeyReady s u β k q Q f g h m d)
    (dst : m (d-1) = y) (far : Addr H W (KeyK.within s d))
    (inv : C.I m (PayK.batch s u β k q pos f g h ++ ys)) :
    ∃ t l, l + C.credit t ≤ 12*KeyK.price s (digits n β q) u +
        price*(PayK.batch s u β k q pos f g h).length + C.credit m ∧
      Eval H W (ChunkK.address c) m t l ∧ t 2 = 0 ∧ t 3 = 1 ∧ C.I t ys ∧
      PayK.KeyFrame s d a B m t := by
  have pow := Nat.two_pow_pos n
  have lo := C.low
  have sep := C.endAt
  have low : 135*2^n ≤ d := by omega
  have high := KeyK.within_eq (s:=s) (d:=d)
  obtain ⟨v,ev,z,one,rem,_,fr⟩ := KeyK.start_eval rd.fixed.ptr rd.prepared.head.y
    rd.prepared.head.x low (far.down (by omega))
  have frame : KeyK.Frame s d m v := by
    intro j hj ne _
    unfold KeyK.kept QuotaK.retained at hj
    exact fr j (by omega) (by omega) (by omega) (by omega) ne
  have initial : ShiftK.Frame s d m v := by
    intro j hj
    unfold ShiftK.stable KeyK.kept QuotaK.retained at hj
    exact fr j (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨input,credit⟩ := C.carry inv initial
  have cursor := (fr (d-1) (by omega) (by omega) (by omega) (by omega) (by omega)).trans dst
  obtain ⟨t,l,time,run,zero,unit,done,save⟩ :=
    C.keys u (KeyK.carry s u rd low frame) z one rem (Nat.le_refl _) cursor far (ys:=ys) input
  refine ⟨_,_,?_,ev.seq run,zero,unit,done,fun j hj ne nd off away =>
    (save j hj ne nd off away).trans (frame j hj nd away)⟩
  have eq : KeyK.price s (digits n β q) u = KeyK.work s (digits n β q) u (2^n)+6 := by
    rw [KeyK.price,KeyK.work,Plan.tallyAddressCost]
  change l + C.credit t ≤ 12*KeyK.work s (digits n β q) u (2^n) +
    price*(PayK.batch s u β k q pos f g h).length + C.credit v at time
  rw [eq]
  omega

end MSSC.RAM.Flow.ChunkK
