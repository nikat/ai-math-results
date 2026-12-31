import MSSC.CellSumTags

/-! Append signed reports to the collection tape. The first cell of the
source is computed from the raw buffer and group size. The end pointer
determines how many pairs to copy. -/
namespace MSSC.RAM.Flow.PayK
open Covering Covering.Join OrderK

variable {H W a b d N r : Nat} {m : Mem} {x y : Int} {xs ys : List Report}

private def setup : Cmd :=
  .seq (.op (.literal 2 0))
  (.seq (.op (.literal 3 1))
  (.seq (.op (.literal 12 2))
  (.seq (.op (.literal 10 12))
  (.seq (.op (.mul 10 10 30))
  (.seq (.op (.add 10 28 10))
        (.op (.sub 11 34 10)))))))

private theorem setup_eval (base : m 28 = d) (size : m 30 = N)
    (stop : m 34 = ↑(d+12*N+2*r : Nat)) (lo : 80 ≤ d+12*N)
    (last : Addr H W (d+12*N+2*r)) :
    ∃ t, Eval H W setup m t 7 ∧ t 2 = 0 ∧ t 3 = 1 ∧ t 12 = 2 ∧
      t 10 = ↑(d+12*N : Nat) ∧ t 11 = ↑(2*r : Nat) ∧
      (∀ j, j ≠ 2 → j ≠ 3 → j < 10 ∨ 12 < j → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 34) : Addr H W j := last.down (by omega)
  have ptr := reg 10 (by decide)
  let u := write m 2 0
  let v := write u 3 1
  let w := write v 12 2
  let l := write w 10 12
  let p := write l 10 (12*N : Nat)
  let q := write p 10 (d+12*N : Nat)
  have e₁ : Eval H W (.op (.literal 2 0)) m u 1 :=
    .op (.literal (reg 2 (by decide)) (reg 0 (by decide)).data)
  have e₂ : Eval H W (.op (.literal 3 1)) u v 1 :=
    .op (.literal (reg 3 (by decide)) (reg 1 (by decide)).data)
  have e₃ : Eval H W (.op (.literal 12 2)) v w 1 :=
    .op (.literal (reg 12 (by decide)) (reg 2 (by decide)).data)
  have e₄ : Eval H W (.op (.literal 10 12)) w l 1 :=
    .op (.literal ptr (reg 12 (by decide)).data)
  have e₅ := Eval.binary .mul (m:=l) ptr ptr (reg 30 (by decide))
    (last.down (j:=12*N) (by omega)).data (by simp [Bin.apply,l,w,v,u,write,size])
  have e₆ := Eval.binary .add (m:=p) ptr (reg 28 (by decide)) ptr
    (last.down (j:=d+12*N) (by omega)).data (by simp [Bin.apply,p,l,w,v,u,write,base])
  have e₇ := Eval.binary .sub (m:=q) (reg 11 (by decide)) (reg 34 (by decide)) ptr
    (last.down (j:=2*r) (by omega)).data (by simp [Bin.apply,q,p,l,w,v,u,write,stop] <;> omega)
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq e₇))))),?_,?_,?_,?_,write_same ..,?_⟩
  · simp [q,p,l,w,v,u,write]
  · simp [q,p,l,w,v,write]
  · simp [q,p,l,w,write]
  · simp [q,write]
  · intro j h₂ h₃ away
    simp [q,p,l,w,v,u,write,h₂,h₃,show j ≠ 10 by omega,show j ≠ 11 by omega,show j ≠ 12 by omega]

private def move : Cmd :=
  .seq (.op (.load 13 10))
  (.seq (.op (.store 55 13))
  (.seq (.op (.add 10 10 3))
        (.op (.add 55 55 3))))

private theorem move_eval (one : m 3 = 1) (src : m 10 = a) (dst : m 55 = b)
    (item : m a = x) (fit : Data W x) (lo : 80 ≤ b) (sep : b < a) (last : Addr H W (a+1)) :
    ∃ t, Eval H W move m t 4 ∧ t 10 = ↑(a+1 : Nat) ∧ t 55 = ↑(b+1 : Nat) ∧ t b = x ∧
      (∀ j, j ≠ 10 → j ≠ 13 → j ≠ 55 → j ≠ b → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 55) : Addr H W j := last.down (by omega)
  have oneReg := reg 3 (by decide)
  have read := reg 10 (by decide)
  have tmp := reg 13 (by decide)
  have out := reg 55 (by decide)
  let s := write m 13 x
  let u := write s b x
  let v := write u 10 (a+1 : Nat)
  have e₁ := Eval.load tmp read (last.down (by omega)) fit src item
  have e₂ := Eval.store (m:=s) out tmp (last.down (j:=b) (by omega)) fit
    (by simp [s,write,dst]) (write_same ..)
  have e₃ := Eval.binary .add (m:=u) read read oneReg last.data
    (by simp [Bin.apply,u,s,write,show 10 ≠ b by omega,show 3 ≠ b by omega,src,one])
  have e₄ := Eval.binary .add (m:=v) out out oneReg (last.down (j:=b+1) (by omega)).data
    (by simp [Bin.apply,v,u,s,write,show 55 ≠ b by omega,show 3 ≠ b by omega,dst,one])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq e₄)),?_,write_same ..,?_,?_⟩
  · simp [v,write]
  · simp [v,u,write,show b ≠ 55 by omega,show b ≠ 10 by omega]
  · intro j h₁ h₂ h₃ h₄
    simp [v,u,s,write,h₁,h₂,h₃,h₄]

private def step := Cmd.seq move (.seq move (.op (.sub 11 11 12)))

private theorem step_eval (one : m 3 = 1) (two : m 12 = 2)
    (src : m 10 = a) (dst : m 55 = b) (rem : m 11 = ↑(2*(r+1) : Nat))
    (fst : m a = x) (snd : m (a+1) = y) (dx : Data W x) (dy : Data W y)
    (lo : 80 ≤ b) (sep : b+2 ≤ a) (last : Addr H W (a+2*(r+1))) :
    ∃ t, Eval H W step m t 9 ∧ t 10 = ↑(a+2 : Nat) ∧ t 55 = ↑(b+2 : Nat) ∧
      t 11 = ↑(2*r : Nat) ∧ t b = x ∧ t (b+1) = y ∧
      (∀ j, j ≠ 10 → j ≠ 11 → j ≠ 13 → j ≠ 55 → j < b ∨ b+2 ≤ j → t j = m j) := by
  obtain ⟨u,e₁,read,out,l,first⟩ := move_eval one src dst fst dx lo (by omega) (last.down (by omega))
  obtain ⟨v,e₂,p,q,h,second⟩ := move_eval
    ((first _ (by decide) (by decide) (by decide) (by omega)).trans one) read out
    ((first _ (by omega) (by omega) (by omega) (by omega)).trans snd) dy
    (by omega) (by omega) (last.down (by omega))
  have keep (j : Nat) (h₁ : j ≠ 10) (h₂ : j ≠ 13) (h₃ : j ≠ 55) (away : j < b ∨ b+2 ≤ j) :=
    (second j h₁ h₂ h₃ (by omega)).trans (first _ h₁ h₂ h₃ (by omega))
  have ctr := last.down (j:=11) (by omega)
  have e₃ := Eval.binary .sub (m:=v) ctr ctr (last.down (j:=12) (by omega))
    (last.down (j:=2*r) (by omega)).data (by
      rw [Bin.apply,keep 11 (by decide) (by decide) (by decide) (by omega),
        keep 12 (by decide) (by decide) (by decide) (by omega),two,rem]
      simp <;> omega)
  refine ⟨_,e₁.seq (e₂.seq e₃),(write_other (by decide) _ _).trans p,
    (write_other (by decide) _ _).trans q,write_same ..,?_,?_,?_⟩
  · exact (write_other (by omega) _ _).trans
      ((second _ (by omega) (by omega) (by omega) (by omega)).trans l)
  · exact (write_other (by omega) _ _).trans h
  · intro j h₁ h₂ h₃ h₄ away
    exact (write_other h₂ _ _).trans (keep _ h₁ h₃ h₄ away)

private def loop := Cmd.loop 11 2 step

private theorem loop_eval (zero : m 2 = 0) (one : m 3 = 1) (two : m 12 = 2)
    (src : m 10 = a) (dst : m 55 = b) (rem : m 11 = ↑(2*xs.length : Nat))
    (tape : PairsTape m a xs) (fit : ∀ x ∈ xs, Data W x.1 ∧ Data W x.2)
    (lo : 80 ≤ b) (sep : b+2*xs.length ≤ a) (last : Addr H W (a+2*xs.length)) :
    ∃ t, Eval H W loop m t (11*xs.length+1) ∧ t 55 = ↑(b+2*xs.length : Nat) ∧
      PairsTape t b xs ∧
      (∀ j, j < 10 ∨ 13 < j → j ≠ 55 → j < b ∨ b+2*xs.length ≤ j → t j = m j) := by
  have ctr := last.down (j:=11) (by omega)
  induction xs generalizing a b m with
  | nil => exact ⟨m,.done ctr (by simp [rem]),by simpa using dst,trivial,fun _ _ _ _ => rfl⟩
  | cons z xs ih =>
    rw [List.length_cons] at rem sep last ⊢
    obtain ⟨x,y⟩ := z
    obtain ⟨fst,snd,tail⟩ := tape
    obtain ⟨dx,dy⟩ := fit _ List.mem_cons_self
    obtain ⟨u,ev,next,new,lower,left,right,keep⟩ := step_eval one two src dst rem fst snd dx dy
      lo (by omega) last
    have low (j : Nat) (hj : j = 2 ∨ j = 3 ∨ j = 12) :=
      keep j (by omega) (by omega) (by omega) (by omega) (by omega)
    have flag := (low _ (by decide)).trans zero
    have rest : PairsTape u (a+2) xs :=
      tail.congr (fun j hj _ => keep j (by omega) (by omega) (by omega) (by omega) (by omega))
    obtain ⟨t,run,stop,out,fr⟩ := ih flag ((low _ (by decide)).trans one)
      ((low _ (by decide)).trans two) next new lower rest (fun z hz => fit z (List.mem_cons_of_mem _ hz))
      (by omega) (by omega) (last.down (by omega))
    rw [show 11*(xs.length+1)+1 = 1+9+1+(11*xs.length+1) by omega]
    refine ⟨_,.again ctr (by rw [rem]; omega) ev (ctr.down (by decide)) (Int.le_of_eq flag) run,
      ?_,⟨?_,?_,out⟩,?_⟩
    · rw [stop,show b+2+2*xs.length = b+2*(xs.length+1) by omega]
    · exact (fr _ (by omega) (by omega) (by omega)).trans left
    · exact (fr _ (by omega) (by omega) (by omega)).trans right
    · intro j hj h₅₅ away
      exact (fr _ hj h₅₅ (by omega)).trans (keep _ (by omega) (by omega) (by omega) h₅₅ (by omega))

theorem pairs_append (left : PairsTape m b ys) (right : PairsTape m (b+2*ys.length) xs) :
    PairsTape m b (ys++xs) := by
  induction ys generalizing b with
  | nil => simpa using right
  | cons z ys ih =>
    obtain ⟨x,y⟩ := z
    obtain ⟨l,h,tail⟩ := left
    rw [List.length_cons,show b+2*(ys.length+1) = b+2+2*ys.length by omega] at right
    exact ⟨l,h,ih tail right⟩

def copy := Cmd.seq setup loop

def copySafe (j : Nat) := j ≠ 2 ∧ j ≠ 3 ∧ (j < 10 ∨ 13 < j) ∧ j ≠ 55

instance (j : Nat) : Decidable (copySafe j) := by unfold copySafe; infer_instance

theorem copy_eval (base : m 28 = d) (size : m 30 = N) (stop : m 34 = ↑(d+12*N+2*xs.length : Nat))
    (dst : m 55 = ↑(b+2*ys.length : Nat)) (src : PairsTape m (d+12*N) xs)
    (pre : PairsTape m b ys) (fit : ∀ x ∈ xs, Data W x.1 ∧ Data W x.2)
    (lo : 80 ≤ b) (sep : b+2*(ys.length+xs.length) ≤ d+12*N)
    (last : Addr H W (d+12*N+2*xs.length)) :
    ∃ t, Eval H W copy m t (11*xs.length+8) ∧ t 2 = 0 ∧ t 3 = 1 ∧
      t 55 = ↑(b+2*(ys.length+xs.length) : Nat) ∧ PairsTape t b (ys++xs) ∧
      (∀ j, copySafe j → j < b+2*ys.length ∨ b+2*(ys.length+xs.length) ≤ j → t j = m j) := by
  obtain ⟨u,init,zero,one,two,p,r,save⟩ := setup_eval base size stop (by omega) last
  have tape : PairsTape u (d+12*N) xs :=
    src.congr (fun j hj _ => save j (by omega) (by omega) (by omega))
  obtain ⟨t,run,finish,out,keep⟩ := loop_eval zero one two p
    ((save _ (by decide) (by decide) (by decide)).trans dst) r tape fit
    (by omega) (by omega) last
  rw [show b+2*ys.length+2*xs.length = b+2*(ys.length+xs.length) by omega] at finish keep
  have frame (j : Nat) (hj : copySafe j) (away : j < b+2*ys.length ∨ b+2*(ys.length+xs.length) ≤ j) :=
    (keep j hj.2.2.1 hj.2.2.2 away).trans (save j hj.1 hj.2.1 (by unfold copySafe at hj; omega))
  rw [show 11*xs.length+8 = 7+(11*xs.length+1) by omega]
  exact ⟨_,init.seq run,(keep _ (by decide) (by decide) (by omega)).trans zero,
    (keep _ (by decide) (by decide) (by omega)).trans one,finish,pairs_append
      (pre.congr (fun j hj top => frame j (by unfold copySafe; omega) (.inl top))) out,frame⟩

variable {n V g k : Nat} {D : MapSpec n} {u : Mask.Addr D.bits} {pos : 0 < V}
  {X Y Z : Table n} {ts js : List (Index n)}

theorem tagged_fit (perm : xs.Perm (taggedOutput D u pos X Y Z ts js k g)) (bits : n+2 ≤ W) :
    ∀ e ∈ xs, Data W e.1 ∧ Data W e.2 :=
  fun e he => groupRaw_fit D u X Y Z ts js g pos k bits e (perm.mem_iff.mp he)

theorem tagged_length (perm : xs.Perm (taggedOutput D u pos X Y Z ts js k g)) :
    xs.length = groupCount D u V X Y Z ts js g := by
  rw [perm.length_eq,taggedOutput,reports_length,sortedRows,pairCount_perm (arrange_perm _ _),
    pairCount_convert,groupRaw_count]

theorem allTags_fit {s : Tier.Plan n} (perm : xs.Perm (CellSumK.allTags s pos X Y Z k))
    (bits : n+2 ≤ W) : ∀ e ∈ xs, Data W e.1 ∧ Data W e.2 := by
  intro e he
  obtain ⟨_,_,hz⟩ := List.mem_flatMap.mp (perm.mem_iff.mp he)
  obtain ⟨_,_,hm⟩ := List.mem_flatMap.mp hz
  exact groupRaw_fit _ _ _ _ _ _ _ _ _ _ bits e hm

end MSSC.RAM.Flow.PayK
