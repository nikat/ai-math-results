import MSSC.BundleCore

/-! Copy a compact input block, then place its eight header words in
the interval immediately preceding the report tape. -/
namespace MSSC.RAM.Flow.StageK

variable {H W a b q r x : Nat} {m : Mem} {xs ys : List Nat}

def copySafe (j : Nat) := j ≠ 11 ∧ j ≠ 24 ∧ j ≠ 25 ∧ j ≠ 28

instance (j : Nat) : Decidable (copySafe j) := by unfold copySafe; infer_instance

private def copyStep : Cmd :=
  .seq (.op (.load 11 24))
  (.seq (.op (.store 28 11))
  (.seq (.op (.add 24 24 3))
  (.seq (.op (.sub 25 25 3))
        (.op (.add 28 28 3)))))

private theorem copyStep_eval (one : m 3 = 1) (src : m 24 = a)
    (rem : m 25 = ↑(r+1 : Nat)) (dst : m 28 = b) (val : m a = x)
    (fit : Data W (x : Int)) (lo : 80 ≤ a) (sep : a+r+1 ≤ b) (far : Addr H W (b+1)) :
    ∃ t, Eval H W copyStep m t 5 ∧ t 24 = ↑(a+1 : Nat) ∧ t 25 = r ∧
      t 28 = ↑(b+1 : Nat) ∧ t b = x ∧ (∀ j, copySafe j → j ≠ b → t j = m j) := by
  have reg (j : Nat) (le : j ≤ 28) : Addr H W j := far.down (by omega)
  have unit := reg 3 (by decide)
  have tmp := reg 11 (by decide)
  have read := reg 24 (by decide)
  have len := reg 25 (by decide)
  have out := reg 28 (by decide)
  let u := write m 11 x
  let v := write u b x
  let w := write v 24 (a+1 : Nat)
  let s := write w 25 r
  have e₁ := Eval.load tmp read (far.down (by omega)) fit src val
  have e₂ := Eval.store (m:=u) out tmp (far.down (j:=b) (by omega)) fit
    (by simp [u,write,dst]) (write_same ..)
  have e₃ := Eval.binary .add (m:=v) read read unit (far.down (j:=a+1) (by omega)).data
    (by simp [Bin.apply,v,u,write,show 24 ≠ b by omega,show 3 ≠ b by omega,src,one])
  have e₄ := Eval.binary .sub (m:=w) len len unit (far.down (j:=r) (by omega)).data
    (by simp [Bin.apply,w,v,u,write,show 25 ≠ b by omega,show 3 ≠ b by omega,rem,one])
  have e₅ := Eval.binary .add (m:=s) out out unit far.data
    (by simp [Bin.apply,s,w,v,u,write,show 28 ≠ b by omega,show 3 ≠ b by omega,dst,one])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq e₅))),?_,?_,write_same ..,?_,?_⟩
  · simp [s,w,write]
  · simp [s,write]
  · simp [s,w,v,write,show b ≠ 24 by omega,show b ≠ 25 by omega,show b ≠ 28 by omega]
  · intro j hj away
    obtain ⟨a₁,a₂,a₃,a₄⟩ := hj
    simp [s,w,v,u,write,a₁,a₂,a₃,a₄,away]

def copy := Cmd.loop 25 2 copyStep

theorem copy_eval (zero : m 2 = 0) (one : m 3 = 1) (src : m 24 = a)
    (rem : m 25 = xs.length) (dst : m 28 = b) (read : QuotaK.Tape m a xs)
    (fit : ∀ v ∈ xs, Data W (v : Int)) (lo : 80 ≤ a) (sep : a+xs.length ≤ b)
    (far : Addr H W (b+xs.length)) :
    ∃ t, Eval H W copy m t (7*xs.length+1) ∧ t 24 = ↑(a+xs.length : Nat) ∧ t 25 = 0 ∧
      t 28 = ↑(b+xs.length : Nat) ∧ QuotaK.Tape t b xs ∧
      (∀ j, copySafe j → j < b ∨ b+xs.length ≤ j → t j = m j) := by
  have reg := far.down (j:=25) (by omega)
  induction xs generalizing m a b with
  | nil =>
    exact ⟨m,.done reg (by simp [rem]),src,by simpa using rem,dst,trivial,fun _ _ _ => rfl⟩
  | cons x xs ih =>
    rw [List.length_cons] at rem sep far ⊢
    obtain ⟨v,step,next,len,out,head,keep⟩ := copyStep_eval one src rem dst read.1
      (fit x List.mem_cons_self) lo (by omega) (far.down (by omega))
    have tail : QuotaK.Tape v (a+1) xs :=
      QuotaK.tape_congr read.2 (fun j hj top => keep j (by unfold copySafe; omega) (by omega))
    have flag := (keep 2 (by decide) (by omega)).trans zero
    obtain ⟨t,run,stop,empty,endptr,tape,save⟩ :=
      ih flag ((keep 3 (by decide) (by omega)).trans one) next len out tail
        (fun y hy => fit y (List.mem_cons_of_mem _ hy)) (by omega) (by omega) (far.down (by omega))
    rw [show 7*(xs.length+1)+1 = 1+5+1+(7*xs.length+1) by omega]
    refine ⟨_,.again reg (by rw [rem]; omega) step (reg.down (by decide))
      (Int.le_of_eq flag) run,?_,empty,?_,⟨?_,tape⟩,?_⟩
    · rw [stop,show a+1+xs.length = a+(xs.length+1) by omega]
    · rw [endptr,show b+1+xs.length = b+(xs.length+1) by omega]
    · exact (save _ (by unfold copySafe; omega) (by omega)).trans head
    · intro j hj away
      exact (save j hj (by omega)).trans (keep j hj (by omega))

private def header : Cmd := .seq (.op (.literal 25 8)) (.op (.sub 28 55 25))

private theorem header_eval (base : m 55 = q) (lo : 80 ≤ q) (far : Addr H W q) :
    ∃ t, Eval H W header m t 2 ∧ t 25 = 8 ∧ t 28 = ↑(q-8 : Nat) ∧
      (∀ j, j ≠ 25 → j ≠ 28 → t j = m j) := by
  have ctr := far.down (j:=25) (by omega)
  let u := write m 25 8
  have e₁ : Eval H W (.op (.literal 25 8)) m u 1 :=
    .op (.literal ctr (far.down (j:=8) (by omega)).data)
  have e₂ := Eval.binary .sub (m:=u) (far.down (j:=28) (by omega))
    (far.down (j:=55) (by omega)) ctr (far.down (j:=q-8) (by omega)).data
    (by simp [Bin.apply,u,write,base]; omega)
  refine ⟨_,e₁.seq e₂,?_,write_same ..,?_⟩
  · simp [u,write]
  · intro j h₁ h₂
    simp [u,write,h₁,h₂]

def copyBoth := Cmd.seq copy (.seq header copy)

theorem copyBoth_eval (zero : m 2 = 0) (one : m 3 = 1) (src : m 24 = a)
    (rem : m 25 = xs.length) (dst : m 28 = b) (base : m 55 = q)
    (read : QuotaK.Tape m a (xs++ys)) (len : ys.length = 8)
    (fit : ∀ v ∈ xs++ys, Data W (v : Int)) (lo : 80 ≤ a) (sep : a+xs.length+8 ≤ b)
    (room : b+xs.length ≤ q-8) (far : Addr H W q) :
    ∃ t, Eval H W copyBoth m t (7*xs.length+60) ∧
      QuotaK.Tape t b xs ∧ QuotaK.Tape t (q-8) ys ∧
      (∀ j, copySafe j → j < b ∨ b+xs.length ≤ j → j < q-8 ∨ q ≤ j → t j = m j) := by
  obtain ⟨left,right⟩ := (ShiftK.tape_append_iff xs ys).mp read
  obtain ⟨u,first,next,_,_,tape,save⟩ := copy_eval zero one src rem dst left
    (fun v hv => fit v (List.mem_append_left _ hv)) lo (by omega) (far.down (by omega))
  obtain ⟨v,move,num,ptr,frame⟩ :=
    header_eval ((save _ (by decide) (by omega)).trans base) (by omega) far
  have keep (j : Nat) (hj : copySafe j) (away : j < b ∨ b+xs.length ≤ j) :=
    (frame j hj.2.2.1 hj.2.2.2).trans (save j hj away)
  have tail : QuotaK.Tape v (a+xs.length) ys :=
    QuotaK.tape_congr right (fun j hj top => keep j (by unfold copySafe; omega) (by omega))
  obtain ⟨t,second,_,_,_,out,fr⟩ := copy_eval ((keep _ (by decide) (by omega)).trans zero)
    ((keep _ (by decide) (by omega)).trans one)
    ((frame _ (by decide) (by decide)).trans next) (by rw [len]; exact num) ptr tail
    (fun y hy => fit y (List.mem_append_right _ hy)) (by omega) (by omega) (far.down (by omega))
  rw [len] at second fr
  rw [show 7*xs.length+60 = (7*xs.length+1)+(2+(7*8+1)) by omega]
  refine ⟨_,first.seq (move.seq second),QuotaK.tape_congr tape ?_,out,?_⟩
  · intro j hj top
    exact (fr j (by unfold copySafe; omega) (by omega)).trans (frame j (by omega) (by omega))
  · intro j hj away off
    exact (fr j hj (by omega)).trans (keep j hj away)

end MSSC.RAM.Flow.StageK
