import MSSC.MomentExtract

/-! Turn a list of reports into sortable signed records in place. Each
record still occupies two words. No output tape proportional to the
number of trials or to the number of different addresses is required. -/
namespace MSSC.RAM.Flow.MomentK
open Covering Covering.Join CellSumK

variable {n H W a K r β k q : Nat} {m t : Mem} {v : Int} {D : MapSpec n} {u : Mask.Addr D.bits}
  {ρ : Roles} {F : Fin n → Bool} {f g h : Table n} {e : OrderK.Report} {ds : List OrderK.Report}

private def put : Cmd :=
  .seq (.op (.sub 12 21 10))
  (.seq (.op (.store 12 26))
  (.seq (.op (.add 12 12 3))
  (.seq (.op (.store 12 11)) (.op (.sub 25 25 3)))))

private theorem put_eval (one : m 3 = 1) (two : m 10 = 2) (ptr : m 21 = ↑(a+2 : Nat))
    (len : m 25 = ↑(r+1 : Nat)) (key : m 26 = K) (val : m 11 = v)
    (dk : Data W (K : Int)) (dv : Data W v) (lo : 80 ≤ a) (last : Addr H W (a+2))
    (count : Addr H W r) :
    ∃ t, Eval H W put m t 5 ∧ t 25 = r ∧ t a = K ∧ t (a+1) = v ∧
      (∀ j, j ≠ 12 → j ≠ 25 → j ≠ a → j ≠ a+1 → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 26) := last.down (j:=j) (by omega)
  have dst := reg 12 (by decide)
  have inc := reg 3 (by decide)
  have start := last.down (j:=a) (by omega)
  have next := last.down (j:=a+1) (by omega)
  let s₁ := write m 12 a
  let s₂ := write s₁ a K
  let s₃ := write s₂ 12 (a+1 : Nat)
  let s₄ := write s₃ (a+1) v
  have e₁ := Eval.binary .sub (m:=m) dst (reg 21 (by decide)) (reg 10 (by decide))
    start.data (by simp [Bin.apply,ptr,two])
  have e₂ := Eval.store (m:=s₁) dst (reg 26 (by decide)) start dk
    (write_same ..) (by simp [s₁,write,key])
  have e₃ := Eval.binary .add (m:=s₂) dst dst inc next.data
    (by simp [s₂,s₁,write,show 12 ≠ a by omega,show 3 ≠ a by omega,one,Bin.apply])
  have e₄ := Eval.store (m:=s₃) dst (reg 11 (by decide)) next dv
    (write_same ..) (by simp [s₃,s₂,s₁,write,show 11 ≠ a by omega,val])
  have e₅ := Eval.binary .sub (m:=s₄) (reg 25 (by decide)) (reg 25 (by decide)) inc count.data
    (by simp [s₄,s₃,s₂,s₁,write,show 25 ≠ a+1 by omega,show 25 ≠ a by omega,show 3 ≠ a+1 by omega,
      show 3 ≠ a by omega,one,len,Bin.apply])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq e₅))),write_same ..,?_,?_,?_⟩
  · simp [s₄,s₃,s₂,write,show a ≠ 25 by omega,show a ≠ 12 by omega]
  · simp [s₄,write,show a+1 ≠ 25 by omega]
  · intro j a b c d
    simp [s₄,s₃,s₂,s₁,write,a,b,c,d]

def entry (F : Fin n → Bool) (P : Payload n) (D : MapSpec n) (u : Mask.Addr D.bits)
    (e : OrderK.Report) : OrderK.Entry := (cellIndex (tagLabel F e),value P D u e)

def stream := Cmd.loop 25 2 (.seq extract put)

structure Header (n β k q : Nat) (f g h : Table n) (ρ : Roles) (F : Fin n → Bool)
    (D : MapSpec n) (u : Mask.Addr D.bits) (m : Mem) : Prop where
  prepared : AxisK.Prepared β k q f g h ρ m
  dim : m 0 = n
  zero : m 2 = 0
  one : m 3 = 1
  two : m 10 = 2
  field : m 4 = (mask F).val
  action : m 24 = (mask (D.D u)).val
  radix : m 28 = ↑(2^n : Nat)

local notation "P₀" => residualPayload (AxisK.X β k f g h ρ) (AxisK.Y β k f g h ρ) (AxisK.Z β k f g h ρ)

theorem Header.transfer (rd : Header n β k q f g h ρ F D u m)
    (same : ∀ j, safe j → j ≠ 25 → j < 135*2^n → t j = m j) :
    Header n β k q f g h ρ F D u t := by
  have pos := Nat.two_pow_pos n
  have low (j : Nat) (hj : j ≤ 4 ∨ j = 10 ∨ j = 24 ∨ j = 28) :=
    same j (by unfold safe; omega) (by omega) (by omega)
  exact ⟨rd.prepared.transfer (fun j hj => same j (by unfold safe; omega) (by omega) (by omega)),
    (low _ (by decide)).trans rd.dim,(low _ (by decide)).trans rd.zero,(low _ (by decide)).trans rd.one,
    (low _ (by decide)).trans rd.two,(low _ (by decide)).trans rd.field,
    (low _ (by decide)).trans rd.action,(low _ (by decide)).trans rd.radix⟩

theorem stream_eval (rd : Header n β k q f g h ρ F D u m) (hk : k ≤ β)
    (ptr : m 21 = a) (len : m 25 = ds.length)
    (tape : OrderK.PairsTape m a ds) (valid : ∀ e ∈ ds, CorrectTag n e)
    (lo : 135*2^n ≤ a) (last : Addr H W (a+2*ds.length)) (bits : 2*n+β+10 ≤ W) :
    ∃ t, Eval H W stream m t ((45*n+49)*ds.length+1) ∧
      OrderK.Tape t a (ds.map (entry F P₀ D u)) ∧ t 21 = ↑(a+2*ds.length : Nat) ∧ t 25 = 0 ∧
      (∀ j, safe j → j ≠ 25 → j < a ∨ a+2*ds.length ≤ j → t j = m j) := by
  have pos := Nat.two_pow_pos n
  induction ds generalizing a m with
  | nil => exact ⟨m,.done (last.down (by omega)) (by simp [len]),trivial,
      by simpa using ptr,by simpa using len,fun _ _ _ _ => rfl⟩
  | cons e ds ih =>
    obtain ⟨x,y⟩ := e
    obtain ⟨fst,snd,tail⟩ := tape
    rw [List.length_cons] at len last ⊢
    obtain ⟨s,ev,next,key,val,fit,keep⟩ := extract_eval (e:=(x,y)) rd.prepared hk rd.dim rd.zero
      rd.one rd.two rd.field ptr rd.action fst snd rd.radix (valid _ List.mem_cons_self)
      (by omega) (last.down (by omega)) (last.down (by omega)) bits
    have low (j : Nat) (hj : j = 3 ∨ j = 10 ∨ j = 25) := keep j (by unfold safe; omega)
    obtain ⟨t,go,count,out,data,save⟩ := put_eval ((low 3 (by decide)).trans rd.one)
      ((low 10 (by decide)).trans rd.two) next ((low 25 (by decide)).trans len) key val
      (ShiftK.fit (by omega) (Nat.le_of_lt (cellIndex_lt _))) fit (by omega)
      (last.down (by omega)) (last.down (by omega))
    have frame (j : Nat) (hj : safe j) (ne : j ≠ 25) (away : j < a ∨ a+2 ≤ j) : t j = m j :=
      (save j (by unfold safe at hj; omega) ne (by omega) (by omega)).trans (keep j hj)
    have rd' : Header n β k q f g h ρ F D u t :=
      rd.transfer (fun j hj ne hi => frame j hj ne (by omega))
    have tail' : OrderK.PairsTape t (a+2) ds :=
      tail.congr (fun j low _ => frame j (by unfold safe; omega) (by omega) (by omega))
    have ptr' := (save 21 (by decide) (by decide) (by omega) (by omega)).trans next
    obtain ⟨v,run,done,endPtr,z,back⟩ := ih rd' ptr' count tail'
      (fun e he => valid e (List.mem_cons_of_mem _ he)) (by omega) (last.down (by omega))
    rw [show (45*n+49)*(ds.length+1)+1 =
      1+(45*n+42+5)+1+((45*n+49)*ds.length+1) by rw [Nat.mul_succ]; omega]
    refine ⟨v,.again (last.down (by omega)) (by rw [len]; omega) (ev.seq go)
      (last.down (by omega)) (Int.le_of_eq rd'.zero) run,?_,by rw [endPtr]; omega,z,?_⟩
    · exact ⟨(back a (by unfold safe; omega) (by omega) (by omega)).trans out,
        (back (a+1) (by unfold safe; omega) (by omega) (by omega)).trans data,done⟩
    · intro j hj ne away
      exact (back j hj ne (by omega)).trans (frame j hj ne (by omega))

end MSSC.RAM.Flow.MomentK
