import MSSC.ExactScan
import MSSC.FlowStep

/-! A counted RAM scan of candidates 1 through N. Register 50 starts at
N, 51 is the current candidate, and 52 and 53 hold the winning index
and minimum. A worker returns a score in 54. A missing score is -1,
so zero remains admissible. A missing winner has index zero.

The worker may reuse registers 2 and 3 (restored after each call), the
comparison temporary 55, and any cells outside the chosen frame except
50 through 53. Its invocation bound includes its own memory accesses. -/
namespace MSSC.RAM.Flow.Exact
open MSSC.ExactFilter

def score : Option Nat → Int
  | none => -1
  | some x => x

def winner : Answer → Nat
  | none => 0
  | some (q,_) => q

def minimum (a : Answer) : Int := score (a.map Prod.snd)

def Frame (A : Nat → Prop) (m t : Mem) : Prop :=
  ∀ j, A j → j ≠ 2 → j ≠ 3 → j < 50 ∨ 55 < j → t j = m j

def Scorer (c : Cmd) (f : Nat → Option Nat) (N H W T : Nat)
    (A : Nat → Prop) (m : Mem) : Prop :=
  ∀ q : Nat, 0 < q → q ≤ N → ∀ u : Mem, u 2 = 0 → u 3 = 1 → u 51 = (q : Int) → Frame A m u →
    ∃ t l, l ≤ T ∧ Eval H W c u t l ∧ t 54 = score (f q) ∧ Data W (score (f q)) ∧
      (∀ j, 50 ≤ j → j ≤ 53 → t j = u j) ∧ Frame A m t

private def accept : Cmd :=
  .seq (.op (.add 52 51 2)) (.op (.add 53 54 2))

private def compare : Cmd :=
  .seq (.op (.sub 55 53 54)) (.branch 55 2 accept .skip)

private def valid : Cmd :=
  .seq (.op (.sub 55 2 53)) (.branch 55 2 accept compare)

private def choose : Cmd :=
  .seq (.op (.sub 55 2 54)) (.branch 55 2 .skip valid)

private def round (c : Cmd) : Cmd :=
  .seq (.op (.add 51 51 3))
  (.seq c
  (.seq (.op (.literal 2 0))
  (.seq (.op (.literal 3 1))
  (.seq (.op (.sub 50 50 3))
        choose))))

def scanCmd (c : Cmd) : Cmd :=
  .seq (.op (.literal 2 0))
  (.seq (.op (.literal 3 1))
  (.seq (.op (.literal 51 0))
  (.seq (.op (.literal 52 0))
  (.seq (.op (.literal 53 (-1)))
        (.loop 50 2 (round c))))))

variable {H W N T q x y p : Nat} {m u : Mem} {a : Answer} {A : Nat → Prop}
  {c : Cmd} {f : Nat → Option Nat}

private theorem abs_le_data {i j : Int} (fits : Data W j) (le : i.natAbs ≤ j.natAbs) :
    Data W i := by
  have addr : Addr (j.natAbs+1) W j.natAbs := ⟨Nat.le_refl _,fits⟩
  exact (addr.down le).width

private theorem nat_data (fits : Data W (N : Int)) (le : q ≤ N) : Data W (q : Int) :=
  abs_le_data fits (by simpa using le)

private theorem neg_data {i : Int} (fits : Data W i) : Data W (-i) :=
  abs_le_data fits (by simp)

private structure Best (W : Nat) (a : Answer) (u : Mem) : Prop where
  index : u 52 = winner a
  cost : u 53 = minimum a
  fits : Data W (minimum a)

private def Saved (u t : Mem) : Prop :=
  ∀ j, j ≠ 52 → j ≠ 53 → j ≠ 55 → t j = u j

private theorem Best.tmp (best : Best W a u) (i : Int) : Best W a (write u 55 i) :=
  ⟨by simp [write,best.index],by simp [write,best.cost],best.fits⟩

private theorem Saved.tmp {t : Mem} {i : Int} (h : Saved (write u 55 i) t) :
    Saved u t :=
  fun j a b d => (h j a b d).trans (write_other d _ _)

private theorem accept_eval (z : u 2 = 0) (num : u 51 = q) (val : u 54 = y)
    (reg : Addr H W 55) (qfit : Data W (q : Int)) (yfit : Data W (y : Int)) :
    ∃ t, Eval H W accept u t 2 ∧ Best W (some (q,y)) t ∧ Saved u t := by
  have r₂ : Addr H W 2 := reg.down (by decide)
  have r₅₁ : Addr H W 51 := reg.down (by decide)
  have r₅₂ : Addr H W 52 := reg.down (by decide)
  have r₅₃ : Addr H W 53 := reg.down (by decide)
  have r₅₄ : Addr H W 54 := reg.down (by decide)
  let v := write u 52 q
  have idx := Eval.binary .add (m:=u) r₅₂ r₅₁ r₂ qfit (by simp [Bin.apply,num,z])
  have store := Eval.binary .add (m:=v) r₅₃ r₅₄ r₂ yfit (by simp [Bin.apply,v,write,val,z])
  refine ⟨_,idx.seq store,⟨by simp [write,v,winner],write_same ..,yfit⟩,?_⟩
  intro j a b _
  simp [v,write,a,b]

private theorem compare_eval (z : u 2 = 0) (num : u 51 = q) (val : u 54 = y)
    (reg : Addr H W 55) (qfit : Data W (q : Int)) (yfit : Data W (y : Int))
    (best : Best W (some (p,x)) u) :
    ∃ t l, l ≤ 5 ∧ Eval H W compare u t l ∧
      Best W (update (some (p,x)) q (some y)) t ∧ Saved u t := by
  have r₂ : Addr H W 2 := reg.down (by decide)
  have r₅₃ : Addr H W 53 := reg.down (by decide)
  have r₅₄ : Addr H W 54 := reg.down (by decide)
  have old : u 53 = x := best.cost
  have xfit : Data W (x : Int) := best.fits
  have diff : Data W ((x:Int)-y) := by
    by_cases lt : y < x
    · exact abs_le_data xfit (by omega)
    · exact abs_le_data yfit (by omega)
  let v := write u 55 ((x:Int)-y)
  have test := Eval.binary .sub (m:=u) reg r₅₃ r₅₄ diff (by simp [Bin.apply,old,val])
  have sign : v 55 = (x:Int)-y := write_same ..
  by_cases lt : y < x
  · rw [update,ite_eq_left lt]
    obtain ⟨t,run,new,save⟩ := accept_eval (u:=v) (q:=q) (y:=y)
      (by simp [v,write,z]) (by simp [v,write,num]) (by simp [v,write,val]) reg qfit yfit
    have back : t 2 ≤ 0 := by rw [save 2 (by decide) (by decide) (by decide)]; simp [v,write,z]
    exact ⟨_,5,by decide,test.seq (.thenPos reg (by change 0 < v 55; omega) run r₂ back),
      new,save.tmp⟩
  · rw [update,ite_eq_right lt]
    exact ⟨_,2,by decide,test.seq (.elseNonpos reg (by change v 55 ≤ 0; omega) (.skip _)),
      best.tmp _,fun j _ _ ne => write_other ne _ _⟩

private theorem valid_eval (z : u 2 = 0) (num : u 51 = q) (val : u 54 = y)
    (reg : Addr H W 55) (qfit : Data W (q : Int)) (yfit : Data W (y : Int))
    (best : Best W a u) :
    ∃ t l, l ≤ 7 ∧ Eval H W valid u t l ∧ Best W (update a q (some y)) t ∧ Saved u t := by
  have r₂ : Addr H W 2 := reg.down (by decide)
  have r₅₃ : Addr H W 53 := reg.down (by decide)
  let v := write u 55 (-(minimum a))
  have test := Eval.binary .sub (m:=u) reg r₂ r₅₃ (neg_data best.fits)
    (by simp [Bin.apply,z,best.cost])
  have vz : v 2 = 0 := by simp [v,write,z]
  have vn : v 51 = q := by simp [v,write,num]
  have vy : v 54 = y := by simp [v,write,val]
  cases a with
  | none =>
    obtain ⟨t,run,new,save⟩ := accept_eval vz vn vy reg qfit yfit
    have back : t 2 ≤ 0 := Int.le_of_eq ((save 2 (by decide) (by decide) (by decide)).trans vz)
    have yes : 0 < v 55 := by simp [v,minimum,score]
    exact ⟨_,5,by decide,test.seq (.thenPos reg yes run r₂ back),new,save.tmp⟩
  | some a =>
    obtain ⟨p,x⟩ := a
    obtain ⟨t,l,cost,run,new,save⟩ := compare_eval vz vn vy reg qfit yfit (best.tmp _)
    have no : v 55 ≤ 0 := by simp [v,minimum,score]
    exact ⟨_,_,by omega,test.seq (.elseNonpos reg no run),new,save.tmp⟩

private theorem choose_eval {v : Option Nat} (z : u 2 = 0) (num : u 51 = q)
    (val : u 54 = score v) (reg : Addr H W 55) (qfit : Data W (q : Int))
    (fits : Data W (score v)) (best : Best W a u) :
    ∃ t l, l ≤ 9 ∧ Eval H W choose u t l ∧ Best W (update a q v) t ∧ Saved u t := by
  have r₂ : Addr H W 2 := reg.down (by decide)
  have r₅₄ : Addr H W 54 := reg.down (by decide)
  let b := write u 55 (-(score v))
  have test := Eval.binary .sub (m:=u) reg r₂ r₅₄ (neg_data fits)
    (by simp [Bin.apply,z,val])
  have bz : b 2 = 0 := by simp [b,write,z]
  cases v with
  | none =>
    have yes : 0 < b 55 := by simp [b,score]
    exact ⟨_,3,by decide,test.seq (.thenPos reg yes (.skip _) r₂ (Int.le_of_eq bz)),
      best.tmp _,fun j _ _ ne => write_other ne _ _⟩
  | some y =>
    have no : b 55 ≤ 0 := by simp [b,score]
    obtain ⟨t,l,cost,run,new,save⟩ := valid_eval (q:=q) (y:=y) bz
      (by simp [b,write,num]) (by simp [b,write,val,score]) reg qfit fits (best.tmp _)
    exact ⟨_,_,by omega,test.seq (.elseNonpos reg no run),new,save.tmp⟩

private structure Cursor (W : Nat) (f : Nat → Option Nat) (A : Nat → Prop)
    (m : Mem) (i r : Nat) (u : Mem) : Prop where
  zero : u 2 = 0
  one : u 3 = 1
  rest : u 50 = r
  idx : u 51 = i
  best : Best W (scan f i) u
  frame : Frame A m u

private theorem round_eval {i r : Nat} (worker : Scorer c f N H W T A m)
    (reg : Addr H W 55) (width : Data W (N : Int)) (sum : i+(r+1) = N)
    (cur : Cursor W f A m i (r+1) u) :
    ∃ t l, l ≤ T+13 ∧ Eval H W (round c) u t l ∧ Cursor W f A m (i+1) r t := by
  have r₂ : Addr H W 2 := reg.down (by decide)
  have r₃ : Addr H W 3 := reg.down (by decide)
  have r₅₀ : Addr H W 50 := reg.down (by decide)
  have r₅₁ : Addr H W 51 := reg.down (by decide)
  have qfit := nat_data width (q:=i+1) (by omega)
  let s := write u 51 (i+1 : Nat)
  have inc := Eval.binary .add (m:=u) r₅₁ r₅₁ r₃ qfit (by simp [Bin.apply,cur.idx,cur.one])
  have old : Frame A m s := fun j hj a b h =>
    (write_other (show j ≠ 51 by omega) _ _).trans (cur.frame j hj a b h)
  obtain ⟨v,l,cost,run,scoreVal,scoreFit,keep,frame⟩ := worker (i+1) (by omega) (by omega) s
    (by simp [s,write,cur.zero]) (by simp [s,write,cur.one]) (write_same ..) old
  let v₁ := write v 2 0
  let v₂ := write v₁ 3 1
  let v₃ := write v₂ 50 r
  have zero : Eval H W (.op (.literal 2 0)) v v₁ 1 :=
    .op (.literal r₂ (reg.down (j:=0) (by decide)).data)
  have one : Eval H W (.op (.literal 3 1)) v₁ v₂ 1 :=
    .op (.literal r₃ (reg.down (j:=1) (by decide)).data)
  have dec := Eval.binary .sub (m:=v₂) r₅₀ r₅₀ r₃ (nat_data width (q:=r) (by omega))
    (by simp [Bin.apply,v₂,v₁,write,keep 50 (by decide) (by decide),s,cur.rest])
  have retain (j : Nat) (a : 51 ≤ j) (b : j ≤ 53) : v₃ j = s j := by
    simp [v₃,v₂,v₁,write,show j ≠ 50 by omega,show j ≠ 3 by omega,show j ≠ 2 by omega,
      keep j (by omega) b]
  have prev : Best W (scan f i) v₃ := by
    refine ⟨?_,?_,cur.best.fits⟩
    · rw [retain 52 (by decide) (by decide)]
      simp [s,write,cur.best.index]
    · rw [retain 53 (by decide) (by decide)]
      simp [s,write,cur.best.cost]
  have z : v₃ 2 = 0 := by simp [v₃,v₂,v₁,write]
  have q : v₃ 51 = ↑(i+1 : Nat) := (retain 51 (by decide) (by decide)).trans (write_same ..)
  have y : v₃ 54 = score (f (i+1)) := by simp [v₃,v₂,v₁,write,scoreVal]
  obtain ⟨t,k,cap,select,new,save⟩ := choose_eval z q y reg qfit scoreFit prev
  refine ⟨_,_,?_,inc.seq (run.seq (zero.seq (one.seq (dec.seq select)))),?_,?_,?_,?_,new,?_⟩
  · omega
  · exact (save 2 (by decide) (by decide) (by decide)).trans z
  · rw [save 3 (by decide) (by decide) (by decide)]
    simp [v₃,v₂,write]
  · exact (save 50 (by decide) (by decide) (by decide)).trans (write_same ..)
  · exact (save 51 (by decide) (by decide) (by decide)).trans q
  · intro j hj a b h
    rw [save j (by omega) (by omega) (by omega)]
    simp [v₃,v₂,v₁,write,show j ≠ 50 by omega,a,b,frame j hj a b h]

private theorem sweep_eval {i r : Nat} (worker : Scorer c f N H W T A m)
    (reg : Addr H W 55) (width : Data W (N : Int)) (sum : i+r = N)
    (cur : Cursor W f A m i r u) :
    ∃ t l, l ≤ r*(T+15)+1 ∧ Eval H W (.loop 50 2 (round c)) u t l ∧
      Cursor W f A m N 0 t := by
  have r₂ : Addr H W 2 := reg.down (by decide)
  have r₅₀ : Addr H W 50 := reg.down (by decide)
  induction r generalizing i u with
  | zero =>
    rw [Nat.add_zero] at sum
    subst i
    exact ⟨_,1,by simp,.done r₅₀ (by rw [cur.rest]; decide),cur⟩
  | succ r ih =>
    obtain ⟨v,k,cap,step,next⟩ := round_eval worker reg width sum cur
    obtain ⟨t,l,cost,loop,out⟩ := ih (by omega) next
    refine ⟨_,_,?_,.again r₅₀ (by rw [cur.rest]; omega) step r₂ (Int.le_of_eq next.zero) loop,out⟩
    rw [Nat.succ_mul]
    omega

/-- Linear overhead for the entire scan, including initialization and
the final guard. The worker may choose its own scratch region. -/
theorem scan_eval (worker : Scorer c f N H W T A m)
    (reg : Addr H W 55) (width : Data W (N : Int)) (count : m 50 = N) :
    ∃ t l, l ≤ N*(T+15)+6 ∧ Eval H W (scanCmd c) m t l ∧
      t 52 = winner (scan f N) ∧ t 53 = minimum (scan f N) ∧
      Data W (minimum (scan f N)) ∧ Frame A m t ∧
      t 2 = 0 ∧ t 3 = 1 ∧ t 50 = 0 ∧ t 51 = N := by
  have r₂ : Addr H W 2 := reg.down (by decide)
  have r₃ : Addr H W 3 := reg.down (by decide)
  have r₅₁ : Addr H W 51 := reg.down (by decide)
  have r₅₂ : Addr H W 52 := reg.down (by decide)
  have r₅₃ : Addr H W 53 := reg.down (by decide)
  have d₀ := (reg.down (j:=0) (by decide)).data
  have d₁ := (reg.down (j:=1) (by decide)).data
  have negOne : Data W (-1) := neg_data d₁
  let s₁ := write m 2 0
  let s₂ := write s₁ 3 1
  let s₃ := write s₂ 51 0
  let s₄ := write s₃ 52 0
  let s₅ := write s₄ 53 (-1)
  have e₁ : Eval H W (.op (.literal 2 0)) m s₁ 1 := .op (.literal r₂ d₀)
  have e₂ : Eval H W (.op (.literal 3 1)) s₁ s₂ 1 := .op (.literal r₃ d₁)
  have e₃ : Eval H W (.op (.literal 51 0)) s₂ s₃ 1 := .op (.literal r₅₁ d₀)
  have e₄ : Eval H W (.op (.literal 52 0)) s₃ s₄ 1 := .op (.literal r₅₂ d₀)
  have e₅ : Eval H W (.op (.literal 53 (-1))) s₄ s₅ 1 := .op (.literal r₅₃ negOne)
  have start : Cursor W f A m 0 N s₅ := by
    refine ⟨?_,?_,?_,?_,⟨?_,write_same ..,negOne⟩,?_⟩
    · simp [s₅,s₄,s₃,s₂,s₁,write]
    · simp [s₅,s₄,s₃,s₂,write]
    · simp [s₅,s₄,s₃,s₂,s₁,write,count]
    · simp [s₅,s₄,s₃,write]
    · simp [s₅,s₄,write,scan,winner]
    · intro j _ a b h
      simp [s₅,s₄,s₃,s₂,s₁,write,a,b,show j ≠ 51 by omega,
        show j ≠ 52 by omega,show j ≠ 53 by omega]
  obtain ⟨t,l,cost,run,out⟩ := sweep_eval worker reg width (Nat.zero_add N) start
  exact ⟨_,_,by omega,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq run)))),
    out.best.index,out.best.cost,out.best.fits,out.frame,out.zero,out.one,
    by simpa using out.rest,out.idx⟩

/-- Any scored candidate guarantees a winner with no larger score. -/
theorem scan_eval_some {v : Nat} (worker : Scorer c f N H W T A m)
    (reg : Addr H W 55) (width : Data W (N : Int)) (count : m 50 = N)
    (pos : 0 < q) (le : q ≤ N) (ok : f q = some v) :
    ∃ t l p x, l ≤ N*(T+15)+6 ∧ Eval H W (scanCmd c) m t l ∧
      t 52 = ↑(p : Nat) ∧ t 53 = ↑(x : Nat) ∧
      (0 < p ∧ p ≤ N) ∧ f p = some x ∧ x ≤ v ∧ Data W (x : Int) ∧ Frame A m t := by
  obtain ⟨p,x,eq,bound⟩ := scan_le pos le ok
  obtain ⟨mem,val⟩ := scan_mem eq
  obtain ⟨t,l,cost,run,idx,win,fits,frame,_⟩ := scan_eval worker reg width count
  rw [eq] at idx win fits
  exact ⟨t,l,p,x,cost,run,idx,win,mem,val,bound,fits,frame⟩

end MSSC.RAM.Flow.Exact
