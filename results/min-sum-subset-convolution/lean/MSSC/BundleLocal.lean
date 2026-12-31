import MSSC.BundleAdjust

/-! After the shared dense computation, one local assembly program
prepares the split at the current pointer. Every call uses the same
report allowance. Only the actual reports are charged. -/
namespace MSSC.RAM.Flow.BundleK
open Covering Covering.Bundle ExactFilter ScoreK

variable {V H W T a d A B : Nat} {m t v : Mem} {R : Nat → Prop} {c : Cmd}

variable {n β k i j q L J b K x t₀ : Nat} {r : Roles} {f g h : Table n}
    (p : Part n) (ps : List (Part n))


def Assemble (β k : Nat) (f g h : Table n) (q i V B J H W : Nat)
    (R : Nat → Prop) (v : Mem) (x price : Nat) (c : Cmd) :=
  Addr H W x ∧
  ∀ m, Anchor (fixed R) v m → m 2 = 0 → m 3 = 1 → m 46 = V → m 49 = x →
    ∃ t l a b ls, l ≤ price ∧ Eval H W c m t l ∧
      PayK.Ready p.plan p.field p.opened p.maps β k q f g h i V J H W b a x B t ls ∧
      80 ≤ b ∧ (∀ j, fixed R j → Exact.stable (familyRegion p.plan b x J) j) ∧
      (∀ j, held R j → t j = m j)

def trueJob (β k : Nat) (f g h : Table n) (q i V x price : Nat) : Job :=
  ⟨x,count V (p.genuine β k f g h),(p.genuine β k f g h).cap,
    price+p.trialTime β k f g h i V (AxisK.digits n β q)⟩

theorem true_runs {price : Nat} (whole : p.plan.Whole p.field)
    (hk : k ≤ β) (pos : 0 < V) (fits : V ≤ 2^q)
    (bits : AxisK.digits n β q+4 ≤ W) (width : 2*n+2*(p.maps i).bits+7 ≤ W)
    (le : p.hits β k f g h i V ≤ B)
    (build : Assemble p β k f g h q i V B J H W R v x price c) :
    Runs (.seq c adjust) V H W R v (trueJob p β k f g h q i V x price) := by
  refine ⟨build.1,?_⟩
  intro m anchor z o mod root
  obtain ⟨u,l,a,b,ls,time,ev,rd,low,need,fr⟩ := build.2 m anchor z o mod root
  obtain ⟨t,r,bound,run,zero,one,out,cap,save⟩ :=
    adjust_eval p whole hk pos fits bits width le rd low need
  exact ⟨_,_,Nat.add_le_add time bound,ev.seq run,zero,one,out,cap,
    fun j hj => (save j hj).trans (fr j hj)⟩

variable {root price : Part n → Nat}

def allowance (ps : List (Part n)) (price : Part n → Nat) (i d t B : Nat) :=
  (ps.map price).sum + 3*scanCosts ps i d + (95*n+40*t+126)*(keyCount ps+B+ps.length) +
    7*ps.length + 9

theorem true_reader
    (uniform : Uniform ps r K) (hk : k ≤ β) (pos : 0 < V) (fits : V ≤ 2^q)
    (bits : AxisK.digits n β q+4 ≤ W) (width : 2*n+2*t₀+L+7 ≤ W)
    (len : ps.length ≤ 2^L) (small : ∀ p ∈ ps, (p.maps i).bits ≤ t₀)
    (le : count V (pool β k f g h ps i) ≤ B)
    (table : Directory R v H W d (ps.map root))
    (build : ∀ p ∈ ps, ∃ I, Assemble p β k f g h q i V B I H W R v (root p) (price p) c)
    (budget : allowance ps price i (AxisK.digits n β q) t₀ B ≤ T) :
    Reader (scanJobs (.seq c adjust)) true (genuine β k f g h ps r K) V H W T R v := by
  let jobs := fun p => trueJob p β k f g h q i V (root p) (price p)
  have cap : (genuine β k f g h ps r K).cap ≤ 2^(2*n+L) := by
    rw [Nat.pow_add]
    exact Nat.le_trans (genuine_cap β k f g h uniform) (Nat.mul_le_mul_left _ len)
  rw [count_pool] at le
  refine scan_reader (xs:=ps.map jobs) (d:=d) true ?_ ?_ ?_
    (ShiftK.fit (by omega) cap) ?_ ?_ ?_
  · rw [List.map_map]
    exact table
  · intro e he
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp he
    have h₁ := small y hy
    obtain ⟨_,make⟩ := build y hy
    exact true_runs y (uniform _ hy).2.1 hk pos fits bits (by omega)
      (part_hits_le y β k f g h ps le hy) make
  · simp only [genuine,Joint.genuine,List.length_map]
    apply Joint.capacity
    intro x hx
    obtain ⟨y,hy,mem⟩ := List.mem_flatMap.mp hx
    rw [←(uniform y hy).2.2]
    exact y.plan.active_size y.field y.opened y.maps (uniform _ hy).2.1 x mem
  · rw [sumCount,List.map_map,count_genuine β k f g h ps V uniform]
    rfl
  · rw [sumCap,List.map_map,cap_genuine β k f g h ps uniform]
    rfl
  · have aux (ys : List (Part n)) :
        sumTime (ys.map jobs) = (ys.map price).sum + trialTime β k f g h ys i V (AxisK.digits n β q) := by
      unfold sumTime trialTime
      induction ys with
      | nil => simp
      | cons y ys ih =>
        simp only [List.map_cons,List.sum_cons] at *
        unfold jobs trueJob at *
        dsimp only at *
        omega
    rw [aux,List.length_map]
    have priceBound := trialTime_le β k f g h ps (AxisK.digits n β q) small le
    unfold allowance at budget
    omega

end MSSC.RAM.Flow.BundleK
