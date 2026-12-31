import MSSC.ShiftTableCopy
import MSSC.ShiftSetup

/-! Build the table of all address masks from one compact generator
tape. Each output cell after the first is produced by a single XOR. -/
namespace MSSC.RAM.Flow.ShiftK
open Covering

variable {n H W a b : Nat} {m t : Mem} {ws xs : List Nat}

def tableLoop := Cmd.loop 25 2 (.seq prepare copyBlock)
def buildTable := Cmd.seq seed tableLoop

def tableCost (n k : Nat) := (15*n+14)*(2^k-1)+10*k+6

theorem tableCost_le (n k : Nat) : tableCost n k ≤ (15*n+24)*2^k := by
  have lt : k < 2^k := Nat.lt_two_pow_self
  rw [tableCost,Nat.mul_sub,Nat.mul_one,Nat.add_mul (15*n) 24,Nat.add_mul (15*n) 14]
  omega

def TableFrame (b N : Nat) (m t : Mem) :=
  ∀ j, QuotaK.retained j → j < b ∨ b+N ≤ j → t j = m j

private theorem twice_length (w : Nat) (ws xs : List Nat) :
    xs.length * 2^(w::ws).length = (expand xs w).length * 2^ws.length := by
  rw [List.length_cons,Nat.pow_succ,expand_length]
  ac_rfl

private theorem tableLoop_eval (dim : m 0 = n) (zero : m 2 = 0) (one : m 3 = 1)
    (two : m 10 = 2) (src : m 24 = a) (rem : m 25 = ws.length)
    (dst : m 28 = b) (size : m 26 = xs.length)
    (read : QuotaK.Tape m a ws) (cur : QuotaK.Tape m b xs)
    (small : ∀ w ∈ ws, w < 2^n) (fit : ∀ v ∈ xs, v < 2^n)
    (lo : 80 ≤ a) (sep : a+ws.length ≤ b)
    (far : Addr H W (b+xs.length*2^ws.length)) (bits : 2*n+7 ≤ W) :
    ∃ t l, l+(15*n+14)*xs.length =
        (15*n+14)*(xs.length*2^ws.length)+10*ws.length+1 ∧
      Eval H W tableLoop m t l ∧ QuotaK.Tape t b (ws.foldl expand xs) ∧
      t 26 = ↑(xs.length*2^ws.length : Nat) ∧ t 28 = b ∧
      TableFrame b (xs.length*2^ws.length) m t := by
  have reg := far.down (j:=25) (by omega)
  induction ws generalizing m a xs with
  | nil =>
    simp only [List.length_nil,Nat.pow_zero,Nat.mul_one,List.foldl_nil]
    exact ⟨m,1,by omega,.done reg (by rw [rem]; simp),cur,size,dst,fun _ _ _ => rfl⟩
  | cons w ws ih =>
    rw [twice_length] at far ⊢
    rw [List.length_cons] at rem sep ⊢
    have hw := small _ List.mem_cons_self
    have data : Data W (w : Int) :=
      Nat.le_trans (Kron.width_of_pow (m:=n) (by simpa using Nat.le_of_lt hw)) (by omega)
    have cap := Nat.le_mul_of_pos_right (expand xs w).length (Nat.two_pow_pos ws.length)
    have space := Nat.le_trans (Nat.le_of_eq (expand_length xs w).symm) cap
    obtain ⟨p,setup,shift,start,stop,count,next,len,num,frame⟩ :=
      prepare_eval one zero src rem dst size read.1 lo (by omega) (far.down (by omega)) data
    have z := (frame 2 (by decide) (by decide)).trans zero
    have o := (frame 3 (by decide) (by decide)).trans one
    have d := (frame 0 (by decide) (by decide)).trans dim
    have two' := (frame 10 (by decide) (by decide)).trans two
    have old : QuotaK.Tape p b xs :=
      QuotaK.tape_congr cur (fun j hj _ => frame j (by omega) (by omega))
    obtain ⟨u,copy,out,save⟩ := expand_eval d z o two' shift start stop count old hw fit
      bits (by omega) (far.down (by omega))
    have low (j : Nat) (hj : copyStable j) (h : j < 80) :=
      save j hj (.inl (by omega))
    have flag := (low 2 (by unfold copyStable; omega) (by decide)).trans z
    have base := (low 28 (by unfold copyStable; omega) (by decide)).trans
      ((frame 28 (by decide) (by decide)).trans dst)
    have keep : TableFrame b ((expand xs w).length*2^ws.length) m u := by
      intro j hj away
      unfold QuotaK.retained at hj
      exact (save j (by unfold copyStable; omega) (by omega)).trans (frame j (by omega) (by omega))
    have tail : QuotaK.Tape u (a+1) ws :=
      QuotaK.tape_congr read.2 (fun j hj top => keep j (by unfold QuotaK.retained; omega) (by omega))
    have total : u 26 = (expand xs w).length := by
      rw [expand_length,Nat.two_mul]
      exact (low 26 (by unfold copyStable; omega) (by decide)).trans num
    obtain ⟨t,l,price,run,values,result,ptr,hold⟩ :=
      ih ((low 0 (by unfold copyStable; omega) (by decide)).trans d) flag
        ((low 3 (by unfold copyStable; omega) (by decide)).trans o)
        ((low 10 (by unfold copyStable; omega) (by decide)).trans two')
        ((low 24 (by unfold copyStable; omega) (by decide)).trans next)
        ((low 25 (by unfold copyStable; omega) (by decide)).trans len) base total
        tail out (fun v hv => small v (List.mem_cons_of_mem _ hv)) (expand_lt fit hw)
        (by omega) (by omega) far
    refine ⟨_,_,?_,.again reg (by rw [rem]; omega) (setup.seq copy) (reg.down (by decide))
      (Int.le_of_eq flag) run,values,result,ptr,fun j hj away =>
        (hold j hj away).trans (keep j hj away)⟩
    rw [show (15*n+14)*(expand xs w).length =
        (15*n+14)*xs.length+(15*n+14)*xs.length by
      rw [expand_length,Nat.two_mul,Nat.mul_add]] at price
    omega

theorem buildTable_eval (dim : m 0 = n) (src : m 24 = a) (len : m 25 = ws.length)
    (dst : m 28 = b) (small : ∀ w ∈ ws, w < 2^n) (read : QuotaK.Tape m a ws)
    (lo : 80 ≤ a) (sep : a+ws.length ≤ b) (far : Addr H W (b+2^ws.length))
    (bits : 2*n+7 ≤ W) :
    ∃ t, Eval H W buildTable m t (tableCost n ws.length) ∧ QuotaK.Tape t b (table ws) ∧
      t 26 = ↑(2^ws.length : Nat) ∧ t 28 = b ∧ TableFrame b (2^ws.length) m t := by
  have pos := Nat.two_pow_pos ws.length
  obtain ⟨s,ev,z,o,two,num,v,fr⟩ := seed_eval src len dst lo sep (far.down (by omega))
  have keep (j : Nat) (hj : j < 2 ∨ j = 24 ∨ j = 25 ∨ j = 28) :=
    fr j (by omega) (by omega) (by omega) (by omega) (by omega)
  have input : QuotaK.Tape s a ws :=
    QuotaK.tape_congr read (fun j hj top => fr j (by omega) (by omega) (by omega)
      (by omega) (by omega))
  have first : QuotaK.Tape s b [0] := ⟨v,trivial⟩
  obtain ⟨t,l,time,run,out,sz,base,save⟩ :=
    tableLoop_eval (xs:=[0]) ((keep 0 (by decide)).trans dim) z o two
      ((keep 24 (by decide)).trans src) ((keep 25 (by decide)).trans len)
      ((keep 28 (by decide)).trans dst) num input first small (by simp [Nat.two_pow_pos])
      lo sep (by simpa using far) bits
  simp only [show ([0] : List Nat).length = 1 from rfl,Nat.one_mul,Nat.mul_one] at time sz save
  have cost : tableCost n ws.length = 5+l := by
    rw [tableCost,Nat.mul_sub,Nat.mul_one]
    have := Nat.le_mul_of_pos_right (15*n+14) pos
    omega
  rw [cost]
  refine ⟨_,ev.seq run,out,sz,base,?_⟩
  intro j hj away
  apply (save j hj away).trans
  unfold QuotaK.retained at hj
  exact fr j (by omega) (by omega) (by omega) (by omega) (by omega)

theorem basis_eval (D : MapSpec n) (dim : m 0 = n) (src : m 24 = a)
    (len : m 25 = D.bits) (dst : m 28 = b) (read : QuotaK.Tape m a (basis D))
    (lo : 80 ≤ a) (sep : a+D.bits ≤ b) (far : Addr H W (b+2^D.bits))
    (bits : 2*n+7 ≤ W) :
    ∃ t, Eval H W buildTable m t (tableCost n D.bits) ∧
      QuotaK.Tape t b ((addresses D.bits).map fun u => (mask (D.D u)).val) ∧
      t 26 = ↑(2^D.bits : Nat) ∧ t 28 = b ∧ TableFrame b (2^D.bits) m t := by
  have h := buildTable_eval dim src (by rw [basis_length]; exact len) dst (basis_lt D) read
    lo (by rwa [basis_length]) (by rwa [basis_length]) bits
  rw [basis_length,table_basis] at h
  exact h

end MSSC.RAM.Flow.ShiftK
