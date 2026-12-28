import SerialTag32.Control

/-! A finite mask routine repeated by a single periodic physical clock.
A routine may terminate at its final test. Otherwise a recovery pulse
runs, and padding to a power of two is physically inert. -/
namespace SerialTag32
namespace Loop
open Packet Control

structure Routine where
  body : List Mask
  probe : Mask
  restore : Mask

def plan (p : Routine) : Plan := fun i =>
  if i = p.body.length then ⟨p.probe,true⟩
  else if i = p.body.length + 1 then ⟨p.restore,false⟩
  else ⟨p.body[i]?.getD emptyMask,false⟩

def check (p : Routine) (bs : Banks) : Bool :=
  selectedEnd p.probe false (play p.body bs)

def output (p : Routine) (bs : Banks) : Banks :=
  pulse p.probe (play p.body bs)

def next (p : Routine) (bs : Banks) := pulse p.restore (output p bs)

def seeds (p : Routine) (bs : Banks) : Nat → Banks
  | 0 => bs
  | n+1 => next p (seeds p bs n)

def At (p : Routine) (k j : Nat) (bs : Banks) : Word :=
  boundary k (plan p) j bs

def Cross (p : Routine) (k j j' : Nat) (bs bs' : Banks) : Prop :=
  Valid bs' ∧ ∃ n, Quiet n (At p k j bs) (At p k j' bs')

theorem Cross.trans {p : Routine} {k i j l : Nat} {a b c : Banks}
    (x : Cross p k i j a b) (y : Cross p k j l b c) :
    Cross p k i l a c := by
  obtain ⟨_,m,h⟩ := x
  obtain ⟨hc,n,g⟩ := y
  exact ⟨hc, m+n, h.trans g⟩

theorem straight (p : Routine) (k j : Nat) (ms : List Mask)
    (matchRows : ∀ i (hi : i < ms.length), row k (plan p) (j+i) = ⟨ms[i],false⟩)
    {bs : Banks} (h : Valid bs) :
    Cross p k j (j+ms.length) bs (play ms bs) := by
  induction ms generalizing j bs with
  | nil => exact ⟨h,0,Quiet.zero _⟩
  | cons m ms ih =>
    have eq : row k (plan p) j = ⟨m,false⟩ := matchRows 0 (by simp)
    have hgo : reports (row k (plan p) j) bs = false := by rw [eq]; rfl
    obtain ⟨n,_,pre⟩ := continue_packet k (plan p) j h hgo
    rw [eq] at pre
    have hv : Valid (pulse m bs) := valid_apply h m _ _
    have tail : ∀ i (hi : i < ms.length),
        row k (plan p) (j+1+i) = ⟨ms[i],false⟩ := by
      intro i hi
      rw [show j+1+i = j+(i+1) by omega]
      exact matchRows (i+1) (by simpa using hi)
    have first : Cross p k j (j+1) bs (pulse m bs) := ⟨hv,n,pre⟩
    rw [List.length_cons, show j+(ms.length+1) = j+1+ms.length by omega]
    exact first.trans (ih (j+1) tail hv)

theorem at_row (p : Routine) (k j i : Nat) (hi : i < 2^k) :
    row k (plan p) (2^k*j+i) = plan p i := by
  simp only [row, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

theorem enter (p : Routine) (k j : Nat) (len : p.body.length+2 ≤ 2^k)
    {bs : Banks} (hv : Valid bs) :
    Cross p k (2^k*j) (2^k*j+p.body.length) bs (play p.body bs) := by
  apply straight _ _ _ _ _ hv
  intro i hi
  rw [at_row _ _ _ _ (by omega)]
  simp [plan, List.getElem?_eq_getElem hi, Nat.ne_of_lt hi,
    show i ≠ p.body.length+1 by omega]

theorem probe_row (p : Routine) (k j : Nat) (len : p.body.length+2 ≤ 2^k) :
    row k (plan p) (2^k*j+p.body.length) = ⟨p.probe,true⟩ := by
  rw [at_row _ _ _ _ (by omega)]
  simp [plan]

theorem padding (p : Routine) (k j i r : Nat)
    (start : p.body.length+2 ≤ i) (last : i+r ≤ 2^k)
    {bs : Banks} (valid : Valid bs) :
    Cross p k (2^k*j+i) (2^k*j+i+r) bs bs := by
  induction r with
  | zero => exact ⟨valid,0,Quiet.zero _⟩
  | succ r ih =>
    have eq : row k (plan p) (2^k*j+i+r) = ⟨emptyMask,false⟩ := by
      rw [Nat.add_assoc,at_row _ _ _ _ (by omega)]
      simp [plan,show i+r ≠ p.body.length by omega,show i+r ≠ p.body.length+1 by omega,
        List.getElem?_eq_none (by omega : p.body.length ≤ i+r)]
    obtain ⟨n,_,pre⟩ := continue_packet k (plan p) (2^k*j+i+r) valid (by rw [eq];rfl)
    rw [eq] at pre
    have hold : execute ⟨emptyMask,false⟩ bs = bs := by
      unfold execute parityOf
      simp only [(guard_reset bs).1, (guard_reset bs).2]
    rw [hold] at pre
    exact (ih (by omega)).trans ⟨valid,n,pre⟩

theorem iterate (p : Routine) (k j : Nat) (len : p.body.length+2 ≤ 2^k)
    {bs : Banks} (valid : Valid bs) (h : check p bs = false) :
    Valid (next p bs) ∧ Progress (At p k (2^k*j) bs) (At p k (2^k*(j+1)) (next p bs)) := by
  let base := 2^k*j+p.body.length
  obtain ⟨v,m,pre⟩ := enter p k j len valid
  have e : row k (plan p) base = ⟨p.probe,true⟩ := probe_row p k j len
  obtain ⟨a,ha,probe⟩ := continue_packet k (plan p) base v (by rw [e];exact h)
  rw [e] at probe
  have vo : Valid (output p bs) := valid_apply v _ _ _
  have restore : row k (plan p) (base+1) = ⟨p.restore,false⟩ := by
    unfold base
    rw [Nat.add_assoc, at_row _ _ _ _ (by omega)]
    simp [plan]
  obtain ⟨b,_,endp⟩ := continue_packet k (plan p) (base+1) vo (by rw [restore];rfl)
  rw [restore] at endp
  have vn : Valid (next p bs) := valid_apply vo _ _ _
  obtain ⟨_,c,post⟩ := padding p k j (p.body.length+2) (2^k-(p.body.length+2))
    (by omega) (by omega) vn
  rw [show 2^k*j+(p.body.length+2)+(2^k-(p.body.length+2)) = 2^k*(j+1) by
        rw [Nat.mul_succ];omega, ← Nat.add_assoc] at post
  exact ⟨vn,m+a+b+c,by omega,((pre.trans probe).trans endp).trans post⟩

def initial (p : Routine) (k : Nat) (bs : Banks) : Word :=
  compile k (plan p) bs

theorem before (p : Routine) (k : Nat) (len : p.body.length+2 ≤ 2^k)
    {bs : Banks} (valid : Valid bs) (n : Nat)
    (ok : ∀ i < n, check p (seeds p bs i) = false) :
    Valid (seeds p bs n) ∧ ∃ t, n < t ∧
      Quiet t (initial p k bs) (At p k (2^k*n) (seeds p bs n)) := by
  induction n with
  | zero =>
    rw [Nat.mul_zero]
    refine ⟨valid, ?_⟩
    unfold At boundary atBit station
    rw [Nat.mul_zero,Nat.add_zero]
    exact SerialTag32.start _
  | succ n ih =>
    obtain ⟨v,t,ht,pre⟩ := ih (fun i hi => ok i (by omega))
    obtain ⟨w,r,hr,post⟩ := iterate p k n len v (ok n (by omega))
    exact ⟨w,t+r,by omega,pre.trans post⟩

theorem forever (p : Routine) (k : Nat) (len : p.body.length+2 ≤ 2^k)
    {bs : Banks} (valid : Valid bs)
    (ok : ∀ i, check p (seeds p bs i) = false) : Diverges (initial p k bs) := by
  intro i
  obtain ⟨_,n,h,pre⟩ := before p k len valid i (fun j _ => ok j)
  exact pre.before i h

theorem halt (p : Routine) (k : Nat) (len : p.body.length+2 ≤ 2^k)
    {bs : Banks} (valid : Valid bs) (n : Nat)
    (ok : ∀ i < n, check p (seeds p bs i) = false)
    (stop : check p (seeds p bs n) = true) :
    ∃ data t finalTime, Finished (initial p k bs) data t finalTime ∧
      ∀ d v, (d,v) ∈ output p (seeds p bs n) → unpack d data = v := by
  obtain ⟨hv,r,_,prior⟩ := before p k len valid n ok
  obtain ⟨v,m,pre⟩ := enter p k n len hv
  have he := probe_row p k n len
  obtain ⟨xs,⟨a,_,post⟩,result⟩ := stop_packet k (plan p) _ v (by rw [he];exact stop)
  rw [he] at result
  refine ⟨unmark xs,r+m+a,_,finish_at ((prior.trans pre).trans post),?_⟩
  intro d bits mem
  rw [result]
  exact unpack_mounted _ _ (fitsClock _ (valid_apply v p.probe _ _)) mem

end Loop
end SerialTag32
