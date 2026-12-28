import SerialTag32.LivePeak

/-! Convert a bound on selection prefixes into a bound on every
literal word in a period, including the test and padding. -/
namespace SerialTag32.Live
open Loop Space Control Packet

def Cross (B : Nat) (p : Routine) (k j j' : Nat) (bs bs' : Banks) : Prop :=
  Valid bs' ∧ ∃ n, Segment (budget k B) n (At p k j bs) (At p k j' bs')

theorem Cross.trans {B : Nat} {p : Routine} {k i j l : Nat} {a b c : Banks}
    (x : Cross B p k i j a b) (y : Cross B p k j l b c) :
    Cross B p k i l a c := by
  obtain ⟨_,m,h⟩ := x
  obtain ⟨hc,n,g⟩ := y
  exact ⟨hc, m+n, h.trans g⟩

theorem straight {B : Nat} (p : Routine) (k j : Nat) (ms : List Mask)
    (matchRows : ∀ i (hi : i < ms.length), row k (plan p) (j+i) = ⟨ms[i],false⟩)
    {bs : Banks} (h : Valid bs) (a : Peak B ms bs) :
    Cross B p k j (j+ms.length) bs (play ms bs) := by
  induction ms generalizing j bs with
  | nil => exact ⟨h,0,Segment.zero _ _⟩
  | cons m ms ih =>
    have eq : row k (plan p) j = ⟨m,false⟩ := matchRows 0 (by simp)
    have hgo : reports (row k (plan p) j) bs = false := by rw [eq]; rfl
    obtain ⟨n,_,pre⟩ := continue_packet k (plan p) j h hgo a.1 (by rw [eq];exact a.2.front)
    rw [eq] at pre
    have hv : Valid (pulse m bs) := valid_apply h m _ _
    have tail : ∀ i (hi : i < ms.length),
        row k (plan p) (j+1+i) = ⟨ms[i],false⟩ := by
      intro i hi
      rw [show j+1+i = j+(i+1) by omega]
      exact matchRows (i+1) (by simpa using hi)
    have first : Cross B p k j (j+1) bs (pulse m bs) := ⟨hv,n,pre⟩
    rw [List.length_cons, show j+(ms.length+1) = j+1+ms.length by omega]
    exact first.trans (ih (j+1) tail hv a.2)

theorem enter {B : Nat} (p : Routine) (k j : Nat) (len : p.body.length+2 ≤ 2^k)
    {bs : Banks} (hv : Valid bs) (a : Peak B p.body bs) :
    Cross B p k (2^k*j) (2^k*j+p.body.length) bs (play p.body bs) := by
  apply straight _ _ _ _ _ hv a
  intro i hi
  rw [at_row _ _ _ _ (by omega)]
  simp [plan, List.getElem?_eq_getElem hi, Nat.ne_of_lt hi,
    show i ≠ p.body.length+1 by omega]

theorem padding {B : Nat} (p : Routine) (k j i r : Nat)
    (start : p.body.length+2 ≤ i) (last : i+r ≤ 2^k)
    {bs : Banks} (valid : Valid bs) (a : dataSize bs ≤ B) :
    Cross B p k (2^k*j+i) (2^k*j+i+r) bs bs := by
  induction r with
  | zero => exact ⟨valid,0,Segment.zero _ _⟩
  | succ r ih =>
    have eq : row k (plan p) (2^k*j+i+r) = ⟨emptyMask,false⟩ := by
      rw [Nat.add_assoc,at_row _ _ _ _ (by omega)]
      simp [plan,show i+r ≠ p.body.length by omega,show i+r ≠ p.body.length+1 by omega,
        List.getElem?_eq_none (by omega : p.body.length ≤ i+r)]
    have hold : execute ⟨emptyMask,false⟩ bs = bs := by
      unfold execute parityOf
      simp only [(guard_reset bs).1, (guard_reset bs).2]
    obtain ⟨n,_,pre⟩ := continue_packet k (plan p) (2^k*j+i+r) valid (by rw [eq];rfl) a
      (by rw [eq,hold];exact a)
    rw [eq,hold] at pre
    exact (ih (by omega)).trans ⟨valid,n,pre⟩

theorem iterate {B : Nat} (p : Routine) (k j : Nat) (len : p.body.length+2 ≤ 2^k)
    {bs : Banks} (valid : Valid bs) (h : check p bs = false) (a : Peak B p.body bs) :
    Valid (next p bs) ∧ Forward (budget k (4*B)) (At p k (2^k*j) bs) (At p k (2^k*(j+1)) (next p bs)) := by
  let base := 2^k*j+p.body.length
  have out : dataSize (output p bs) ≤ 2*B :=
    Nat.le_trans (apply_size _ _ _ _) (Nat.mul_le_mul_left 2 a.back)
  have fin : dataSize (next p bs) ≤ 4*B :=
    Nat.le_trans (apply_size _ _ _ _) (by omega)
  obtain ⟨v,m,pre⟩ := enter p k j len valid (a.mono (show B ≤ 4*B by omega))
  have e : row k (plan p) base = ⟨p.probe,true⟩ := probe_row p k j len
  obtain ⟨a,ha,probe⟩ := continue_packet k (plan p) base v (by rw [e];exact h)
    (Nat.le_trans a.back (show B ≤ 4*B by omega)) (by rw [e];exact Nat.le_trans out (by omega))
  rw [e] at probe
  have vo : Valid (output p bs) := valid_apply v _ _ _
  have restore : row k (plan p) (base+1) = ⟨p.restore,false⟩ := by
    unfold base
    rw [Nat.add_assoc, at_row _ _ _ _ (by omega)]
    simp [plan]
  obtain ⟨b,_,endp⟩ := continue_packet k (plan p) (base+1) vo (by rw [restore];rfl)
    (Nat.le_trans out (show 2*B ≤ 4*B by omega)) (by rw [restore];exact fin)
  rw [restore] at endp
  have vn : Valid (next p bs) := valid_apply vo _ _ _
  obtain ⟨_,c,post⟩ := padding p k j (p.body.length+2) (2^k-(p.body.length+2))
    (by omega) (by omega) vn fin
  rw [show 2^k*j+(p.body.length+2)+(2^k-(p.body.length+2)) = 2^k*(j+1) by
        rw [Nat.mul_succ];omega, ← Nat.add_assoc] at post
  exact ⟨vn,m+a+b+c,by omega,((pre.trans probe).trans endp).trans post⟩


theorem terminal {B : Nat} (p : Routine) (k j : Nat) (len : p.body.length+2 ≤ 2^k)
    {bs : Banks} (valid : Valid bs) (h : check p bs = true) (a : Peak B p.body bs) :
    Forever (budget k (4*B)) (At p k (2^k*j) bs) := by
  have out : dataSize (output p bs) ≤ 2*B :=
    Nat.le_trans (apply_size _ _ _ _) (Nat.mul_le_mul_left 2 a.back)
  obtain ⟨v,m,pre⟩ := enter p k j len valid (a.mono (show B ≤ 4*B by omega))
  have e := probe_row p k j len
  exact pre.endAt (stop_packet k (plan p) _ v (by rw [e];exact h)
    (Nat.le_trans a.back (by omega)) (by rw [e];exact Nat.le_trans out (by omega)))

end SerialTag32.Live
