import MSSC.AxisLoop
import MSSC.AxisChoose
import MSSC.AxisData

/-! Load any of the three signed classes in the orientation needed
by the current axis. The runtime choice uses one of registers 37–39. -/
namespace MSSC.RAM.Flow.AxisK
open Covering

variable {n β k H W b r i d : Nat} {f g h : Table n} {m t : Mem}
  {j : Tint} {rev : Bool}

structure Ready (n β : Nat) (m : Mem) : Prop where
  zero : m 2 = 0
  one : m 3 = 1
  count : m 15 = ↑(2^n : Nat)
  step : m 10 = ↑(2^(β+5) : Nat)

def saved (i : Nat) := i < 4 ∨ 8 ≤ i ∧ i ≤ 10 ∨ 15 ≤ i

instance (i : Nat) : Decidable (saved i) := by unfold saved; infer_instance

def Frame (n d : Nat) (m t : Mem) :=
  ∀ i, saved i → i < d*2^n ∨ d*2^n+2^n ≤ i → t i = m i

def build (i : Nat) (rev : Bool) (d : Nat) := Cmd.seq (choose i rev d) loop

theorem build_eval (rev : Bool) (s : Scale.Scaled β k f g m) (hk : k ≤ β)
    (h : Ready n β m) (src : m i = j.val)
    (a : 37 ≤ i) (b : i ≤ 39) (lo : 132 ≤ d) (hi : d ≤ 134)
    (last : Addr H W (135*2^n)) (bits : n+β+12 ≤ W) :
    ∃ t l, l ≤ 11*2^n+17 ∧ Eval H W (build i rev d) m t l ∧
      (∀ p : Index n, t (d*2^n+p.val) =
        shiftedValue β (axis β f g k (minima n m) j rev) p) ∧ Frame n d m t := by
  obtain ⟨u,l,time,init,ptr,step,div,sgn,rem,out,cur,keep⟩ :=
    choose_eval j rev h.zero h.one h.count src a b hi last
  have low := Nat.mul_le_mul_right (2^n) lo
  have high := Nat.mul_le_mul_right (2^n) hi
  obtain ⟨t,ev,result,save⟩ := loop_eval (n:=n) (i:=0) (b:=d*2^n)
    (source:=fun l => m (pointer n j rev l))
    ptr step div sgn ((keep 2 (by decide)).trans h.zero) ((keep 3 (by decide)).trans h.one)
    ((keep 10 (by decide)).trans h.step) rem out (by simpa [offset] using cur)
    (by omega) low (last.down (by omega)) (fun _ => pointer_lt n j rev)
    (fun _ => pointer_next n j rev) (fun _ hl => (pointer_bounds n j rev hl).2)
    (fun l hl => keep _ (by have := pointer_lt n j rev hl; omega))
    (data s hk bits j rev)
  refine ⟨_,_,by omega,init.seq ev,?_,?_⟩
  · intro p
    have eq := (read_axis s hk j rev p).1
    rw [result _ (by omega) p.isLt,eq]
    rfl
  · intro i hi away
    unfold saved at hi
    exact (save i (by omega) away).trans (keep i hi)

theorem Frame.low (fr : Frame n d m t) (lo : 132 ≤ d)
    (hi : saved i) (le : i < 132*2^n) : t i = m i :=
  fr i hi (.inl (Nat.lt_of_lt_of_le le (Nat.mul_le_mul_right (2^n) lo)))

theorem Frame.ready (fr : Frame n d m t) (lo : 132 ≤ d) (h : Ready n β m) : Ready n β t := by
  have := Nat.two_pow_pos n
  exact ⟨(fr.low lo (by decide) (by omega)).trans h.zero,(fr.low lo (by decide) (by omega)).trans h.one,
    (fr.low lo (by decide) (by omega)).trans h.count,(fr.low lo (by decide) (by omega)).trans h.step⟩

theorem Frame.scaled (fr : Frame n d m t) (lo : 132 ≤ d) (s : Scale.Scaled β k f g m) :
    Scale.Scaled β k f g t ∧ minima n t = minima n m := by
  have := Nat.two_pow_pos n
  exact scaled_frame s (fun i hi => fr.low lo (by unfold saved; omega) (by omega))

end MSSC.RAM.Flow.AxisK
