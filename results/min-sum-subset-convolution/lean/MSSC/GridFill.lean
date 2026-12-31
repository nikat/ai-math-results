import MSSC.GridLine
import MSSC.GridOuter

/-! The nested loop writes the Cartesian product in row-major order.
Empty factors and repeated offsets are permitted. -/
namespace MSSC.RAM.Flow.GridK
open Kron HistK SweepK

variable {p q n H W a b z h L w y x u v r k s d V : Nat} {m t : Mem}
    {xs ys : List (Nat × Nat)} {P : Nat × Nat → Nat × Nat → Point p n}
    {e f : Nat × Nat}

def fill := Cmd.loop 12 2 (.seq outer line)

theorem fill_eval (zero : m 2 = 0) (one : m 3 = 1)
    (ptr : m 11 = a) (rem : m 12 = xs.length)
    (inner : m 13 = b) (count : m 14 = ys.length) (out : m 15 = z)
    (la : 80 ≤ a) (lb : 80 ≤ b)
    (sa : a+2*xs.length ≤ z) (sb : b+2*ys.length ≤ z)
    (far : Addr H W (z+3*(xs.length*ys.length)))
    (left : QuotaK.Tape m a (pairs xs)) (right : QuotaK.Tape m b (pairs ys))
    (fit : ∀ e ∈ xs, Data W (e.1 : Int) ∧ Data W (e.2 : Int))
    (rd : ∀ e ∈ xs, ∀ f ∈ ys, Valid W z m P e f) :
    ∃ t, Eval H W fill m t (16*(xs.length*ys.length)+10*xs.length+1) ∧
      HistK.Stream t z (points P xs ys) ∧
      (∀ l, (l < 11 ∨ 21 < l) → (l < z ∨ z+3*(xs.length*ys.length) ≤ l) → t l = m l) := by
  have reg := far.down (j:=12) (by omega)
  induction xs generalizing m z a with
  | nil =>
    simp only [List.length_nil,Nat.zero_mul,Nat.mul_zero,Nat.add_zero,Nat.zero_add]
    exact ⟨m,.done reg (by simp [rem]),trivial,fun _ _ _ => rfl⟩
  | cons e xs ih =>
    rw [List.length_cons] at rem sa far ⊢
    simp only [Nat.succ_mul xs.length ys.length] at far ⊢
    change QuotaK.Tape m a (e.1::e.2::pairs xs) at left
    obtain ⟨row,data⟩ := fit _ List.mem_cons_self
    obtain ⟨v,ev,next,len,first,second,cur,total,keep⟩ :=
      outer_eval ptr rem inner count zero one left.1 left.2.1 la (far.down (by omega))
        (far.down (by omega)) row data (far.down (by omega)).data
    have fixed (j : Nat) (hj : j < 11 ∨ (13 ≤ j ∧ j ≤ 15) ∨ 19 < j) :=
      keep j (by omega) (by omega) (by omega)
    have still (j : Nat) (hj : 80 ≤ j) (_ : j < z) := fixed j (by omega)
    have tape : QuotaK.Tape v b (pairs ys) :=
      QuotaK.tape_congr right (fun j hj _ => fixed j (by omega))
    obtain ⟨s,run,dst,stream,fr⟩ := line_eval
      ((fixed 2 (by decide)).trans zero) ((fixed 3 (by decide)).trans one) cur total first
      second ((fixed 15 (by decide)).trans out) lb sb (far.down (by omega)) tape
      (fun f hf => (rd e List.mem_cons_self f hf).change (Nat.le_refl _) still)
    have lo (j : Nat) (hj : j ≤ 14) :=
      fr j (by omega) (by omega) (.inl (by omega))
    have same (j : Nat) (hj : 80 ≤ j) (ht : j < z) :=
      (fr j (by omega) (by omega) (.inl ht)).trans (fixed j (by omega))
    have left' : QuotaK.Tape s (a+2) (pairs xs) := by
      apply QuotaK.tape_congr left.2.2
      intro j hj hr
      rw [pairs_length] at hr
      exact same j (by omega) (by omega)
    have right' : QuotaK.Tape s b (pairs ys) := by
      apply QuotaK.tape_congr right
      intro j hj hr
      rw [pairs_length] at hr
      exact same j (by omega) (by omega)
    have flag := (lo 2 (by decide)).trans ((fixed 2 (by decide)).trans zero)
    obtain ⟨t,go,rest,save⟩ := ih flag ((lo 3 (by decide)).trans ((fixed 3 (by decide)).trans one))
      ((lo 11 (by decide)).trans next) ((lo 12 (by decide)).trans len)
      ((lo 13 (by decide)).trans ((fixed 13 (by decide)).trans inner))
      ((lo 14 (by decide)).trans ((fixed 14 (by decide)).trans count)) dst (by omega)
      (by omega) (by omega) (far.down (by omega)) left' right'
      (fun g hg => fit _ (List.mem_cons_of_mem _ hg))
      (fun g hg f hf => (rd g (List.mem_cons_of_mem _ hg) f hf).change (by omega) same)
    rw [show 16*(xs.length*ys.length+ys.length)+10*(xs.length+1)+1 =
      1+(7+(16*ys.length+1))+1+(16*(xs.length*ys.length)+10*xs.length+1) by omega]
    refine ⟨_,.again reg (by omega) (ev.seq run) (reg.down (by decide))
      (Int.le_of_eq flag) go,?_,?_⟩
    · rw [points,List.flatMap_cons]
      apply stream_append
      · apply stream_congr stream
        intro j hj hr
        rw [List.length_map] at hr
        exact save _ (by omega) (.inl hr)
      · rw [List.length_map]
        exact rest
    · intro j hj hr
      rw [save j hj (by omega),fr j (by omega) (by omega) (by omega),fixed j (by omega)]

end MSSC.RAM.Flow.GridK
