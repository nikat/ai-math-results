import MSSC.ChooseInput

/-! Mixed-radix decoding. The total count is never used as an
array bound inside the decoder. Zero quotas and empty pieces work
with the same code. -/
namespace MSSC.RAM.Flow.QuotaK
open Covering.Quota

variable {H W n a b r h q C S v w i j N : Nat} {m t : Mem}
  {xs ys : List Nat}

variable {ps : List Piece}

def scan := Cmd.loop 20 2 (.seq read decode)

def price (ps : List Piece) := 16*width ps + 14*ps.length + 1

theorem scan_eval (h : Control m a ps.length q v) (src : Input m a ps)
    (lt : q < volume ps) (size : width ps ≤ n) (sum : v+mass ps ≤ 2^n)
    (bits : 2*n+4 ≤ W) (lo : 80 ≤ a) (last : Addr H W (a+cells ps)) :
    ∃ t l, l ≤ price ps ∧ Eval H W scan m t l ∧
      t 18 = ↑(v+unrank ps q : Nat) ∧ Fixed m t := by
  have reg := last.down (j:=20) (by omega)
  induction ps generalizing a q v m with
  | nil =>
    exact ⟨_,1,by decide,.done reg (by rw [h.left]; simp),h.acc,fun _ _ => rfl⟩
  | cons p ps ih =>
    have cap := Nat.lt_of_lt_of_le lt
      (Nat.le_trans (volume_le _) (Nat.pow_le_pow_right (by decide) size))
    rw [volume_cons] at lt
    rw [width_cons] at size
    rw [mass_cons] at sum
    rw [List.length_cons] at h
    unfold cells at last
    rw [List.length_cons,width_cons] at last
    have pos : 0 < p.count := Nat.pos_of_mul_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) lt)
    obtain ⟨s,ev,cur,rem,next,keep⟩ := read_eval h src pos cap (by omega) bits lo
      (last.down (by omega)) (last.down (by omega))
    obtain ⟨_,_,_,ws,tail⟩ := src
    have iq : q%p.count < ways p.weights.length p.need := Nat.mod_lt _ pos
    have sub := select_le iq
    obtain ⟨u,l,time,run,acc,ptr,save⟩ := decode_eval cur
      (tape_congr ws (fun j hj _ => keep j (by omega))) iq (by omega) (by omega) bits
      (by omega) (last.down (by omega))
    have fr : Fixed m u := fun j hj => (save j (by omega)).trans (keep j hj)
    have z := (fr 2 (by decide)).trans h.zero
    have ctrl : Control u (a+3+p.weights.length) ps.length (q/p.count)
        (v+(select p.weights p.need (q%p.count)).sum) :=
      ⟨z,(fr 3 (by decide)).trans h.one,ptr,acc,(save _ (by decide)).trans rem,
        (save _ (by decide)).trans next⟩
    obtain ⟨t,d,cost,rest,out,frame⟩ := ih ctrl
      (tail.change (fun j hj _ => fr j (by omega))) (Nat.div_lt_of_lt_mul lt)
      (by omega) (by omega) (by omega) (last.down (by unfold cells; omega))
    rw [unrank,←Nat.add_assoc]
    refine ⟨_,_,?_,.again reg (by rw [h.left]; omega) (ev.seq run)
      (reg.down (by decide)) (Int.le_of_eq z) rest,out,
      fun j hj => (frame j hj).trans (fr j hj)⟩
    unfold price at cost ⊢
    rw [width_cons,List.length_cons]
    omega

end MSSC.RAM.Flow.QuotaK
