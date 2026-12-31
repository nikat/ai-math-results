import MSSC.PackRoundHistory
import MSSC.PackRoundReads
import MSSC.PackLowerBoundDigits
import MSSC.FloorFilterArray

/-! Holding all coordinates of a partial history in one integer.
Only the number of lanes and their common bit width must be small.
The modulus bound and the history code need only have short words. -/
namespace MSSC.Edition2.Rounds
open MSSC.FloorFilter MSSC.FloorFilter.Packed

def pack (n B : Nat) : List Lane → Nat
  | [] => 0
  | c::cs => index (side n B) c.2 - 1 + trialsPerStep n B * pack n B cs

variable {n B j : Nat} {cs : List Lane}

theorem head_lt {a : Lane} (ok : Fits n B (a::cs)) :
    index (side n B) a.2 - 1 < trialsPerStep n B := by
  obtain ⟨p,l,_⟩ := index_spec (ok _ List.mem_cons_self).2
  unfold trialsPerStep
  omega

theorem tail_fits {a : Lane} (ok : Fits n B (a::cs)) : Fits n B cs :=
  fun b hb => ok b (List.mem_cons_of_mem _ hb)

theorem pack_lt (ok : Fits n B cs) : pack n B cs < trialsPerStep n B ^ cs.length := by
  induction cs with
  | nil => simp [pack]
  | cons a cs ih =>
    have b := Nat.mul_le_mul_left (trialsPerStep n B) (ih (tail_fits ok))
    have l := head_lt ok
    rw [Nat.mul_succ] at b
    rw [pack,List.length_cons,Nat.pow_succ']
    omega

theorem unpack (ok : Fits n B cs) (u : j < cs.length) :
    (h n,trial n B (pack n B cs / trialsPerStep n B ^ j % trialsPerStep n B)) = cs[j] := by
  induction cs generalizing j with
  | nil => contradiction
  | cons a cs ih =>
    have l := head_lt ok
    have p : 0 < trialsPerStep n B := by omega
    cases j with
    | zero =>
      obtain ⟨w,v⟩ := ok _ List.mem_cons_self
      obtain ⟨z,_,eq⟩ := index_spec v
      rw [pack,Nat.pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l,
          trial,Nat.sub_add_cancel z,eq,← w,List.getElem_cons_zero]
    | succ j =>
      rw [pack,Nat.pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ p,
        Nat.div_eq_of_lt l,Nat.zero_add,List.getElem_cons_succ]
      exact ih (tail_fits ok) (Nat.lt_of_succ_lt_succ u)

theorem pack_step (n : Nat) (p : 0 < B) (f : Evaluator) (j : Nat) :
    pack n B (history n B f (j+1)) = bestIndex n B (f j (history n B f j)) +
      trialsPerStep n B * pack n B (history n B f j) := by
  have lt := bestIndex_lt n p (f j (history n B f j))
  have eq := (decode_spec (U:=side n B) (Nat.succ_pos _) lt).2
  simp only [history,lane,trial,pack,eq]
  omega

variable {I : Type} {S : Scope I} {a b : I → Nat}

theorem read_side (size : Reads S a) (small : Poly S.n a) (bound : Reads S b) :
    Reads S (fun i => side (a i) (b i)) := by
  have w := read_h size small
  have p : Poly S.n (fun i => h (a i)) := (small.add (.const _ 1)).le fun i => h_le _
  have r := (Reads.const _ 8).mul ((Reads.const _ 2).power w p)
  have x := (bound.mul r).add r
  have y := Gauss.read_log x.significant x.bits_poly x (fun _ => Significant.bits_lt _)
  exact ((Reads.const _ 64).mul x).mul (y.add (.const _ 1))

theorem read_trials (size : Reads S a) (small : Poly S.n a) (bound : Reads S b) :
    Reads S (fun i => trialsPerStep (a i) (b i)) :=
  (read_side size small bound).mul (read_side size small bound)

end MSSC.Edition2.Rounds
