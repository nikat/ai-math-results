import MSSC.ChunkLocal
import MSSC.ChunkPackets

/-! Charge all split visits against the joint number of accepted
reports. The setup charge includes one header relocation per split. -/
namespace MSSC.RAM.Flow.ChunkK
open Covering Covering.Bundle ExactFilter ScoreK BundleK

variable {V H W T a d A B : Nat} {m t v : Mem} {R : Nat → Prop} {c : Cmd}
variable {n β k i j q L J b K x t₀ : Nat} {r : Roles} {f g h : Table n}
    (p : Part n) (ps : List (Part n))
variable {I z y : Nat} {ls : List (Join.Label n)}

variable {root : Part n → Nat}

theorem reader (hn : 1 ≤ n)
    (uniform : Uniform ps r K) (hk : k ≤ β) (pos : 0 < V) (fits : V ≤ 2^q)
    (bits : AxisK.digits n β q+4 ≤ W) (width : 2*n+2*t₀+L+7 ≤ W)
    (len : ps.length ≤ 2^L) (small : ∀ p ∈ ps, (p.maps i).bits ≤ t₀)
    (le : count V (pool β k f g h ps i) ≤ B)
    (table : Directory R v H W d (ps.map root))
    (build : Seeds ps β k f g h q i V j J H W R v root) :
    Reader (scanJobs (localCmd j J)) true (genuine β k f g h ps r K) V H W
      (budget ps i (AxisK.digits n β q) t₀ B + 70*ps.length) R v := by
  let jobs := fun p => workItem p β k f g h q i V (root p)
  have cap : (genuine β k f g h ps r K).cap ≤ 2^(2*n+L) := by
    rw [Nat.pow_add]
    exact Nat.le_trans (genuine_cap β k f g h uniform) (Nat.mul_le_mul_left _ len)
  refine scan_reader (xs:=ps.map jobs) (d:=d) true ?_ ?_ ?_
    (ShiftK.fit (by omega) cap) ?_ ?_ ?_
  · rw [List.map_map]
    exact table
  · intro e he
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp he
    have h₁ := small y hy
    obtain ⟨_,_,_,_,_,make,room⟩ := build y hy
    exact runs y hn (uniform _ hy).2.1 hk pos fits bits (by omega)
      make room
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
  · let fee := fun p => StageK.cost p i + trialTime p β k f g h i V (AxisK.digits n β q)
    have aux (ys : List (Part n)) :
        sumTime (ys.map jobs) = (ys.map fee).sum + 70*ys.length := by
      induction ys with
      | nil => rfl
      | cons y ys ih =>
        simp only [sumTime,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at *
        unfold jobs workItem fee at *
        dsimp only at *
        omega
    have charge : (ps.map fee).sum + 7*ps.length+9 ≤ budget ps i (AxisK.digits n β q) t₀ B :=
      jobs_le β k f g h ps _ small le
    rw [aux,List.length_map]
    omega

end MSSC.RAM.Flow.ChunkK
