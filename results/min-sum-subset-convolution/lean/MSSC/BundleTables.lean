import MSSC.BundleMoving

/-! The joint moving reader traverses all splits, including the
empty ones. Neither the pointer list nor the command depends on V. -/
namespace MSSC.RAM.Flow.BundleK
open Covering Covering.Bundle ExactFilter ScoreK

variable {V H W T a d A B : Nat} {m t v : Mem} {R : Nat → Prop} {c : Cmd}

variable {n β k i j q L J b K x t₀ : Nat} {r : Roles} {f g h : Table n}
    (p : Part n) (ps : List (Part n))

variable {root : Part n → Nat}

def movingCost (β q i : Nat) :=
  (ps.map fun p => 12+ShiftK.cost (p.stage i) (AxisK.digits n β q)).sum + 7*ps.length + 9

def moving (j : Nat) := scanJobs (ScoreK.fetch j)

def Tables (β k : Nat) (f g h : Table n) (q J H W : Nat)
    (R : Nat → Prop) (v : Mem) (root : Part n → Nat) :=
  ∀ p ∈ ps, ∀ i, i < J → ∃ a b, Located p β k f g h q i (J-1-i) H W R v (root p) a b

theorem moving_reader (posN : 1 ≤ n) (hk : k ≤ β) (pos : 0 < V) (fits : V ≤ 2^q)
    (bits : AxisK.digits n β q+4 ≤ W) (hi : i < J)
    (len : ps.length ≤ 2^L) (small : ∀ p ∈ ps, (p.maps i).bits ≤ t₀)
    (width : t₀+2*n+L+2 ≤ W)
    (table : Directory R v H W d (ps.map root))
    (stored : Tables ps β k f g h q J H W R v root)
    (budget : movingCost ps β q i ≤ T) :
    Reader (moving (J-1-i)) false (pool β k f g h ps i) V H W T R v := by
  let work := fun p => movingJob p β k f g h q i V (root p)
  have cap : (pool β k f g h ps i).cap ≤ 2^(t₀+2*n+L) := by
    rw [Nat.pow_add]
    exact Nat.le_trans (Bundle.moving_cap β k f g h small) (Nat.mul_le_mul_left _ len)
  refine scan_reader (xs:=ps.map work) (d:=d) false ?_ ?_ (Nat.le_refl _) (ShiftK.fit width cap) ?_ ?_ ?_
  · rw [List.map_map]
    exact table
  · intro e he
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp he
    obtain ⟨a,b,rd⟩ := stored y hy i hi
    have bound := small y hy
    exact located_runs y posN rd hk pos fits bits (by omega)
  · rw [sumCount,List.map_map,count_pool]
    rfl
  · rw [sumCap,List.map_map,cap_pool]
    rfl
  · rw [sumTime,List.map_map,List.length_map]
    exact budget

end MSSC.RAM.Flow.BundleK
