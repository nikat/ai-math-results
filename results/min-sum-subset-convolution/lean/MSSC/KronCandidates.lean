import MSSC.KronEnumerate
import MSSC.KronFinite

/-! A finite search stage. At level L, the block length, rank and
absolute values of all coefficients are at most L. This construction
aims at eventual termination, with no practical upper bound on L. -/
namespace MSSC.Kron
variable {p q s k L : Nat}

def terms (p q s k L : Nat) : Plan p q s k :=
  (maps p k L).flatMap fun x =>
    (maps q k L).flatMap fun y =>
      (maps s k L).map fun z => ⟨x,y,z⟩

theorem term_eventually (t : Tensor.Term (Fin p) (Fin q) (Fin s) k) :
    ∃ N : Nat, ∀ L, N ≤ L → t ∈ terms p q s k L := by
  obtain ⟨a,ha⟩ := maps_bound t.left
  obtain ⟨b,hb⟩ := maps_bound t.right
  obtain ⟨c,hc⟩ := maps_bound t.output
  refine ⟨a+b+c,fun L h => List.mem_flatMap.mpr ⟨t.left,
    mem_maps _ (fun x => Nat.le_trans (ha x) (by omega)),?_⟩⟩
  refine List.mem_flatMap.mpr ⟨t.right,mem_maps _ (fun y => Nat.le_trans (hb y) (by omega)),?_⟩
  exact List.mem_map.mpr ⟨t.output,mem_maps _ (fun z => Nat.le_trans (hc z) (by omega)),rfl⟩

def plans (p q s k L : Nat) : Nat → List (Plan p q s k)
  | 0 => [[]]
  | n+1 =>
    let tail := plans p q s k L n
    (terms p q s k L).flatMap fun t => tail.map (t :: ·)

theorem plan_eventually (A : Plan p q s k) :
    ∃ N : Nat, ∀ L, N ≤ L → A ∈ plans p q s k L A.length := by
  induction A with
  | nil => exact ⟨0,fun _ _ => List.mem_cons_self⟩
  | cons t A ih =>
    obtain ⟨n,hn⟩ := term_eventually t
    obtain ⟨m,hm⟩ := ih
    refine ⟨n+m,?_⟩
    intro L h
    rw [List.length_cons,plans]
    exact List.mem_flatMap.mpr ⟨t,hn L (by omega),List.mem_map.mpr ⟨A,hm L (by omega),rfl⟩⟩

structure Block (p q s : Nat) where
  k : Nat
  pos : 0 < k
  terms : Plan p q s k

def candidates (p q s L : Nat) : List (Block p q s) :=
  (List.range L).flatMap fun j =>
    (List.range (L+1)).flatMap fun r =>
      (plans p q s (j+1) L r).map fun A => ⟨j+1,Nat.zero_lt_succ _,A⟩

theorem candidates_complete (hk : 0 < k) (A : Plan p q s k) :
    ∃ N : Nat, ∀ L, N ≤ L → (Block.mk k hk A) ∈ candidates p q s L := by
  cases k with
  | zero => omega
  | succ j =>
    obtain ⟨n,hn⟩ := plan_eventually A
    refine ⟨n+j+1+A.length,?_⟩
    intro L h
    exact List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),
      List.mem_flatMap.mpr ⟨A.length,List.mem_range.mpr (by omega),
        List.mem_map.mpr ⟨A,hn L (by omega),rfl⟩⟩⟩

end MSSC.Kron
