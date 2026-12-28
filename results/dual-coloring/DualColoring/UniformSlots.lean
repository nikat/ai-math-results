import DualColoring.UniformBase
import DualColoring.Slots

/-!
# Slot construction with an explicit charged adjacency scan

Partition the earlier vertices by a single pass, keeping both lists in
increasing order. Completing the prefix, taking t positions and producing
the active range are linear scans. The inverse slot function is a closure
required by the specification. The numeric code uses the forward list.
-/
namespace DualColoring.Uniform

variable {N v t : Nat}

def splitEarlier (G : Graph) (N v : Nat) : List Nat → Work (List Nat × List Nat)
  | [] => tick 4 ([],[])
  | u :: us => do
    let hit ← tick (32*(N+1)) (G.complement.adj v u)
    let tail ← splitEarlier G N v us
    tick 12 (if hit then (u :: tail.1,tail.2) else (tail.1,u :: tail.2))

theorem splitEarlier_eq (G : Graph) (N v : Nat) (us : List Nat) :
    (splitEarlier G N v us).val =
      (us.filter (G.complement.adj v), us.filter (fun i => !G.complement.adj v i)) := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    cases he : G.complement.adj v u <;>
      simp [splitEarlier,ih,he]

theorem splitEarlier_cost (G : Graph) (N v : Nat) (us : List Nat) :
    (splitEarlier G N v us).cost = 4 + us.length * (32*(N+1)+12) := by
  induction us with
  | nil => simp [splitEarlier]
  | cons u us ih =>
    simp only [splitEarlier,tick_cost,bind_cost,ih,List.length_cons,Nat.succ_mul us.length]
    omega

private def ordered (v N t : Nat) (x : List Nat × List Nat) :=
  (x.1 ++ (x.2 ++ (List.range (N-v)).map (fun i => v+i))).take t

private def assemble (G : Graph) (hv : v < N) (ht : t ≤ N)
    (hd : G.complement.degree (List.range N) v < t) (x : List Nat × List Nat)
    (hx : x = (G.earlierNeighbors v, (List.range v).filter fun i => !G.complement.adj v i)) :
    Slots G v N t where
  points := ordered v N t x
  active := List.range x.1.length
  slot u := x.1.idxOf u
  length := by subst x; exact (makeSlots G hv ht hd).length
  nodup := by subst x; exact (makeSlots G hv ht hd).nodup
  bound := by subst x; exact (makeSlots G hv ht hd).bound
  distinct := List.nodup_range
  small := by subst x; exact (makeSlots G hv ht hd).small
  below := by subst x; exact (makeSlots G hv ht hd).below
  covers := by subst x; exact (makeSlots G hv ht hd).covers
  size := by subst x; exact (makeSlots G hv ht hd).size

def buildSlots (G : Graph) (hv : v < N) (ht : t ≤ N)
    (hd : G.complement.degree (List.range N) v < t) : Work (Slots G v N t) :=
  let p := splitEarlier G N v (List.range v)
  ⟨assemble G hv ht hd p.val (splitEarlier_eq _ _ _ _), p.cost + 128*(N+1)⟩

theorem buildSlots_eq (G : Graph) (hv : v < N) (ht : t ≤ N)
    (hd : G.complement.degree (List.range N) v < t) :
    (buildSlots G hv ht hd).val = makeSlots G hv ht hd := by
  have aux (x : List Nat × List Nat) (hx : x = (G.earlierNeighbors v,
      (List.range v).filter fun i => !G.complement.adj v i)) :
      assemble G hv ht hd x hx = makeSlots G hv ht hd := by subst x; rfl
  exact aux _ (splitEarlier_eq G N v (List.range v))

theorem buildSlots_cost (G : Graph) (hv : v < N) (ht : t ≤ N)
    (hd : G.complement.degree (List.range N) v < t) :
    (buildSlots G hv ht hd).cost ≤ 256*(N+1)^2 := by
  simp only [buildSlots,splitEarlier_cost,List.length_range]
  have h := Nat.mul_le_mul_right (32*(N+1)+12) (Nat.le_of_lt hv)
  grind

end DualColoring.Uniform
