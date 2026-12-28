import DualColoring.TimeRAM
import DualColoring.PeelRAM
import DualColoring.DrawsRAM
import DualColoring.Machine

/-!
# The arithmetic RAM on the original adjacency matrix

A program takes n² adjacency entries and n² field draws. Neither the residual
order nor a certificate is given to the program. The code is shared across
all graphs and draw vectors with fixed input dimensions.
-/
namespace DualColoring.RAM
open Lean.Grind Sieve Detection Binary

variable {F : Type} [Field F]

abbrev Trial (F : Type) := Graph × List F

def input (F : Type) [Field F] (V : List Nat) : Mem (Trial F) F :=
  ⟨(V.flatMap fun i => V.map fun j w => bit (w.1.adj i j)) ++
    (List.range (V.length * V.length)).map (fun i w => w.2[i]?.getD 0)⟩

theorem input_size (V : List Nat) : (input F V).bank.length = 2 * (V.length*V.length) := by
  have aux (U : List Nat) :
      (U.flatMap fun i => V.map fun j (w : Trial F) => (bit (w.1.adj i j) : F)).length =
        U.length * V.length := by
    induction U with
    | nil => simp
    | cons i U ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,
        Nat.succ_mul,Nat.add_comm]
  rw [input,List.length_append,aux,List.length_map,List.length_range,Nat.two_mul]

theorem input_adj (V : List Nat) :
    ∀ i ∈ V, ∀ j ∈ V, (input F V).Has (fun w => bit (w.1.adj i j)) :=
  fun i hi j hj => .inl (List.mem_append.mpr (.inl
    (List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨j,hj,rfl⟩⟩)))

theorem input_tag {V : List Nat} {N : Nat} (le : N ≤ V.length) (e : Edge) :
    (input F V).Has (fun w => tagValue (names N) [] w.2 [] e) := by
  simp only [tag_at]
  by_cases he : e ∈ names N
  · simp only [if_pos he]
    have hl := Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem he)
      (Nat.le_trans (names_le N) (Nat.mul_le_mul le le))
    exact .inl (List.mem_append.mpr (.inr (List.mem_map.mpr
      ⟨_,List.mem_range.mpr hl,rfl⟩)))
  · simp only [if_neg he]
    exact Has.lit _ _

/-- A field value before the single final zero test. -/
def scoreAt (ct : ∀ z : F, z+z=0) (values : List F) (nd : values.Nodup)
    (V : List Nat) (k N : Nat) (w : Trial F) :=
  let H := w.1.relabel (w.1.peel V (V.length-k))
  let t := N - (V.length-k)
  if h : (∀ v, v < N → H.complement.degree (List.range N) v < t) ∧
      N ≤ values.length then
    (residual ct H (Nat.sub_le N (V.length-k)) h.1 values nd h.2).test
      (tagValue (names N) [] w.2 [])
  else 0

def order (V : List Nat) (k : Nat) (w : Trial F) :=
  (w.1.peel V (V.length-k)).length

def score (ct : ∀ z : F, z+z=0) (values : List F) (nd : values.Nodup)
    (V : List Nat) (k : Nat) (w : Trial F) :=
  scoreAt ct values nd V k (order V k w) w

def lengthBound (n k : Nat) :=
  4*(n+1)^4 + (n+1) * (prep n k + work n k * 2^k + 2)

theorem all_graphs (ct : ∀ z : F, z+z=0) (values : List F) (nd : values.Nodup)
    (full : ∀ z, z ∈ values) (V : List Nat) (k : Nat)
    (nv : V.Nodup) (valid : k ≤ V.length)
    (lo : 128 * (V.length+1) ≤ values.length) (hi : values.length ≤ maxOrder V.length) :
    Build (input F V) (lengthBound V.length k) (fun B => B.Has (score ct values nd V k)) := by
  refine peelExecute ct (fun w : Trial F => w.1) V (V.length-k) nv (input_adj V) _ ?_
  intro N le B e adj
  let W := {w : Trial F // order V k w = N}
  let r := V.length-k
  let t := N-r
  let G := fun w : W => w.val.1
  let H := fun w : W => (G w).relabel ((G w).peel V r)
  have len (w : W) : ((G w).peel V r).length = N := w.property
  have deg (w : W) : ∀ i, i < N → (H w).complement.degree (List.range N) i < t := by
    have p := ((G w).peel_specification nv valid).2.2.2.2.1
    change ∀ i, i < ((G w).peel V r).length →
      (H w).complement.degree (List.range ((G w).peel V r).length) i <
        ((G w).peel V r).length - r at p
    rw [len w] at p
    exact p
  have large : N ≤ values.length := by omega
  let D : Family W F N t :=
    ⟨ct,values,nd,full,H,Nat.sub_le _ _,deg,point values,point_injective nd large,
      fun w => tagValue (names N) [] w.val.2 []⟩
  have he : (fun w : W => score ct values nd V k w.val) = D.output := by
    funext w
    rw [score,w.property,scoreAt]
    dsimp only
    rw [dif_pos (And.intro (deg w) large)]
    rfl
  change Build B _ (fun C => C.Has (fun w : W => score ct values nd V k w.val))
  rw [he]
  have p := D.fromMatrix adj (fun i _ j _ => ((input_tag le (i,j)).restrict _).mono e)
  have rank : t ≤ k := by unfold t r; omega
  exact p.weaken (residual_bound le rank hi)

end DualColoring.RAM
