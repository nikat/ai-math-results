import DualColoring.DirectRate

/-!
# Graph scans and a finite output map

Record the remaining neighbors of each deleted vertex. Restoring that log
in reverse takes a single new color per step. The output lookup operates
on an explicit list of vertex/color pairs.
-/

namespace DualColoring.Direct.Fast
open Circuit Sieve
open Uniform (Work tick)

abbrev History := List (Nat × List Nat)
abbrev Paint := List (Nat × Nat)

def lookup : Paint → Colors
  | [], _ => 0
  | (v,c)::p, x => if x=v then c else lookup p x

def paint : Blocks → Paint
  | [] => []
  | b::p => b.map (fun x => (x,p.length)) ++ paint p

theorem paint_length (p : Blocks) : (paint p).length = p.flatten.length := by
  induction p <;> simp only [paint,List.flatten_cons,List.length_append,List.length_map, *] <;> rfl

theorem lookup_block (p : Paint) (b : List Nat) (i x : Nat) :
    lookup (b.map (fun v => (v,i)) ++ p) x = if x ∈ b then i else lookup p x := by
  induction b with
  | nil => simp
  | cons v b ih =>
    simp only [List.map_cons,List.cons_append,lookup,List.mem_cons,ih]
    by_cases e : x=v <;> simp [e]

theorem lookup_paint (p : Blocks) : lookup (paint p) = assign p := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    funext x
    simp only [paint,lookup_block,ih,assign]

def scanFee (n : Nat) := 64*(n+1)^2

def peel (G : Graph) (V : List Nat) (r : Nat) : Work (List Nat × History) :=
  match _h : V.find? (fun v => decide (G.degree V v < r)) with
  | none => tick (scanFee V.length) (V,[])
  | some v => do
    let b ← peel G (V.erase v) r
    tick (scanFee V.length) (b.1,(v,V.filter (G.adj v))::b.2)
termination_by V.length
decreasing_by exact erase_shorter (List.mem_of_find?_eq_some _h)

def Fits (h : History) (n : Nat) := h.length ≤ n ∧ ∀ b ∈ h, b.2.length ≤ n

theorem peel_spec (G : Graph) (V : List Nat) (r : Nat) :
    let w := peel G V r
    w.val.1 = G.peel V r ∧ w.val.1.length + w.val.2.length = V.length ∧
      Fits w.val.2 V.length ∧ w.cost ≤ (V.length+1)*scanFee V.length := by
  dsimp only
  rw [peel,Graph.peel]
  split
  next e =>
    rw [e]
    simp [Fits]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  next v e =>
    rw [e]
    have hv := List.mem_of_find?_eq_some e
    have lt := erase_shorter hv
    have dec := (List.perm_cons_erase hv).length_eq
    rw [List.length_cons] at dec
    obtain ⟨eq,len,⟨a,b⟩,cost⟩ := peel_spec G (V.erase v) r
    simp only [Uniform.bind_val,Uniform.bind_cost,Uniform.tick_val,Uniform.tick_cost,
      List.length_cons]
    refine ⟨eq,by omega,⟨by rw [List.length_cons]; omega,?_⟩,?_⟩
    · intro u h
      rcases List.mem_cons.mp h with rfl|h
      · exact List.length_filter_le _ _
      exact Nat.le_trans (b u h) (Nat.le_of_lt lt)
    · have mono : scanFee (V.erase v).length ≤ scanFee V.length :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      rw [Nat.succ_mul V.length]
      exact Nat.add_le_add_right (Nat.le_trans cost (Nat.mul_le_mul (by omega) mono)) _
termination_by V.length

def putFee (m r b : Nat) := 64*(m+1)*(r+b+1)+16

def restore (r : Nat) (p : Paint) : History → Work Paint
  | [] => tick 4 p
  | (v,us)::h => do
    let old ← restore r p h
    let c := unused (us.map (lookup old)) r
    tick (putFee us.length r old.length) ((v,c)::old)

theorem restore_length (r : Nat) (p : Paint) (h : History) :
    (restore r p h).val.length = p.length + h.length := by
  induction h with
  | nil => simp [restore]
  | cons z h ih =>
    obtain ⟨v,us⟩ := z
    simp [restore,ih,Nat.add_assoc]

theorem restore_val (G : Graph) (V : List Nat) (r : Nat) (p : Paint) :
    lookup (restore r p (peel G V r).val.2).val = Direct.restore G V r (lookup p) := by
  rw [peel,Direct.restore]
  split
  next e => rw [e]; rfl
  next v e =>
    rw [e]
    have lt := erase_shorter (List.mem_of_find?_eq_some e)
    have ih := restore_val G (V.erase v) r p
    funext x
    simp only [Uniform.bind_val,Uniform.tick_val,restore,lookup,ih,addColor]
termination_by V.length

theorem restore_cost {n r : Nat} (hr : r ≤ n) (p : Paint) (hp : p.length ≤ n)
    (h : History) (fit : Fits h n) :
    (restore r p h).cost ≤ 4+h.length*putFee n n (2*n) := by
  induction h with
  | nil => simp [restore]
  | cons z h ih =>
    obtain ⟨v,us⟩ := z
    obtain ⟨le,each⟩ := fit
    rw [List.length_cons] at le
    have small : us.length ≤ n := each _ (List.mem_cons_self ..)
    have c := ih ⟨by omega,fun b hb => each b (List.mem_cons_of_mem _ hb)⟩
    simp only [restore,Uniform.bind_cost,Uniform.tick_cost,restore_length,List.length_cons]
    rw [Nat.succ_mul h.length,←Nat.add_assoc 4]
    exact Nat.add_le_add c (Nat.add_le_add_right
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)) _)

end DualColoring.Direct.Fast
