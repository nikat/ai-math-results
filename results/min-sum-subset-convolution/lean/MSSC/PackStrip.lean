import MSSC.PackCyclic

/-! A strip of q columns. The source is read in row-major order.
The coordinates in the strip are read column by column. -/
namespace MSSC.Edition2.Rows
open Covering

def addr (q : Nat) (p : Nat → Nat) (j t : Nat) := t*q + (j + p t) % q

def column (q r : Nat) (p : Nat → Nat) (j : Nat) :=
  (List.range r).map (addr q p j)

def lane (q r : Nat) (p : Nat → Nat) (f : Nat → Tint) (j : Nat) (c : Tint) :=
  nsum (fun t => unit (f (addr q p j t)) c) r

def total (q r : Nat) (f : Nat → Tint) (c : Tint) :=
  nsum (fun i => unit (f i) c) (r*q)

def block (q r : Nat) (f : Nat → Tint) (c : Tint) :=
  nsum (fun j => unit (f (r*q+j)) c) q

theorem lane_count (q r : Nat) (p : Nat → Nat) (f : Nat → Tint) (j : Nat) (c : Tint) :
    ((column q r p j).map f).count c = lane q r p f j c := by
  simp only [column,List.map_map,Function.comp_def,count_sum,lane,unit,beq_iff_eq]

theorem total_count (q r : Nat) (f : Nat → Tint) (c : Tint) :
    ((List.range (r*q)).map f).count c = total q r f c := by
  simp only [count_sum,total,unit,beq_iff_eq]

theorem total_inc (q r : Nat) (f : Nat → Tint) (c : Tint) :
    total q (r+1) f c = total q r f c + block q r f c := by
  unfold total block
  rw [Nat.succ_mul,sum_split]

theorem lane_inc (q r : Nat) (p : Nat → Nat) (f : Nat → Tint) (j : Nat) (c : Tint) :
    lane q (r+1) p f j c = lane q r p f j c + unit (f (addr q p j r)) c := by
  rw [lane,nsum]; rfl

theorem column_sum (q r : Nat) (p : Nat → Nat) (f : Nat → Nat)
    (hp : ∀ t, t<r → p t<q) :
    nsum (fun j => nsum (fun t => f (addr q p j t)) r) q = nsum f (r*q) := by
  rw [sum_swap]
  have eq : nsum (fun t => nsum (fun j => f (addr q p j t)) q) r =
      nsum (fun t => nsum (fun j => f (t*q+j)) q) r :=
    nsum_congr fun t ht => sum_shift (fun j => f (t*q+j)) (hp t ht)
  rw [eq]
  clear hp eq
  induction r with
  | zero => simp [nsum]
  | succ r ih => rw [nsum,ih,Nat.succ_mul,sum_split f]

theorem lane_sum (q r : Nat) (p : Nat → Nat) (f : Nat → Tint) (c : Tint)
    (hp : ∀ t, t<r → p t<q) :
    nsum (fun j => lane q r p f j c) q = total q r f c :=
  column_sum q r p (fun i => unit (f i) c) hp

theorem column_perm (q r : Nat) (p : Nat → Nat) (hp : ∀ t, t<r → p t<q) :
    ((List.range q).flatMap (column q r p)).Perm (List.range (r*q)) := by
  apply List.perm_iff_count.mpr
  intro i
  have h (k : Nat) : ((List.range k).flatMap (column q r p)).count i =
      nsum (fun j => nsum (fun t => if addr q p j t == i then 1 else 0) r) k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.range_succ,List.flatMap_append,List.count_append,ih]
                   simp [column,count_sum,nsum]
  rw [h,column_sum q r p (fun j => if j == i then 1 else 0) hp]
  simpa only [List.map_id_fun',id_eq] using (count_sum (fun j => j) (r*q) i).symm

def extend (p : Nat → Nat) (r s : Nat) (t : Nat) := if t=r then s else p t

theorem extend_lane (q r s : Nat) (p : Nat → Nat) (f : Nat → Tint) (j : Nat) (c : Tint) :
    lane q (r+1) (extend p r s) f j c =
      lane q r p f j c + unit (f (r*q+(j+s)%q)) c := by
  rw [lane_inc]
  congr 1
  · exact nsum_congr fun t lt => by simp [addr,extend,Nat.ne_of_lt lt]
  · simp [addr,extend]

end MSSC.Edition2.Rows
