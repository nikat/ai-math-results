import MSSC.MosaicLayout

/-! A pool index written as a fixed-length word. The digits are
unique on each pool that fits, including a pool of one empty word. -/
namespace MSSC.RAM.Flow.OrbitK
open Kron

variable {n : Nat} (R m : Nat) (pool : List (Index n))

def tag (B : Index n) (j : Fin m) : Nat :=
  if h : pool.idxOf B < R^m then
    (unindex (p:=R) (n:=m) ⟨pool.idxOf B,h⟩ j).val
  else 0

theorem tag_lt (size : pool.length ≤ R^m) (B : Index n) (hb : B ∈ pool) (j : Fin m) :
    tag R m pool B j < R := by
  have h := Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem hb) size
  rw [tag,dite_eq_left h]
  exact Fin.isLt _

theorem tag_uniq (size : pool.length ≤ R^m) :
    ∀ a ∈ pool, ∀ b ∈ pool, (∀ j, tag R m pool a j = tag R m pool b j) → a = b := by
  intro a ha b hb same
  have ia := List.idxOf_lt_length_of_mem ha
  have ib := List.idxOf_lt_length_of_mem hb
  let u : Fin (R^m) := ⟨pool.idxOf a,Nat.lt_of_lt_of_le ia size⟩
  let v : Fin (R^m) := ⟨pool.idxOf b,Nat.lt_of_lt_of_le ib size⟩
  have digits : unindex (p:=R) (n:=m) u = unindex v := by
    funext j
    apply Fin.ext
    simpa only [tag,dite_eq_left (Nat.lt_of_lt_of_le ia size),
      dite_eq_left (Nat.lt_of_lt_of_le ib size)] using same j
  have eq := congrArg index digits
  rw [index_unindex,index_unindex] at eq
  have atIndex := congrArg (fun k : Fin (R^m) => pool[k.val]?) eq
  change pool[pool.idxOf a]? = pool[pool.idxOf b]? at atIndex
  rw [List.getElem?_eq_getElem ia,List.getElem?_eq_getElem ib,
    List.getElem_idxOf ia,List.getElem_idxOf ib] at atIndex
  exact Option.some.inj atIndex

theorem tag_at (size : pool.length ≤ R^m) (nd : pool.Nodup)
    (k : Nat) (hk : k < pool.length) (j : Fin m) :
    tag R m pool pool[k] j =
      (unindex (p:=R) (n:=m) ⟨k,Nat.lt_of_lt_of_le hk size⟩ j).val := by
  simp only [tag,nd.idxOf_getElem k hk,dite_eq_left (Nat.lt_of_lt_of_le hk size)]

end MSSC.RAM.Flow.OrbitK
