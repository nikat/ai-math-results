import MSSC.PackSiteJoin
import MSSC.PackCostModels

/-! Work for direct enumeration over all keys in one fixed prefix.
The key itself is charged separately, including keys with no records. -/
namespace MSSC.Edition2.Masks.Join
open Binary Site Covering.Quota MSSC.Edition2.Suffix

def slice (z : Zone) (d k : Nat) : Slice := ⟨z.n,z.i,z.j,z.l,d,k⟩
def sumLeft (z : Zone) (d : Nat) := nsum (fun k => (slice z d k).left) (2^z.n)
def sumRight (z : Zone) (d : Nat) := nsum (fun k => (slice z d k).right) (2^z.n)
def sumPairs (z : Zone) (d : Nat) :=
  nsum (fun k => (slice z d k).left * (slice z d k).right) (2^z.n)
def sumK (z : Zone) (d : Nat) :=
  nsum (fun j => if ones z.n j = z.j ∧ d &&& j = d then 1 else 0) (2^z.n)

variable {z : Zone} {d : Nat} (hd : d < 2^z.n)
include hd

theorem charge_left : ↑(sumLeft z d) ≤ z.L.records (unravel z.n d) := by
  apply charge_pairs (g:=leftTest z.i z.l (unravel z.n d))
    (r:=fun k => (slice z d k).left)
    (fun k a => ((slice z d k).E a,(slice z d k).O a))
    (fun e o => let k := keyLeft z.n d e o; (k,(slice z d k).leftNo e))
  intro k hk a ha
  obtain ⟨e,o,x,y,t,key,num⟩ := Slice.validL hk ha
  refine ⟨e,o,to_left hd e o t x y,?_⟩
  change keyLeft z.n d _ _ = k at key
  dsimp only
  rw [key,num]

theorem charge_right : ↑(sumRight z d) ≤ z.R.records (unravel z.n d) := by
  apply charge_pairs (g:=rightTest (unravel z.n d))
    (r:=fun k => (slice z d k).right)
    (fun k c => ((slice z d k).J c,(slice z d k).H))
    (fun j h => let k := keyRight z.n d j h; (k,(slice z d k).rightNo j))
  intro k hk c hc
  obtain ⟨j,h,_,t,key,num⟩ := Slice.validR hk hc
  refine ⟨j,h,to_right hd j h t,?_⟩
  change keyRight z.n d _ _ = k at key
  dsimp only
  rw [key,num]

theorem charge_kernel : ↑(sumK z d) ≤ z.K.records (unravel z.n d) := by
  apply charge_pairs (g:=kernelTest z.j (unravel z.n d))
    (r:=fun j => if ones z.n j = z.j ∧ d &&& j = d then 1 else 0)
    (fun j _ => (j,0)) (fun j _ => (j,0))
  intro j hj x hx
  split at hx
  next h =>
    exact ⟨hj,Nat.two_pow_pos _,to_kernel hd hj ((sub_iff hd).mpr h.2) h.1,by simp [show x=0 by omega]⟩
  next => omega

omit hd in
theorem return_j (n o j : Nat) : remainder n o (remainder n o j) = j := by
  simp only [remainder,Suffix.flip,← Nat.xor_assoc]
  rw [Nat.xor_self,Nat.zero_xor,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

def decode (z : Zone) (d i o : Nat) :=
  let j := remainder z.n o i
  let e := i ^^^ change z.n d j
  let k := keyLeft z.n d e o
  let p := slice z d k
  (k,p.leftNo e + p.left * p.rightNo j)

theorem charge_donor : ↑(sumPairs z d) ≤ z.M.records (unravel z.n d) := by
  apply charge_pairs (g:=donorTest z.i z.j z.l (unravel z.n d))
    (r:=fun k => (slice z d k).left * (slice z d k).right)
    (fun k v =>
      let p := slice z d k
      let a := v%p.left
      (p.I a (v/p.left),p.O a))
    (decode z d)
  intro k hk v hv
  let p := slice z d k
  let a := v%p.left
  let c := v/p.left
  change v < p.left * p.right at hv
  have pos : 0 < p.left := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hv)
  have ha : a < p.left := Nat.mod_lt _ pos
  have hc : c < p.right := (Nat.div_lt_iff_lt_mul pos).mpr ((Nat.mul_comm ..) ▸ hv)
  obtain ⟨_,o,ae,ao,_,key,num⟩ := Slice.validL hk ha
  obtain ⟨j,_,aj,_,_,num'⟩ := Slice.validR hk hc
  obtain ⟨dis,hi,_,eq⟩ := Slice.matched hk rfl ha hc
  refine ⟨hi,o,as_donor hd o j dis rfl ao aj (eq ▸ ae),?_⟩
  change decode z d (p.I a c) (p.O a) = (k,v)
  change keyLeft z.n d (p.E a) (p.O a) = k at key
  change p.E a = remainder z.n (p.O a) (p.J c) ^^^ change z.n d (p.J c) at eq
  rw [decode,show p.I a c = remainder z.n (p.O a) (p.J c) by rfl]
  dsimp only
  rw [return_j,← eq,key]
  change (k,p.leftNo (p.E a)+p.left*p.rightNo (p.J c)) = _
  rw [num,num']
  exact Prod.ext rfl (Nat.mod_add_div _ _)

end MSSC.Edition2.Masks.Join
