import MSSC.PackSearchAxes

/-! Every active nonzero address and cut has a key and two row
numbers. The ordinary suffix uses the partner as part of the key. -/
namespace MSSC.Edition2.Dense.SearchKey
open Block Masks Join Kron Covering.Quota

variable {m d r : Nat} {p : Sheet m d r} {v : Pattern p}
    (cap : p.L.need+p.L.q ≤ m)

theorem back (v : Pattern p) (c : v.Place) (a : v.Address) (u : v.Part)
    (good : v.active c a) (nz : a.val ≠ 0) :
    ∃ w : SearchKey v, ∃ x : w.L, ∃ y : w.R,
      w.place cap x y = c ∧ w.a = a ∧ w.cut x = u := by
  let j : Fin (2^v.t-1) := ⟨a.val-1,by have := a.isLt;omega⟩
  have eq : j.val+1 = a.val := Nat.sub_add_cancel (by omega)
  obtain ⟨o,e,f,he⟩ := restore_cell v.z (v.delta (j.val+1)) (v.front c)
    (by rw [eq];exact good.1)
  obtain ⟨r,b,hr⟩ := restore_suffix v.D v.X v.Y (rightFin c) (leftFin u)
  let loc := fun i : Fin v.b => Little.addr p.L.t (v.localCode (j.val+1)) i
  have h (i : Fin v.b) : ones m (p.E (loc i) (v.blocks c i)) = p.L.need := by
    unfold loc
    rw [eq]
    exact good.2 _
  obtain ⟨s,hs⟩ := Classical.axiomOfChoice (fun i => p.tileRestore cap (loc i) _ (h i))
  obtain ⟨k,hk⟩ := Classical.axiomOfChoice hs
  obtain ⟨left,hl⟩ := Classical.axiomOfChoice hk
  obtain ⟨right,hb⟩ := Classical.axiomOfChoice hl
  let w : SearchKey v := ⟨j,s,o,k,r,v.localCuts u⟩
  let e' : Fin w.front.left := e
  let f' : Fin w.front.right := f
  let ls : Radix.Digits w.lhs := left
  let rs : Radix.Digits w.rhs := right
  let x : w.L := pairFin (pairFin e' (Radix.index (u:=w.lhs) ls)) b
  let y : w.R := pairFin f' (Radix.index (u:=w.rhs) rs)
  have g : w.head x y = v.front c := by
    unfold head entry column
    simp only [x,y,leftFin_pairFin]
    exact he
  have l : w.blocks cap x y = v.blocks c := by
    funext i
    simp only [blocks,X,Y,x,y,leftFin_pairFin,rightFin_pairFin,Radix.unindex_index]
    exact hb i
  have suf : w.ordinary x = (rightFin c,leftFin u) := by
    simp only [ordinary,x,rightFin_pairFin]
    exact hr
  refine ⟨w,x,y,?_,Fin.ext eq,?_⟩
  · rw [place,g,l,suf,Pattern.front,Pattern.blocks,Cell.index_get,Little.code_digits,
      pairFin_eta,pairFin_eta]
  · rw [cut,suf]
    exact (congrArg (pairFin (leftFin u)) (Little.code_digits (rightFin u))).trans
      (pairFin_eta u)

def allKeys (v : Pattern p) (cap : p.L.need+p.L.q ≤ m) : Catalogue v :=
  ⟨count v,fun i => (get i).rectangle cap⟩

theorem cover (c : v.Place) (a : v.Address) (z : v.Part)
    (good : v.active c a) (nz : a.val ≠ 0) :
    ∃ j, (allKeys v cap).put j = (c,a,z) := by
  obtain ⟨w,x,y,hc,ha,hz⟩ := back cap v c a z good nz
  have e : ∃ i : Fin (count v), ∃ x : (get i).L, ∃ y : (get i).R,
      (get i).place cap x y = c ∧ (get i).a = a ∧ (get i).cut x = z := by
    refine ⟨w.index,?_⟩
    rw [get_index]
    exact ⟨x,y,hc,ha,hz⟩
  obtain ⟨i,a,b,u,h,k⟩ := e
  exact ⟨⟨i,a,b⟩,Prod.ext u (Prod.ext h k)⟩

end MSSC.Edition2.Dense.SearchKey
