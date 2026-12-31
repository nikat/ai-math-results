import MSSC.PackTargetInverse

/-! A complete signed bank lookup is a sum over the true addresses
and cuts. Even repeated numerical keys keep their multiplicities. -/
namespace MSSC.Edition2.Dense.Target
open Block Masks Kron Covering.Quota MSSC.Edition2.Suffix Pack Parcel

variable {m d r : Nat} {p : Sheet m d r} {w : Parcel p} (z : Target w)
    (Q : Nat) (X Y : Feed) (data : Int × Int)

def raw (v : Raw w) :=
  entry Q p.L.T.tensor w.v.D (w.left X v.1) (w.right Y v.2) (z.record data)

theorem raw_eq (x : w.Left) (y : w.Right) :
    z.raw Q X Y data (x,y) =
      if ExactFilter.hit Q ((X (w.A x)).1+(Y (w.B y)).1-data.1) ∧
          Union w.v.D (w.U x) (w.V y) z.s then
        data.2*((if ones w.v.z.n (w.E x) = w.v.z.i then (X (w.A x)).2 else 0)*
          (Y (w.B y)).2*z.product x y)
      else 0 := rfl

def amount (b : Occ w) :=
  if z.Valid b then
    if ExactFilter.hit Q ((X (z.A b)).1+(Y (z.B b)).1-data.1) then
      data.2*((X (z.A b)).2*(Y (z.B b)).2)
    else 0
  else 0

theorem raw_ne (format : p.Format) (v : Raw w) (hv : z.raw Q X Y data v ≠ 0) :
    ∃ b : Occ w, z.Valid b ∧ z.pair b = v := by
  rcases v with ⟨x,y⟩
  rw [z.raw_eq] at hv
  split at hv
  next h =>
    apply z.preimage format x y _ h.2
    · exact (z.product_binary x y).resolve_left (fun e => hv (by rw [e,Int.mul_zero,Int.mul_zero]))
    · by_cases e : ones w.v.z.n (w.E x) = w.v.z.i
      · exact e
      · exact False.elim (hv (by simp [e]))
  next => contradiction

theorem raw_value (format : p.Format) (b : Occ w) (ok : z.Valid b) :
    z.raw Q X Y data (z.pair b) = z.amount Q X Y data b := by
  obtain ⟨e,a,c⟩ := z.direct b
  rw [pair,z.raw_eq,e,a,c,(z.unpackX b).2.2.2,(z.unpackY b).2,
    ite_eq_left ok.1,z.product_one format ok,Int.mul_one,amount,ite_eq_left ok]
  simp only [(z.split b.2.1).1,and_true]

def instances (w : Parcel p) : List (Occ w) :=
  cross (List.finRange _) (cross (List.finRange _) (List.finRange _))

theorem full (w : Parcel p) : Full (instances w) :=
  (all_fin _).cross ((all_fin _).cross (all_fin _))

theorem expand (format : p.Format) :
    data.2*answer Q p.L.T.tensor (w.xs X) (w.ys Y) w.v.D z.test z.s data.1 =
      accum (instances w) (z.amount Q X Y data) := by
  have a := Suffix.expand Q p.L.T.tensor w.v.D (w.xs X) (w.ys Y) [z.record data]
  rw [probe,List.map_singleton,List.map_singleton,List.sum_singleton,List.sum_singleton] at a
  refine a.trans ?_
  have h := regroup ((all_fin _).cross (all_fin _)) (full w) (z.raw Q X Y data)
    (z.amount Q X Y data) z.Valid z.pair (z.raw_value Q X Y data format)
    (fun b bad => by rw [amount,ite_eq_right bad]) (z.raw_ne Q X Y data format)
    (fun b c hb _ he => z.injective format b c hb (congrArg Prod.fst he))
  rw [← h,accum_product _ _ (fun x y => z.raw Q X Y data (x,y))]
  simp only [xs,ys,of_fn,accum,List.map_map,Function.comp_def,raw]

end MSSC.Edition2.Dense.Target
