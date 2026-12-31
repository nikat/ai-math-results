import MSSC.PayKeyFrame
import MSSC.PayEmit

/-! Visit structural keys in descending order. Each group is appended
before the next group reuses the sorting workspace. The output tape
is a permutation of the ascending enumeration, including duplicates. -/
namespace MSSC.RAM.Flow.PayK
open Covering Covering.Tier AxisK

variable {n β k q Q d b H W r : Nat} {f g h : Table n} {m : Mem}
  (s : Plan n) (u : Mask.Addr s.D.bits)

def keySlice (β k q : Nat) (pos : 0 < Q) (f g h : Table n) (r : Nat) :=
  (List.range r).flatMap (expected s u β k q pos f g h)

theorem keySlice_more (pos : 0 < Q) :
    keySlice s u β k q pos f g h (r+1) =
      keySlice s u β k q pos f g h r ++ expected s u β k q pos f g h r := by
  rw [keySlice,keySlice,List.range_succ,List.flatMap_append,List.flatMap_singleton]

def keyStep := Cmd.seq KeyK.decrement emit

theorem keyStep_eval (rd : KeyK.KeyReady s u β k q Q f g h m d)
    (hk : k ≤ β) (pos : 0 < Q) (fits : Q ≤ 2^q) (bits : digits n β q+4 ≤ W)
    (one : m 3 = 1) (key : m 43 = ↑(r+1 : Nat)) (small : r < 2^n)
    (dst : m 55 = b) (lo : 135*2^n ≤ b)
    (sep : b+2*(expected s u β k q pos f g h r).length ≤ d-3)
    (far : Addr H W (KeyK.within s d)) :
    ∃ t l ds, 59*(l+2) ≤ 60*(KeyK.bound s (digits n β q) u r+2) +
        1180*(expected s u β k q pos f g h r).length ∧
      Eval H W keyStep m t l ∧ t 2 = 0 ∧ t 3 = 1 ∧ t 43 = r ∧
      t 55 = ↑(b+2*(expected s u β k q pos f g h r).length : Nat) ∧
      OrderK.PairsTape t b ds ∧ ds.Perm (expected s u β k q pos f g h r) ∧
      KeyFrame s d b (expected s u β k q pos f g h r).length m t := by
  have base := ShapeK.base_eq (s:=s) (d:=d)
  have endAt := KeyK.within_eq (s:=s) (d:=d)
  have pow := Nat.two_pow_pos n
  obtain ⟨v,ev,group,keep⟩ := KeyK.decrement_eval one key
    (far.down (by omega)) (far.down (by omega))
  have first : KeyK.Frame s d m v := fun i hi _ _ => keep _ hi.2
  obtain ⟨t,l,ds,time,run,z,o,out,tape,perm,fr⟩ :=
    emit_eval s u ⟨r,small⟩ (KeyK.carry s u rd (by omega) first) hk pos fits bits
      group ((keep _ (by decide)).trans dst) lo sep far
  refine ⟨_,_,_,?_,ev.seq run,z,o,(fr 43 (by decide) (by decide) (by omega) (by omega)).trans group,
    out,tape,perm,fun j hj ne _ off away => (fr j hj.1 ne off away).trans (keep j hj.2)⟩
  apply Nat.le_trans _ (key_price_scaled s u pos (X β k f g h s.r) (Y β k f g h s.r)
    (Z β k f g h s.r) (digits n β q) r)
  rw [show 1+l+2 = l+3 by omega]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right time 3)

def keyLoop := Cmd.loop 43 2 keyStep

theorem keyLoop_eval (rd : KeyK.KeyReady s u β k q Q f g h m d)
    (hk : k ≤ β) (pos : 0 < Q) (fits : Q ≤ 2^q) (bits : digits n β q+4 ≤ W)
    (one : m 3 = 1) (key : m 43 = r) (small : r ≤ 2^n)
    (dst : m 55 = b) (lo : 135*2^n ≤ b)
    (sep : b+2*(keySlice s u β k q pos f g h r).length ≤ d-3)
    (far : Addr H W (KeyK.within s d)) (z : m 2 = 0) :
    ∃ t l ds, 59*l ≤ 60*KeyK.work s (digits n β q) u r +
        1180*(keySlice s u β k q pos f g h r).length ∧
      Eval H W keyLoop m t l ∧ t 2 = 0 ∧ t 3 = 1 ∧
      t 55 = ↑(b+2*(keySlice s u β k q pos f g h r).length : Nat) ∧
      OrderK.PairsTape t b ds ∧ ds.Perm (keySlice s u β k q pos f g h r) ∧
      KeyFrame s d b (keySlice s u β k q pos f g h r).length m t := by
  have reg := far.down (j:=43) (by rw [KeyK.within_eq]; have := Nat.two_pow_pos n; omega)
  induction r generalizing m b with
  | zero =>
    exact ⟨m,1,[],by simp [KeyK.work,keySlice],.done reg (by simp [key]),z,one,dst,trivial,.refl _,
      fun _ _ _ _ _ _ => rfl⟩
  | succ r ih =>
    rw [keySlice_more,List.length_append] at sep ⊢
    obtain ⟨v,l,xs,time,ev,z',one',key',dst',input,px,fr⟩ :=
      keyStep_eval s u rd hk pos fits bits one key (by omega) dst lo (by omega) far
    obtain ⟨t,j,ys,lim,run,zero,unit,out,tail,py,save⟩ :=
      ih (KeyFrame.carry s u rd lo (by omega) fr) one' key' (by omega)
        dst' (by omega) (by omega) z'
    refine ⟨_,_,xs++ys,?_,.again reg (by rw [key]; omega) ev (reg.down (by decide))
      (Int.le_of_eq z') run,zero,unit,?_,?_,(px.append py).trans List.perm_append_comm,?_⟩
    · rw [KeyK.work_more]
      omega
    · rw [out]
      congr 1
      omega
    · apply pairs_append
      · apply KeyFrame.tape s (d:=d) (L:=(keySlice s u β k q pos f g h r).length) input lo (by rw [px.length_eq]; omega)
        rw [px.length_eq]
        exact save
      · rw [px.length_eq]
        exact tail
    · rw [Nat.add_comm]
      exact KeyFrame.append s fr save

end MSSC.RAM.Flow.PayK
