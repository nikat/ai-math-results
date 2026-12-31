import MSSC.MomentDense

/-! Convert an existing sparse histogram stream into a signed first
moment in place, or restore its unit weights. The keys and tensor
indices never change. Both modes use the same six-instruction step. -/
namespace MSSC.RAM.Flow.MomentK
open Kron HistK

variable {p n H W y r a b M w : Nat} {m : Mem} {v : Int} (useKey : Bool)

def factor (x : Int) := if useKey then x else 1

def setWeight (x : Point p n) : Point p n := (x.1,x.2.1,factor useKey x.2.1)

def weightStep : Cmd :=
  .seq (.op (.add 11 11 3))
  (.seq (.op (.load 13 11))
  (.seq (.op (.add 11 11 3))
  (.seq (.op (.store 11 (if useKey then 13 else 3)))
  (.seq (.op (.add 11 11 3))
        (.op (.sub 12 12 3))))))

theorem weightStep_eval (ptr : m 11 = y) (len : m 12 = ↑(r+1 : Nat)) (one : m 3 = 1)
    (key : m (y+1) = v) (lo : 80 ≤ y) (last : Addr H W (y+3)) (cnt : Addr H W r)
    (fit : Data W v) :
    ∃ t, Eval H W (weightStep useKey) m t 6 ∧ t 11 = ↑(y+3 : Nat) ∧ t 12 = r ∧
      t (y+2) = factor useKey v ∧ (∀ j, j < 11 ∨ 13 < j → j ≠ y+2 → t j = m j) := by
  have ptrR := last.down (j:=11) (by omega)
  have lenR := last.down (j:=12) (by omega)
  have valueR := last.down (j:=13) (by omega)
  have oneR := last.down (j:=3) (by omega)
  have keyR := last.down (j:=y+1) (by omega)
  have dstR := last.down (j:=y+2) (by omega)
  let s₁ := write m 11 (y+1 : Nat)
  let s₂ := write s₁ 13 v
  let s₃ := write s₂ 11 (y+2 : Nat)
  let s₄ := write s₃ (y+2) (factor useKey v)
  let s₅ := write s₄ 11 (y+3 : Nat)
  have e₁ := Eval.binary .add (m:=m) ptrR ptrR oneR keyR.data (by simp [Bin.apply,ptr,one])
  have e₂ := Eval.load (m:=s₁) valueR ptrR keyR fit (write_same ..)
    (by simp [s₁,write,show y+1 ≠ 11 by omega,key])
  have e₃ := Eval.binary .add (m:=s₂) ptrR ptrR oneR dstR.data
    (by simp [s₂,s₁,write,Bin.apply,one]; omega)
  have data : Data W (factor useKey v) := by
    cases useKey
    · exact (last.down (j:=1) (by omega)).data
    · exact fit
  have e₄ := Eval.store (m:=s₃) ptrR (last.down (j:=if useKey then 13 else 3)
    (by split <;> omega)) dstR data (write_same ..) (by cases useKey <;> simp [s₃,s₂,s₁,write,one,factor])
  have e₅ := Eval.binary .add (m:=s₄) ptrR ptrR oneR last.data
    (by simp [s₄,s₃,s₂,s₁,write,show 11 ≠ y+2 by omega,show 3 ≠ y+2 by omega,Bin.apply,one]; omega)
  have e₆ := Eval.binary .sub (m:=s₅) lenR lenR oneR cnt.data
    (by simp [s₅,s₄,s₃,s₂,s₁,write,show 12 ≠ y+2 by omega,show 3 ≠ y+2 by omega,Bin.apply,one,len])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq e₆)))),?_,write_same ..,?_,?_⟩
  · simp [s₅,write]
  · simp [s₅,s₄,write,show y+2 ≠ 11 by omega,show y+2 ≠ 12 by omega]
  · intro j hj off
    simp [s₅,s₄,s₃,s₂,s₁,write,off,show j ≠ 11 by omega,show j ≠ 12 by omega,show j ≠ 13 by omega]

def weightLoop : Cmd := .loop 12 2 (weightStep useKey)

variable {xs : List (Point p n)}

theorem weightLoop_eval (ptr : m 11 = y) (len : m 12 = xs.length)
    (z : m 2 = 0) (one : m 3 = 1) (lo : 80 ≤ y) (last : Addr H W (y+3*xs.length))
    (read : Stream m y xs) (data : ∀ e ∈ xs, Data W e.2.1) :
    ∃ t, Eval H W (weightLoop useKey) m t (8*xs.length+1) ∧
      Stream t y (xs.map (setWeight useKey)) ∧
      (∀ j, j < 11 ∨ 13 < j → j < y ∨ y+3*xs.length ≤ j → t j = m j) := by
  induction xs generalizing m y with
  | nil => exact ⟨m,.done (last.down (by omega)) (by simp [len]),trivial,fun _ _ _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨u,v,c⟩ := x
    rw [List.length_cons] at last len ⊢
    obtain ⟨idx,key,_,tail⟩ := read
    obtain ⟨s,ev,next,count,out,save⟩ := weightStep_eval useKey ptr len one key lo
      (last.down (by omega)) (last.down (by omega)) (data _ List.mem_cons_self)
    have zero := (save 2 (by decide) (by omega)).trans z
    have unit := (save 3 (by decide) (by omega)).trans one
    have rest : Stream s (y+3) xs :=
      stream_congr tail (fun j _ _ => save j (by omega) (by omega))
    obtain ⟨t,run,done,keep⟩ := ih next count zero unit (by omega) (last.down (by omega)) rest
      (fun e he => data e (List.mem_cons_of_mem _ he))
    rw [show 8*(xs.length+1)+1 = 1+6+1+(8*xs.length+1) by omega]
    refine ⟨t,.again (last.down (by omega)) (by rw [len]; omega) ev (last.down (by omega))
      (Int.le_of_eq zero) run,?_,?_⟩
    · exact ⟨(keep y (by omega) (by omega)).trans ((save y (by omega) (by omega)).trans idx),
        (keep (y+1) (by omega) (by omega)).trans ((save (y+1) (by omega) (by omega)).trans key),
        (keep (y+2) (by omega) (by omega)).trans out,done⟩
    · intro j hj away
      exact (keep j hj (by omega)).trans (save j hj (by omega))

def reweight (a b : Nat) : Cmd :=
  .seq (.op (.literal 2 0))
  (.seq (.op (.literal 3 1))
  (.seq (.op (.add 11 a 2))
  (.seq (.op (.add 12 b 2)) (weightLoop useKey))))

theorem reweight_eval (ha : 4 ≤ a ∧ a < 10) (hb : 4 ≤ b ∧ b < 10)
    (src : HistK.Source m H W y a b M w xs) (bits : w+2 ≤ W) :
    ∃ t, Eval H W (reweight useKey a b) m t (8*xs.length+5) ∧
      HistK.Source t H W y a b M w (xs.map (setWeight useKey)) ∧
      (∀ j, RingK.sizeSafe j ∨ j = 29 → j < y ∨ y+3*xs.length ≤ j → t j = m j) := by
  obtain ⟨ptr,len,lo,last,read,size,vals,_⟩ := src
  let s₁ := write m 2 0
  let s₂ := write s₁ 3 1
  let s₃ := write s₂ 11 y
  let s₄ := write s₃ 12 xs.length
  have e₁ : Eval H W (.op (.literal 2 0)) m s₁ 1 :=
    .op (.literal (last.down (by omega)) (last.down (j:=0) (by omega)).data)
  have e₂ : Eval H W (.op (.literal 3 1)) s₁ s₂ 1 :=
    .op (.literal (last.down (by omega)) (last.down (j:=1) (by omega)).data)
  have e₃ := Eval.binary .add (m:=s₂) (last.down (j:=11) (by omega)) (last.down (j:=a) (by omega))
    (last.down (j:=2) (by omega)) (last.down (j:=y) (by omega)).data
    (by simp [Bin.apply,s₂,s₁,write,show a ≠ 2 by omega,show a ≠ 3 by omega,ptr])
  have e₄ := Eval.binary .add (m:=s₃) (last.down (j:=12) (by omega)) (last.down (j:=b) (by omega))
    (last.down (j:=2) (by omega)) (last.down (j:=xs.length) (by omega)).data
    (by simp [Bin.apply,s₃,s₂,s₁,write,show b ≠ 2 by omega,show b ≠ 3 by omega,show b ≠ 11 by omega,len])
  have same (j : Nat) (hj : RingK.sizeSafe j ∨ j = 29) : s₄ j = m j := by
    unfold RingK.sizeSafe at hj
    simp [s₄,s₃,s₂,s₁,write,show j ≠ 2 by omega,show j ≠ 3 by omega,show j ≠ 11 by omega,
      show j ≠ 12 by omega]
  have rd : Stream s₄ y xs := stream_congr read (fun j _ _ => same j (by unfold RingK.sizeSafe; omega))
  obtain ⟨t,ev,out,keep⟩ := weightLoop_eval useKey (m:=s₄) (y:=y) (by simp [s₄,s₃,write])
    (write_same ..) (by simp [s₄,s₃,s₂,s₁,write]) (by simp [s₄,s₃,s₂,write]) lo last rd
    (fun x hx => Nat.le_trans (Kron.width_of_pow (vals x hx)) bits)
  have frame (j : Nat) (hj : RingK.sizeSafe j ∨ j = 29) (away : j < y ∨ y+3*xs.length ≤ j) : t j = m j :=
    (keep j (by unfold RingK.sizeSafe at hj; omega) away).trans (same j hj)
  rw [show 8*xs.length+5 = 1+(1+(1+(1+(8*xs.length+1)))) by omega]
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq ev))),?_,frame⟩
  refine ⟨(frame a (.inl (.inr (.inl ha))) (by omega)).trans ptr,?_,lo,?_,out,?_,?_,?_⟩
  · rw [List.length_map,frame b (.inl (.inr (.inl hb))) (by omega),len]
  · rwa [List.length_map]
  · rwa [List.length_map]
  · intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    exact vals e he
  · intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    cases useKey
    · exact Nat.two_pow_pos _
    · exact vals e he

end MSSC.RAM.Flow.MomentK
