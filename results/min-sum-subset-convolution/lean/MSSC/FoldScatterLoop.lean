import MSSC.FoldScatterStep

/-! The scatter invariant identifies the destination with the fold of
the exact prefix already visited. Each row is fetched in increasing
index order, and a single step changes only its residue cell. -/
namespace MSSC.RAM.Flow.FoldK

open Kron Cyclic

def scatterLoop (r : Nat) : Cmd := .loop 10 2 (scatterStep r)

structure ScatterRegs (m : Mem) (d Q s y : Nat) : Prop where
  zero : m 2 = 0
  one : m 3 = 1
  src : m 26 = s
  dst : m 27 = y
  digits : m 31 = d
  modulus : m 32 = Q

variable {r d k Q H W s y : Nat} {m : Mem}

theorem ScatterRegs.frame {t : Mem} (h : ScatterRegs m d Q s y)
    (same : ∀ j, scatterKeep j → j < 64 → t j = m j) : ScatterRegs t d Q s y :=
  ⟨(same 2 (by unfold scatterKeep; decide) (by decide)).trans h.zero,
   (same 3 (by unfold scatterKeep; decide) (by decide)).trans h.one,
   (same 26 (by unfold scatterKeep; decide) (by decide)).trans h.src,
   (same 27 (by unfold scatterKeep; decide) (by decide)).trans h.dst,
   (same 31 (by unfold scatterKeep; decide) (by decide)).trans h.digits,
   (same 32 (by unfold scatterKeep; decide) (by decide)).trans h.modulus⟩

theorem row_index {xs zs : List (Word (size r) d)} {z : Word (size r) d}
    (order : xs ++ z :: zs = outputWords r d) : (index z).val = xs.length := by
  have lt : xs.length < (xs ++ z :: zs).length := by simp
  have got := List.getElem_of_eq order lt
  simp only [List.getElem_append_right (Nat.le_refl _),Nat.sub_self,List.getElem_cons_zero,
    outputWords,List.getElem_ofFn] at got
  rw [got,index_unindex]

def partialSums (pos : 0 < Q) (a : Grid (size r) d) (xs : List (Word (size r) d)) :
    Vector Int Q := xs.foldl (addAt pos a) (Vector.replicate Q 0)

theorem partialSums_step (pos : 0 < Q) (a : Grid (size r) d) (xs : List (Word (size r) d))
    (z : Word (size r) d) (i : Fin Q) :
    (partialSums pos a (xs ++ [z]))[i.val] =
      if value r z % Q = i.val then (partialSums pos a xs)[i.val] + read (size r) d a z
      else (partialSums pos a xs)[i.val] := by
  unfold partialSums
  rw [List.foldl_append,List.foldl_cons,List.foldl_nil,addAt]
  simp only [Vector.getElem_set]
  split
  · next e => simp [e]
  · rfl

theorem scatterLoop_eval {a : Grid (size r) d} {xs zs : List (Word (size r) d)}
    (pos : 0 < Q) (radix : 0 < r)
    (far : 64 ≤ s) (far' : 64 ≤ y) (sep : s+(size r)^d ≤ y ∨ y+Q ≤ s)
    (last : Addr H W (s+(size r)^d)) (last' : Addr H W (y+Q))
    (dim : size r ≤ 2^k) (fits : Q ≤ 2^k) (bits : 4*k*(d+1)+d+20 ≤ W)
    (rows : ∀ z, Data W (read (size r) d a z))
    (sums : ∀ us : List (Word (size r) d), us.Sublist (outputWords r d) →
      ∀ i : Fin Q, Data W ((partialSums pos a us)[i.val]))
    (order : xs ++ zs = outputWords r d)
    (reg : ScatterRegs m d Q s y) (cnt : m 10 = ↑zs.length) (idx : m 30 = ↑xs.length)
    (source : ∀ z, m (s+(index z).val) = read (size r) d a z)
    (dest : ∀ i : Fin Q, m (y+i.val) = (partialSums pos a xs)[i.val]) :
    ∃ t, Eval H W (scatterLoop r) m t (zs.length*(10*d+22)+1) ∧
      (∀ i : Fin Q, t (y+i.val) = (scatter pos a)[i.val]) ∧
      (∀ j, scatterKeep j → (j < y ∨ y+Q ≤ j) → t j = m j) := by
  induction zs generalizing m xs with
  | nil =>
    rw [List.append_nil] at order
    subst xs
    refine ⟨m,?_,dest,fun _ _ _ => rfl⟩
    rw [List.length_nil,Nat.zero_mul]
    exact .done (last.down (by omega)) (by simp [cnt])
  | cons z zs ih =>
    have eq := row_index order
    have next : (xs ++ [z]) ++ zs = outputWords r d := by simp [order]
    have now : xs.Sublist (outputWords r d) := order ▸ List.sublist_append_left xs (z :: zs)
    have after : (xs ++ [z]).Sublist (outputWords r d) :=
      next ▸ List.sublist_append_left (xs ++ [z]) zs
    have le := congrArg List.length order
    rw [List.length_append,List.length_cons,outputWords_length] at le
    let i : Fin Q := ⟨value r z % Q,Nat.mod_lt _ pos⟩
    have old : m (y+value r z%Q) = (partialSums pos a xs)[i.val] := dest i
    have update : (partialSums pos a (xs ++ [z]))[i.val] =
        m (y+value r z%Q) + m (s+(index z).val) := by
      rw [partialSums_step,ite_eq_left (show value r z % Q = i.val from rfl),old,source]
    have newData : Data W (m (y+value r z%Q) + m (s+(index z).val)) := by
      rw [← update]
      exact sums _ after i
    obtain ⟨u,step,uc,ui,cell,frame⟩ := scatterStep_eval (l:=zs.length) z pos radix reg.one
      cnt reg.src reg.dst (by rw [eq]; exact idx) reg.digits reg.modulus far far' last last'
      (by omega) dim fits bits (by rw [source]; exact rows z)
      (by rw [old]; exact sums _ now i) newData
    have ur : ScatterRegs u d Q s y := reg.frame (fun j hj lo => frame j hj (by omega))
    have source' (v : Word (size r) d) : u (s+(index v).val) = read (size r) d a v := by
      have lt := (index v).isLt
      have lt' := Nat.mod_lt (value r z) pos
      exact (frame _ (by unfold scatterKeep; omega) (by omega)).trans (source v)
    have dest' (j : Fin Q) : u (y+j.val) = (partialSums pos a (xs ++ [z]))[j.val] := by
      rw [partialSums_step]
      split
      · next same =>
        rw [same] at cell
        rw [cell,dest,source]
      · next ne =>
        exact (frame _ (by unfold scatterKeep; omega) (by omega)).trans (dest j)
    have ui' : u 30 = ↑(xs ++ [z]).length := by simp [ui,eq]
    obtain ⟨t,tail,ans,keep⟩ := ih next ur uc ui' source' dest'
    refine ⟨t,?_,ans,?_⟩
    · rw [List.length_cons,Nat.succ_mul,
        show zs.length*(10*d+22)+(10*d+22)+1 =
          1+(10*d+20)+1+(zs.length*(10*d+22)+1) by omega]
      exact .again (last.down (by omega)) (by rw [cnt,List.length_cons]; omega) step
        (last.down (by omega)) (Int.le_of_eq ur.zero) tail
    · intro j hj out
      have lt := Nat.mod_lt (value r z) pos
      exact (keep j hj out).trans (frame j hj (by omega))

end MSSC.RAM.Flow.FoldK
