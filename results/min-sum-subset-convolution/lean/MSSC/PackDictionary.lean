import MSSC.PackDictionaryLookup

/-! Build once, then query any key in the resulting scope. The
relative order of different payloads may change. Multiplicity is exact. -/
namespace MSSC.Edition2.Sort
open RAM RAM.Flow

variable {I : Type} {S : Scope I} {base width key payload H : I → Nat}
    {xs ys : I → List Nat}

theorem records_of_stored (addr : Reads S base)
    (count : Reads S (fun i => (xs i).length)) (cap : Poly S.n width)
    (ok : ∀ i, base i + (xs i).length ≤ S.h i)
    (live : ∀ i, Stored (S.data i) (base i) (xs i))
    (bound : ∀ i x, x ∈ xs i → x < 2^width i) : Records S xs := by
  refine ⟨count,?_⟩
  intro U D q h j r lt
  have eq (t) : D.data t (base (q t)+j t) = ((xs (q t))[j t]'(lt t) : Int) := by
    rw [h.data]
    exact live _ _ _
  have extent (t) : base (q t)+j t < D.h t := by
    rw [h.high]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (lt t) _) (ok _)
  have size : Short D.n (fun t => D.data t (base (q t)+j t)) := by
    apply short_of_power (cap.view h)
    intro t
    rw [eq,Int.natAbs_natCast]
    exact Nat.le_of_lt (bound _ _ (List.getElem_mem (lt t)))
  exact (((addr.view h).add r).load extent size).congr fun t => by
    simp [eq,List.getElem?_eq_getElem (lt t)]

theorem lookup_records (addr : Reads S base)
    (count : Reads S (fun i => (xs i).length)) (cap : Poly S.n width)
    (ok : ∀ i, base i + (xs i).length ≤ S.h i)
    (live : ∀ i, Stored (S.data i) (base i) (xs i))
    (bound : ∀ i x, x ∈ xs i → x < 2^width i)
    (sorted : ∀ i, (xs i).Pairwise (· ≤ ·))
    (target : Reads S key) (field : Reads S payload) (small : Poly S.n payload) :
    Records S (fun i => lookup (xs i) (key i) (payload i)) := by
  refine ⟨(read_interval addr target count cap ok live bound sorted field small).congr
    (fun _ => (lookup_size ..).symm),?_⟩
  intro U D q h j r lt
  have stride := (Reads.const S 2).power field small
  have left := read_lower addr (target.mul stride) count cap ok live bound sorted
  have a := records_of_stored addr count cap ok live bound
  have rd := a.get h ((left.view h).add r) (fun i => lookup_bound (lt i))
  exact (rd.mod (stride.view h)).congr fun i => (lookup_get (sorted _) (lt i)).symm

def Lookup (S : Scope I) (ys : I → List Nat) : Prop :=
  ∀ {U : Type} {D : Scope U} {q : U → I}, View S D q →
    ∀ {target payload : U → Nat}, Reads D target → Reads D payload → Poly D.n payload →
      Records D (fun i => lookup (ys (q i)) (target i) (payload i))

theorem prepare_lookup (gen : Records S xs) (bits : Reads S width) (cap : Poly S.n width)
    (bound : ∀ i x, x ∈ xs i → x < 2^width i)
    (base : Reads S S.h) (room : ∀ i, S.h i + 2*(xs i).length+1 ≤ H i) :
    ∃ (ys : I → List Nat) (mem : I → Mem),
      Write (S.grow H) mem (fun i => (xs i).length) ∧
      (∀ i, (xs i).Perm (ys i) ∧ (ys i).Pairwise (· ≤ ·) ∧ Stored (mem i) (S.h i) (ys i)) ∧
      (∀ i j, j < S.h i ∨ S.h i + 2*(xs i).length+1 ≤ j → mem i j = S.data i j) ∧
      Lookup ((S.grow H).update mem) ys := by
  obtain ⟨ys,mem,w,good,frame⟩ := prepare gen bits cap bound base room
  refine ⟨ys,mem,w,good,frame,?_⟩
  intro U D q h target payload rd field small
  have ext : Extends S D q :=
    ⟨h.var,h.arg,h.size,fun i => by
      rw [h.high]; change S.h (q i) ≤ H (q i); have := room (q i); omega,
     fun i j lt => (congrFun (h.data i) j).trans (frame _ _ (.inl lt))⟩
  have count : Reads D (fun i => (ys (q i)).length) :=
    (gen.count.grow ext).congr fun i => (good (q i)).1.length_eq
  have poly : Poly D.n (fun i => width (q i)) := Poly.view (S:=(S.grow H).update mem) cap h
  apply lookup_records (xs:=fun i => ys (q i)) (base.grow ext) count poly _ _ _
    (fun i => (good (q i)).2.1) rd field small
  · intro i
    rw [h.high,← (good (q i)).1.length_eq]
    change S.h (q i)+(xs (q i)).length ≤ H (q i)
    have := room (q i)
    omega
  · intro i
    rw [h.data]
    exact (good _).2.2
  · intro i x hx
    exact bound _ x ((good _).1.mem_iff.mpr hx)

end MSSC.Edition2.Sort
