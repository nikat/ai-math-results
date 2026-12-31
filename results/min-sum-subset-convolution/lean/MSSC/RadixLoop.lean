import MSSC.RadixLayout

/-! A single sweep writes disjoint sets of output cells, one set
per mask. Each iteration can use the original read-only region. -/
namespace MSSC.RAM.Flow.Radix
open Butterfly

def scanLoop (c : Cmd) : Cmd := .loop 26 2 (.seq (.op (.sub 26 26 3)) c)

def Stable (j : Nat) := (j < 26 ∨ j = 32 ∨ 37 < j) ∧ j ≠ 7

structure Spec (n : Nat) where
  cells : Mask.Addr n → Nat → Prop
  val : Mask.Addr n → Nat → Int
  far : ∀ a j, cells a j → 64 ≤ j
  disjoint : ∀ a b j, cells a j → cells b j → offset a = offset b

variable {n k p q H W T r : Nat} {m t : Mem} {s : Spec n} {c : Cmd}

def Readable (s : Spec n) (m t : Mem) : Prop :=
  ∀ j, 64 ≤ j → (∀ a, ¬ s.cells a j) → t j = m j

structure Cursor (n k p q : Nat) (m : Mem) : Prop extends Base n k m where
  src : m 23 = p
  dst : m 24 = q

theorem Cursor.frame (h : Cursor n k p q m)
    (same : ∀ j, Stable j → j < 64 → t j = m j) : Cursor n k p q t :=
  ⟨h.toBase.frame (fun j hj => same j (by unfold Stable; omega) (by omega)),
    (same 23 (by unfold Stable; decide) (by decide)).trans h.src,
    (same 24 (by unfold Stable; decide) (by decide)).trans h.dst⟩

def Action (s : Spec n) (c : Cmd) (k p q H W T : Nat) (m : Mem) : Prop :=
  ∀ a : Mask.Addr n, ∀ u, Cursor n k p q u → u 26 = ↑(offset a) → Readable s m u →
    ∃ t l, l ≤ T ∧ Eval H W c u t l ∧ t 26 = ↑(offset a) ∧
      (∀ j, s.cells a j → t j = s.val a j) ∧
      (∀ j, Stable j → ¬s.cells a j → t j = u j)

theorem scanLoop_eval {u : Mem} (worker : Action s c k p q H W T m)
    (cur : Cursor n k p q u) (cnt : u 26 = r) (le : r ≤ 2^n)
    (old : Readable s m u) (reg : Addr H W 26) (num : Addr H W (2^n)) :
    ∃ t l, l ≤ r*(T+3)+1 ∧ Eval H W (scanLoop c) u t l ∧
      (∀ a, offset a < r → ∀ j, s.cells a j → t j = s.val a j) ∧
      (∀ j, Stable j → (∀ a, offset a < r → ¬s.cells a j) → t j = u j) := by
  induction r generalizing u with
  | zero =>
    refine ⟨_,1,by simp,.done reg (by rw [cnt]; decide),?_,fun _ _ _ => rfl⟩
    intro a ha
    omega
  | succ r ih =>
    obtain ⟨a,eq⟩ := offset_surj (show r < 2^n from le)
    let v := write u 26 r
    have dec := Eval.binary .sub (m:=u) reg reg (reg.down (j:=3) (by decide))
      (num.down (j:=r) (by omega)).data (by simp [Bin.apply,cnt,cur.o])
    have same (j : Nat) (hj : Stable j) : v j = u j :=
      write_other (by unfold Stable at hj; omega) _ _
    have rd : Readable s m v := fun j hj miss =>
      (same j (by unfold Stable; omega)).trans (old _ hj miss)
    obtain ⟨b,l,cost,run,rem,written,keep⟩ :=
      worker a v (cur.frame (fun j hj _ => same _ hj)) (by simp [v,eq]) rd
    have unchanged (j : Nat) (hj : Stable j) (no : ¬s.cells a j) : b j = u j :=
      (keep _ hj no).trans (same _ hj)
    have next := cur.frame (t:=b) (fun j hj h =>
      unchanged j hj (fun bad => Nat.not_le_of_lt h (s.far a j bad)))
    have prev : Readable s m b := fun j hj miss =>
      (unchanged _ (by unfold Stable; omega) (miss a)).trans (old _ hj miss)
    rw [eq] at rem
    obtain ⟨t,j,cap,ev,out,frame⟩ := ih next rem (by omega) prev
    refine ⟨_,_,?_,.again reg (by omega) (dec.seq run) (reg.down (by decide))
      (by rw [next.z]; decide) ev,?_,?_⟩
    · rw [Nat.succ_mul]; omega
    · intro i hi d cell
      by_cases early : offset i < r
      · exact out i early d cell
      have e : i = a := ix_injective (Fin.ext (show offset i = offset a by omega))
      subst i
      have hd := s.far a d cell
      rw [frame d (by unfold Stable; omega) (by
        intro i hi h
        have := s.disjoint _ _ _ cell h
        omega)]
      exact written _ cell
    · intro d hd untouched
      exact (frame d hd (fun i hi => untouched i (by omega))).trans
        (unchanged d hd (untouched a (by omega)))

end MSSC.RAM.Flow.Radix
