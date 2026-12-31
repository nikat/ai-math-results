import MSSC.PackPoly

/-! A scalar expression compiles to a single finite command. Its
scratch registers are placed between a protected register prefix
and the logical array. The prefix and array survive every read.
The array offset is a compile-time constant. -/
namespace MSSC.Edition2
open RAM RAM.Flow

variable {I J : Type}

structure Scope (I : Type) where
  n : I → Nat
  h : I → Nat
  data : I → Mem
  Vars : Type
  arg : I → Vars → Int

structure Ports (S : Scope I) where
  get : S.Vars → Nat
  r : Nat
  low : ∀ j, get j < r

variable {S : Scope I}

def Ports.up (P : Ports S) (k : Nat) : Ports S :=
  ⟨P.get,P.r+k,fun j => Nat.lt_of_lt_of_le (P.low j) (Nat.le_add_right ..)⟩

structure Source (P : Ports S) (b : Nat) (x : I) (m : Mem) : Prop where
  regs : ∀ j, m (P.get j) = S.arg x j
  heap : ∀ j, m (b+j) = S.data x j

def Keep (r b : Nat) (m t : Mem) := ∀ j, j < r ∨ b ≤ j → t j = m j

variable {P : Ports S} {x : I} {r b : Nat} {m u t : Mem}

theorem Keep.trans (h : Keep r b m u) (g : Keep r b u t) : Keep r b m t :=
  fun j hj => (g j hj).trans (h j hj)

theorem Keep.lower {l : Nat} (h : Keep r b m u) (le : l ≤ r) : Keep l b m u :=
  fun j hj => h j (by omega)

theorem Keep.save {j : Nat} (lo : r ≤ j) (hi : j < b) (v : Int) :
    Keep r b m (write m j v) :=
  fun _ h => write_other (by omega) m v

theorem Source.kept (h : Source P b x m) (g : Keep P.r b m t) : Source P b x t :=
  ⟨fun j => (g _ (.inl (P.low j))).trans (h.regs j),
   fun j => (g _ (.inr (Nat.le_add_right ..))).trans (h.heap j)⟩

theorem Source.up (h : Source P b x m) (k : Nat) : Source (P.up k) b x m :=
  ⟨h.regs,h.heap⟩

def Computes (P : Ports S) (b : Nat) (v : I → Int) (c : Cmd) (W : I → Nat) :=
  ∀ x, Data (W x) (v x) ∧ ∀ m, Source P b x m →
    ∃ t l, l ≤ W x ∧ Eval (b+S.h x) (W x) c m t l ∧
      Keep P.r b m t ∧ t P.r = v x

def Read (S : Scope I) (v : I → Int) : Prop :=
  ∀ (P : Ports S), ∃ R, P.r < R ∧ ∀ b, R ≤ b →
    ∃ (c : Cmd) (W : I → Nat), Poly S.n W ∧ Computes P b v c W

def Reads (S : Scope I) (v : I → Nat) := Read S (fun x => v x)

theorem Read.congr {v w : I → Int} (a : Read S v) (h : ∀ x, v x = w x) : Read S w :=
  (funext h : v = w) ▸ a

theorem Read.literal (S : Scope I) (k : Int) : Read S (fun _ => k) := by
  intro P
  refine ⟨P.r+1,by omega,fun b hb => ⟨.op (.literal P.r k),fun _ => word k+b+2,
    Poly.const _ _,?_⟩⟩
  intro x
  have fit : Data (word k+b+2) k := by change word k ≤ _; omega
  have reg : Addr (b+S.h x) (word k+b+2) P.r := reg_room (by omega) hb
  exact ⟨fit,fun m _ => ⟨_,1,by dsimp; omega,.op (.literal reg fit),
    Keep.save (Nat.le_refl _) hb _,write_same ..⟩⟩

theorem Read.argument (j : S.Vars) (small : Short S.n (fun x => S.arg x j)) :
    Read S (fun x => S.arg x j) := by
  intro P
  refine ⟨P.r+1,by omega,fun b hb =>
    ⟨.seq (.op (.literal P.r 0)) (.op (.add P.r P.r (P.get j))),
    fun x => word (S.arg x j)+(b+2),Poly.add small (Poly.const _ _),?_⟩⟩
  intro x
  let W := word (S.arg x j)+(b+2)
  have fit : Data W (S.arg x j) := Nat.le_add_right ..
  have reg : Addr (b+S.h x) W P.r := reg_room (Nat.le_add_left ..) hb
  have inp : Addr (b+S.h x) W (P.get j) := reg.down (Nat.le_of_lt (P.low j))
  refine ⟨fit,?_⟩
  intro m hm
  let a := write m P.r 0
  have zero : Data W 0 := by change 2 ≤ W; unfold W; omega
  have val : Bin.apply .add (a P.r) (a (P.get j)) = S.arg x j := by
    simp [Bin.apply,a,write_other (Nat.ne_of_lt (P.low j)),hm.regs]
  refine ⟨_,1+1,by dsimp; omega,.seq (.op (.literal reg zero))
    (.op (.binary .add reg reg inp (by rw [val]; exact fit))),?_,?_⟩
  · exact (Keep.save (Nat.le_refl _) hb _).trans (Keep.save (Nat.le_refl _) hb _)
  · exact (write_same ..).trans val

end MSSC.Edition2
