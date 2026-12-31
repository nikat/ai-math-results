import MSSC.FlowBase

/-!
An atomic operation takes exactly one step. The evaluator tracks bounds
on the operands touched, including indirect addresses, and on the value
written. The control instructions are handled separately.
-/
namespace MSSC.RAM.Flow

inductive Bin where
  | add | sub | mul | div

def Bin.apply : Bin → Int → Int → Int
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => (· / ·)

def Bin.op : Bin → Nat → Nat → Nat → Op
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div

inductive Single (H W : Nat) : Op → Mem → Mem → Prop where
  | literal {m : Mem} {i : Nat} {x : Int} (dst : Addr H W i) (v : Data W x) :
      Single H W (.literal i x) m (write m i x)
  | binary (b : Bin) {m : Mem} {i j k : Nat}
      (dst : Addr H W i) (arg₁ : Addr H W j) (arg₂ : Addr H W k)
      (v : Data W (b.apply (m j) (m k))) :
      Single H W (b.op i j k) m (write m i (b.apply (m j) (m k)))
  | load {m : Mem} {i j : Nat} (dst : Addr H W i) (reg : Addr H W j)
      (ptr : Addr H W (m j).toNat) (v : Data W (m (m j).toNat)) :
      Single H W (.load i j) m (write m i (m (m j).toNat))
  | store {m : Mem} {i j : Nat} (reg : Addr H W i) (src : Addr H W j)
      (ptr : Addr H W (m i).toNat) (v : Data W (m j)) :
      Single H W (.store i j) m (write m (m i).toNat (m j))

variable {H W pc i j : Nat} {p : Program} {m t : Mem} {op : Op}

theorem Single.moves (h : Single H W op m t) (code : Contains p pc [op]) :
    Moves H W p pc m (pc+1) t 1 := by
  intro s a
  have fetched := fetch code
  have sh := a.high
  have sw := a.width
  have mem := a.memEq
  have pos := a.pcEq
  have live := a.live
  simp only [run,step,live,Bool.false_eq_true,↓reduceIte,pos,fetched]
  cases h with
  | literal dst v =>
    simp only [execute,put,touch,mem,pos,live]
    exact ⟨rfl,rfl,rfl,Nat.max_le.mpr ⟨sh,dst.high⟩,
      Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨sw,dst.width⟩,v⟩⟩
  | binary b dst h₁ h₂ v =>
    cases b <;> simp only [Bin.op,execute,put,touch,mem,pos,live] <;>
      exact ⟨rfl,rfl,rfl,
        Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨sh,h₁.high⟩,h₂.high⟩,dst.high⟩,
        Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.max_le.mpr
          ⟨sw,h₁.width⟩,h₂.width⟩,dst.width⟩,v⟩⟩
  | load dst reg ptr v =>
    simp only [execute,put,touch,mem,pos,live]
    exact ⟨rfl,rfl,rfl,
        Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨sh,reg.high⟩,ptr.high⟩,dst.high⟩,
        Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.max_le.mpr
          ⟨sw,reg.width⟩,ptr.width⟩,dst.width⟩,v⟩⟩
  | store reg src ptr v =>
    simp only [execute,put,touch,mem,pos,live]
    exact ⟨rfl,rfl,rfl,
        Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨sh,reg.high⟩,src.high⟩,ptr.high⟩,
        Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.max_le.mpr
          ⟨sw,reg.width⟩,src.width⟩,ptr.width⟩,v⟩⟩

theorem jump_taken (room : Addr H W i) (le : m i ≤ 0)
    (code : Contains p pc [.jumpLE i j]) : Moves H W p pc m j m 1 := by
  intro s a
  have fetched := fetch code
  simp only [run,step,a.live,Bool.false_eq_true,↓reduceIte,a.pcEq,fetched,
    execute,touch,a.memEq,le]
  exact ⟨rfl,rfl,rfl,Nat.max_le.mpr ⟨a.high,room.high⟩,
    Nat.max_le.mpr ⟨a.width,room.width⟩⟩

theorem jump_fall (room : Addr H W i) (gt : 0 < m i)
    (code : Contains p pc [.jumpLE i j]) : Moves H W p pc m (pc+1) m 1 := by
  intro s a
  have fetched := fetch code
  simp only [run,step,a.live,Bool.false_eq_true,↓reduceIte,a.pcEq,fetched,
    execute,touch,a.memEq,Int.not_le.mpr gt]
  exact ⟨rfl,rfl,rfl,Nat.max_le.mpr ⟨a.high,room.high⟩,
    Nat.max_le.mpr ⟨a.width,room.width⟩⟩

end MSSC.RAM.Flow
