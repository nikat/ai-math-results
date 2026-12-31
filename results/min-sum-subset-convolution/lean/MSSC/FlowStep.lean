import MSSC.FlowScatter

namespace MSSC.RAM.Flow

variable {H W i j u v : Nat} {m : Mem} {x : Int}

theorem Addr.down (h : Addr H W i) (le : j ≤ i) : Addr H W j := by
  have hl : j.log2 ≤ i.log2 := by
    by_cases z : j = 0
    · simp [z]
    · exact (Nat.le_log2 (by omega : i ≠ 0)).mpr (Nat.le_trans (Nat.log2_self_le z) le)
  exact ⟨Nat.le_trans (Nat.succ_le_succ le) h.high,
    Nat.le_trans (Nat.add_le_add_right hl _) h.width⟩

theorem Addr.data (h : Addr H W i) : Data W (i : Int) := h.width

theorem Eval.load (a : Addr H W i) (b : Addr H W j) (r : Addr H W u)
    (val : Data W x) (src : m j = u) (eq : m u = x) :
    Eval H W (.op (.load i j)) m (write m i x) 1 := by
  have hu : (m j).toNat = u := by simp [src]
  have ha : Addr H W (m j).toNat := hu.symm ▸ r
  have he : m (m j).toNat = x := by rw [hu,eq]
  have hv : Data W (m (m j).toNat) := he.symm ▸ val
  have h : Single H W (.load i j) m (write m i (m (m j).toNat)) := .load a b ha hv
  rw [he] at h
  exact .op h

theorem Eval.store (a : Addr H W i) (b : Addr H W j) (r : Addr H W u)
    (val : Data W x) (dst : m i = u) (eq : m j = x) :
    Eval H W (.op (.store i j)) m (write m u x) 1 := by
  have hu : (m i).toNat = u := by simp [dst]
  have ha : Addr H W (m i).toNat := hu.symm ▸ r
  have hv : Data W (m j) := eq.symm ▸ val
  have h : Single H W (.store i j) m (write m (m i).toNat (m j)) := .store a b ha hv
  rw [hu,eq] at h
  exact .op h

theorem Eval.binary (b : Bin) (a : Addr H W i) (r : Addr H W u) (s : Addr H W v)
    (val : Data W x) (eq : b.apply (m u) (m v) = x) :
    Eval H W (.op (b.op i u v)) m (write m i x) 1 := by
  have hv : Data W (b.apply (m u) (m v)) := eq.symm ▸ val
  have h := Single.binary b (m:=m) a r s hv
  rw [eq] at h
  exact .op h

namespace Scatter
variable {n ptr dst : Nat} {c : Int} {xs : List Entry}

theorem body_eval (h : Header m (n+1) ptr)
    (str : Stream m ptr ((dst,c)::xs)) (far : 8 < dst) (lo : dst < ptr)
    (last : Addr H W (ptr+2)) (count : Addr H W n) (dc : Data W c)
    (old : Data W (m dst)) (sum : Data W (m dst+c)) :
    Eval H W body m (updated m n ptr dst c) 8 := by
  have a₃ : Addr H W 3 := last.down (by omega)
  have a₄ : Addr H W 4 := last.down (by omega)
  have a₅ : Addr H W 5 := last.down (by omega)
  have a₆ : Addr H W 6 := last.down (by omega)
  have a₇ : Addr H W 7 := last.down (by omega)
  have a₈ : Addr H W 8 := last.down (by omega)
  have ad : Addr H W dst := last.down (by omega)
  have ah : Addr H W (ptr+1) := last.down (by omega)
  have ap : Addr H W ptr := last.down (by omega)
  rw [Stream] at str
  have h₁ := Eval.load a₆ a₅ ap ad.data h.cursor str.1
  let m₁ := write m 6 dst
  have h₂ := Eval.binary .add (m:=m₁) a₅ a₅ a₃ ah.data (by
    simp [m₁,write,Bin.apply,h.cursor,h.one])
  let m₂ := write m₁ 5 ((ptr+1 : Nat) : Int)
  have h₃ := Eval.load (m:=m₂) a₇ a₅ ah dc (by simp [m₂]) (by
    simp [m₂,m₁,write,show ptr+1 ≠ 5 by omega,show ptr+1 ≠ 6 by omega,str.2.1])
  let m₃ := write m₂ 7 c
  have h₄ := Eval.binary .add (m:=m₃) a₅ a₅ a₃ last.data (by
    simp [m₃,m₂,m₁,write,Bin.apply,h.one] <;> omega)
  let m₄ := write m₃ 5 ((ptr+2 : Nat) : Int)
  have h₅ := Eval.load (m:=m₄) a₈ a₆ ad old (by simp [m₄,m₃,m₂,m₁,write]) (by
    simp [m₄,m₃,m₂,m₁,write,show dst ≠ 5 by omega,show dst ≠ 6 by omega,
      show dst ≠ 7 by omega])
  let m₅ := write m₄ 8 (m dst)
  have h₆ := Eval.binary .add (m:=m₅) a₈ a₈ a₇ sum (by
    simp [m₅,m₄,m₃,write,Bin.apply])
  let m₆ := write m₅ 8 (m dst+c)
  have h₇ := Eval.store (m:=m₆) a₆ a₈ ad sum
    (by simp [m₆,m₅,m₄,m₃,m₂,m₁,write]) (by simp [m₆])
  let m₇ := write m₆ dst (m dst+c)
  have h₈ := Eval.binary .sub (m:=m₇) a₄ a₄ a₃ count.data (by
    simp [m₇,m₆,m₅,m₄,m₃,m₂,m₁,write,Bin.apply,show 4 ≠ dst by omega,
      show 3 ≠ dst by omega,h.count,h.one])
  exact h₁.seq (h₂.seq (h₃.seq (h₄.seq (h₅.seq (h₆.seq (h₇.seq h₈))))))

end Scatter
end MSSC.RAM.Flow
