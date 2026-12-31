import MSSC.ScorePrepend

/-! Count the current moving pool first. A rejected candidate need
not run the genuine counter or any of the future moving counters. -/
namespace MSSC.RAM.Flow.ScoreK
open Joint ExactFilter

variable {H W T D Q M u A N B d p j x : Nat} {m v t s : Mem} {R : Nat → Prop}
  {P g : Pool} {ps : List Pool} {c : Cmd} {reader : Nat → Cmd}

def body (c : Cmd) (reader : Nat → Cmd) (j : Nat) :=
  Cmd.seq (reader j) (gate (prepend c reader j) (j+1))

def price (j T : Nat) := T+(j+1)*(T+3+5)+10

def result (D A M Q : Nat) (g P : Pool) (ps : List Pool) : Int :=
  selectedValue 0 D A M Q P (g::ps)

theorem reorder : 0+sum D Q (P::g::ps) = sum D Q (g::P::ps) := by
  simp only [sum_cons,Nat.zero_add]
  rw [Nat.add_left_comm]

theorem result_eq :
    result D A (M*u) (Q*p) g P ps = Exact.score (capped D A (M*u) Q g P ps p) := by
  rw [capped_eq,test,result,selectedValue,reorder]
  split <;> rfl

theorem result_fits (regs : Addr H W 79) (total : Data W ↑(sum D Q (g::P::ps))) :
    Data W (result D A M Q g P ps) := by
  rw [result,selectedValue,reorder]
  split
  · exact total
  · exact (regs.down (j:=1) (by decide)).width

theorem body_eval
    (first : M*u*count Q P ≤ A*P.cap → Reader (.seq reload c) false g Q H W (T+3) R s)
    (jobs : Readers reader Q H W T R s (P::ps))
    (clean : Quiet R) (entry : Anchor R s m) (z : m 2 = 0) (one : m 3 = 1)
    (modulus : m 46 = Q) (denom : m 63 = D) (acc : m 54 = 0)
    (scale : m 61 = M) (factor : m 58 = u) (allow : m 62 = A)
    (regs : Addr H W 79) (dd : Data W (D : Int)) (total : Data W ↑(sum D Q (g::P::ps)))
    (dm : Data W ↑(M*u : Nat)) (dn : Data W ↑(M*u*count Q P : Nat))
    (da : Data W ↑(A*P.cap : Nat)) :
    ∃ t l, l ≤ price ps.length T ∧ Eval H W (body c reader ps.length) m t l ∧
      t 54 = result D A (M*u) Q g P ps ∧ Frame R m t := by
  obtain ⟨now,rest⟩ := jobs
  obtain ⟨v,l,time,ev,z',o',cnt,cap,same,fr⟩ := now m entry z one modulus (by simp)
  have low (i : Nat) (hi : i = 46 ∨ 56 ≤ i ∧ i ≤ 63) := fr i (by unfold kept; omega)
  rw [← reorder] at total
  obtain ⟨t,j,bound,done,out,last⟩ := gate_eval (x:=0) (ps:=g::ps)
    (reader:=prepend c reader ps.length) (T:=T+3) (fun ok => insert (first ok) rest)
    clean (entry.after fr) z' o' ((low 46 (by decide)).trans modulus)
    ((low 63 (by decide)).trans denom) (same.trans acc)
    ((low 61 (by decide)).trans scale) ((low 58 (by decide)).trans factor)
    ((low 62 (by decide)).trans allow) cnt cap regs dd total dm dn da
  rw [List.length_cons] at bound
  exact ⟨_,_,by unfold price; omega,ev.seq done,out,fr.trans last⟩

end MSSC.RAM.Flow.ScoreK
