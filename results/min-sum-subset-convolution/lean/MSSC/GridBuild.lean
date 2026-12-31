import MSSC.GridImage

/-! Execute a five-word header and supply a complete histogram source.
The two output registers are parameters of the fixed code. -/
namespace MSSC.RAM.Flow.GridK
open Kron HistK SweepK

variable {p q n H W a b z h L w y x u v r k s d V : Nat} {m t : Mem}
    {xs ys : List (Nat × Nat)} {P : Nat × Nat → Nat × Nat → Point p n}
    {e f : Nat × Nat}

variable {sp len : Nat} {G : Grid p n} {F : Grid q n}

def build (sp len : Nat) := Cmd.seq (read sp len) fill

theorem build_eval (zero : m 2 = 0) (one : m 3 = 1) (ptr : m 22 = h)
    (lo : 80 ≤ h) (last : Addr H W (h+5)) (tape : QuotaK.Tape m h G.header)
    (rd : Image H W L w y m G)
    (hs : 4 ≤ sp ∧ sp ≤ 7) (hl : 4 ≤ len ∧ len ≤ 7) (ne : sp ≠ len) :
    ∃ t, Eval H W (build sp len) m t G.work ∧ t 22 = ↑(h+5 : Nat) ∧
      Source t H W G.z sp len L w G.items ∧
      (∀ j, j ≠ sp → j ≠ len → (j < 11 ∨ 22 < j) →
        (j < G.z ∨ G.stop ≤ j) → t j = m j) := by
  have la := rd.la
  have lb := rd.lb
  have sa := rd.sa
  have sb := rd.sb
  have out := rd.out
  have far := rd.far
  unfold Grid.stop at far
  obtain ⟨s,ev,next,head,count,inner,num,dst,start,size,fr⟩ :=
    read_eval ptr one zero tape lo last (far.down (by omega)) (far.down (by omega))
      far hs hl ne
  have fixed (j : Nat) (hj : j < 4 ∨ 80 ≤ j) :=
    fr j (by omega) (by omega) (by omega) (by omega)
  have ready := rd.change (t:=s) (fun j hj => fixed j (.inr (rd.range hj).1))
  obtain ⟨t,run,stream,save⟩ := fill_eval
    ((fixed 2 (by decide)).trans zero) ((fixed 3 (by decide)).trans one)
    head count inner num dst la lb (by omega) (by omega) far ready.left ready.right ready.fit
    (fun e he f hf => (ready.valid e he f hf).change out (fun _ _ _ => rfl))
  have low (j : Nat) (hj : j ≤ 7 ∨ j = 22) := save j (by omega) (.inl (by omega))
  have charge : G.work = 12 + (16*(G.xs.length*G.ys.length)+10*G.xs.length+1) := by
    unfold Grid.work; omega
  rw [charge]
  refine ⟨_,ev.seq run,(low 22 (by decide)).trans next,
    ⟨(low sp (by omega)).trans start,by rw [Grid.size]; exact (low len (by omega)).trans size,
      by omega,by rw [Grid.size]; exact far,stream,rd.sound⟩,?_⟩
  intro j nj nk hj hr
  exact (save j (by omega) hr).trans (fr j (by omega) nj nk (by omega))

end MSSC.RAM.Flow.GridK
