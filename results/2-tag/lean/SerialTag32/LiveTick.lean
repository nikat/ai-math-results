import SerialTag32.LivePass

/-! Space is the maximum literal word length along a run, counting
the entire queue even between instruction, byte or symbol boundaries. -/
namespace SerialTag32.Live
open Space Packet

structure Segment (B n : Nat) (u v : Word) : Prop extends Quiet n u v where
  bound : ∀ i < n, (run i u).length ≤ B

def Through (B : Nat) (u v : Word) := ∃ n, Segment B n u v
def Forward (B : Nat) (u v : Word) := ∃ n, 0 < n ∧ Segment B n u v
def Forever (B : Nat) (u : Word) := ∀ i, (run i u).length ≤ B

variable {B n l : Nat} {u v w : Word}

theorem Segment.trans (a : Segment B n u v) (b : Segment B l v w) :
    Segment B (n+l) u w := by
  refine ⟨a.toQuiet.trans b.toQuiet,?_⟩
  intro i h
  by_cases e : i < n
  · exact a.bound _ e
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt e)
  rw [run_add,a.finish];exact b.bound _ (by omega)

theorem Segment.zero (B : Nat) (u : Word) : Segment B 0 u u :=
  ⟨.zero _,by simp⟩

theorem Segment.endAt (a : Segment B n u v) (b : Forever B v) : Forever B u := by
  intro i
  by_cases e : i < n
  · exact a.bound _ e
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt e)
  rw [run_add,a.finish];exact b _

theorem Segment.mono {A : Nat} (a : Segment A n u v) (h : A ≤ B) : Segment B n u v :=
  ⟨a.toQuiet,fun i hi => Nat.le_trans (a.bound i hi) h⟩

theorem Forward.trans (a : Forward B u v) (b : Forward B v w) : Forward B u w := by
  obtain ⟨i,t,p⟩ := a;obtain ⟨j,_,q⟩ := b
  exact ⟨i+j,by omega,p.trans q⟩

theorem Span.forward {a : Nat} (h : Span a u v) (b : (1+2*a)*u.length ≤ B) : Forward B u v := by
  obtain ⟨i,t,k,p⟩ := h
  refine ⟨i,t,p,?_⟩
  intro j hj
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at b
  have := rise u j;omega

theorem erase (xs : List Item) (h : 3*(frame xs).length ≤ B) : Forever B (frame xs) := by
  intro j
  by_cases e : j ≤ (frame xs).length
  · have := rise (frame xs) j;omega
  have pos : 0 < (frame xs).length := by rw [frame_length];omega
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt (by omega : ¬j < (frame xs).length))
  rw [show j=1+((frame xs).length-1)+l by omega,run_add,run_add]
  change (run l (run _ (advance (frame xs)))).length ≤ B
  rw [(erasure xs).finish,forever_E,List.length_singleton];omega

theorem body_len (cs : List Cell) : (body cs).length ≤ 3*cs.length := by
  induction cs with
  | nil => simp [body]
  | cons c cs ih =>
    cases c <;> rename_i b <;> cases b <;> simp [body] <;> omega

def budget (k x : Nat) := 512 * (2^(23+k)+x+1)

theorem tick_size (k : Nat) (code : Plan) (j i : Nat) {bs : Banks} (hv : Valid bs)
    (h : Bool) : (atBit k code j i bs h).raw.length ≤ 3*(2^(23+k)+dataSize bs)+2 := by
  have a := body_len (mount (wave k code) (width*j+i) (2^(23+k)) bs).cells
  rw [cells _ _ _ _ (fitsClock k hv)] at a
  cases h <;> simp only [atBit,station,State.raw,work,List.length_cons,ite_true,ite_false,Bool.false_eq_true] <;> omega

theorem tick (k : Nat) (code : Plan) (j i : Nat) {bs : Banks} (hv : Valid bs)
    (h : Bool) {s : State} (e : (atBit k code j i bs h).tick = some s)
    {x : Nat} (cap : dataSize bs ≤ x) :
    Forward (budget k x) (atBit k code j i bs h).raw s.raw :=
  (tick_some e).forward (by have := tick_size k code j i hv h;unfold budget;omega)

theorem stop (k : Nat) (code : Plan) (j i : Nat) {bs : Banks} (hv : Valid bs)
    (h : Bool) (e : (atBit k code j i bs h).tick = none)
    {x : Nat} (cap : dataSize bs ≤ x) : Forever (budget k x) (atBit k code j i bs h).raw := by
  obtain ⟨xs,sp,_⟩ := tick_none e
  have z := tick_size k code j i hv h
  obtain ⟨a,_,t,l⟩ := sp
  have v := rise (atBit k code j i bs h).raw a
  rw [l.finish] at v
  apply Segment.endAt (n:=a) (v:=frame xs)
  · exact ⟨l,fun r hj => by have := rise (atBit k code j i bs h).raw r;unfold budget;omega⟩
  · apply erase;unfold budget;omega

end SerialTag32.Live
