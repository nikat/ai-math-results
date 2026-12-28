import SerialTag32.EcoShrink

/-! Select the correct resize and return to a clean CHECK at the
capacity chosen by the source-frame semantics. -/
namespace SerialTag32.Eco
open Source Sorting Stacks ByteMachine
variable {m C : Nat}

theorem divisibility {C : Nat} (pow : ∃ k : Nat, C = 2^k) (lb : 2 < C) :
    (∃ j, C = 4*(j+1)) ∧ (8 ≤ C → ∃ j, C = 8*(j+1)) := by
  obtain ⟨k,rfl⟩ := pow
  cases k with
  | zero => contradiction
  | succ k =>
    cases k with
    | zero => contradiction
    | succ k =>
      have pos : 0 < 2^k := Nat.two_pow_pos _
      refine ⟨⟨2^k-1,by rw [Nat.pow_succ,Nat.pow_succ];omega⟩,?_⟩
      cases k with
      | zero => intro h;contradiction
      | succ k =>
        have a := Nat.two_pow_pos k
        exact fun _ => ⟨2^k-1,by rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ];omega⟩

def atCheck (C : Nat) (i : Fin (m+1)) (t : Bool) (xs : Rows) :=
  bank (4*C) t (i,inspect xs) (stop ++ data xs)

theorem resize (p : Program (m+1)) (i : Fin (m+1)) (t : Bool)
    {v : Slots} {xs : Rows} (h : Checked C v xs) (pow : ∃ k : Nat, C = 2^k)
    (lb : 2 < C) (small : C/4 ≤ (contents v).length+2) :
    let D := adjust C (contents v).length
    ∃ t' ys, Checked D v ys ∧ Path p (atCheck C i t xs) (atCheck D i t' ys) := by
  obtain ⟨four,eight⟩ := divisibility pow lb
  dsimp only [adjust]
  split
  · next full =>
      obtain ⟨ys,a,b⟩ := grow p i t h ((checkSize h).1.mpr full) four
      exact ⟨_,ys,a,b⟩
  split
  · next low =>
      obtain ⟨ys,a,b⟩ := shrink p i t h (by omega) (eight (by omega)) pow
      exact ⟨_,ys,a,b⟩
  · exact ⟨t,xs,h,0,.here _⟩

theorem restored (C : Nat) (v : Slots) : live (place C v) = live v := by
  have a (n : Nat) (ts : List Token) :
      contents (List.replicate n none ++ ts.map some) = ts := by
    induction n with
    | zero => simp only [List.replicate_zero,List.nil_append];induction ts <;> simp [contents, *]
    | succ n ih => rw [List.replicate_succ,List.cons_append,contents,ih]
  rw [live,place,a];rfl

theorem frameBuffer {ι : Type} {f : Frame ι} (wf : well f) :
    Wide.Buffer (4*f.cap) (stream (rows f.cap f.slots)) := by
  obtain ⟨⟨j,e⟩,_⟩ := divisibility wf.1.1 (by have := wf.1.2.2;omega)
  obtain ⟨a,b⟩ := wf.1.1
  exact ⟨⟨2+a,by rw [b,Nat.pow_add]⟩,⟨2*j+1,by omega⟩,
    by rw [layout,Codec.layout_len,wf.2.1];omega,safe _⟩

theorem afterMove (p : Program (m+1)) (f g : Frame (Fin (m+1))) (t : Bool)
    (wf : well f) (go : move p f = some g) :
    ∃ n u ys, 0 < n ∧ Checked g.cap g.slots ys ∧ Trace (machine p) n
      (bank (4*f.cap) t (f.pc,.exec none false) (stream (rows f.cap f.slots)))
      (atCheck g.cap g.pc u ys) := by
  have run := execute p f t wf (frameBuffer wf)
  have step := (simulate p f wf).1
  rw [go,Option.map_some] at step
  have diff := delta step.symm
  unfold move at go
  cases cmd : edit (p f.pc) f.slots with
  | none => rw [cmd] at go;contradiction
  | some out =>
    simp only [cmd,Option.map_some,Option.some.injEq] at go
    subst g
    simp only [runEdit,cmd,Option.getD_some] at run
    obtain ⟨xs,n,c,pos,tr⟩ := run
    rw [rebuild_read] at diff
    have low : f.cap/4 ≤ (contents out.2).length+2 := by
      rw [stack_count]
      have d : size (read f) ≤ (stack false out.2).length + (stack true out.2).length+1 := diff.2
      have := wf.1.2.1;omega
    obtain ⟨u,ys,a,k,path⟩ := resize p out.1 t c wf.1.1 (by have := wf.1.2.2;omega) low
    simp only [rebuild,reordered]
    refine ⟨n+k,u,ys,by omega,?_,append_trace tr path⟩
    exact ⟨⟨a.len,by rw [restored,live,reordered];exact a.loadEq,a.count⟩,a.sorted,a.buf⟩

end SerialTag32.Eco
