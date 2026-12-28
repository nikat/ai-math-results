import SerialTag32.LiveShrink

/-! At most one resize. The short or enlarged bank bound is local
to this instruction and is recomputed at the next source boundary. -/
namespace SerialTag32.Live
open Source ByteMachine Eco Stacks Sorting
variable {m n C : Nat}

theorem readRoute (p : Program (m+1)) (i : Fin (m+1)) (t : Bool)
    {xs : Rows} {z : Bits} (h : Wide.Buffer n z) (a : Paired z xs) :
    Wide.Buffer n (stream (grown xs)) ∧
    Route p n (bank n t (i,.gi none false) z) (bank n t (i,.sort) (stream (grown xs))) := by
  obtain ⟨b,r⟩ := passAll (a.read p i none false) t h
  obtain ⟨c,s⟩ := transfer p (i,.gt) Eco.stop (byte (hole false) ++ data (double xs))
    b stop_ok (byte_ok (hole true)) false (i,.gf) rfl t
  change Wide.Buffer n ((byte (hole false) ++ data (double xs)) ++ byte (hole true)) at c
  rw [List.append_assoc] at c
  obtain ⟨d,u⟩ := transfer p (i,.gf) (byte (hole false)) _ c (byte_ok _) stop_ok
    false (i,.sort) rfl t
  simp only [grown,stream,data_append,data_cons,data_nil,List.append_nil]
  change Edge _ _ _ (bank n t (i,.gf) ((byte (hole false) ++ data (double xs)) ++ byte (hole true))) at s
  rw [List.append_assoc] at s
  exact ⟨d,(r.trans (once s b)).trans (once u c)⟩

theorem growRoute (p : Program (m+1)) (i : Fin (m+1)) (t : Bool)
    {v : Slots} {xs : Rows} (h : Checked C v xs) (f : vacancy xs = false)
    (div : ∃ j, C = 4*(j+1)) :
    ∃ ys, Checked (2*C) v ys ∧ Route p (4*(2*C))
      (bank (4*C) t (i,inspect xs) (Eco.stop ++ data xs))
      (bank (4*(2*C)) (!t) (i,inspect ys) (Eco.stop ++ data ys)) := by
  obtain ⟨z,a,b,s⟩ := growEdge p i t h.buf f
  obtain ⟨d,r⟩ := readRoute p i (!t) a b
  rw [show 2*(4*C)=4*(2*C) by omega] at r s d
  obtain ⟨l,e,w⟩ := grown_effect xs
  obtain ⟨j,hj⟩ := div
  have pk : Packed (2*C) v (grown xs) :=
    ⟨by have := h.len;omega,e.trans h.loadEq,by have := h.count;omega⟩
  obtain ⟨ys,c,q⟩ := sortAll p i (!t) pk d
  exact ⟨ys,c,(((once s h.buf).widen (show 4*C ≤ 4*(2*C) by omega)).trans r).trans q⟩

theorem resizeRoute (p : Program (m+1)) (i : Fin (m+1)) (t : Bool)
    {v : Slots} {xs : Rows} (h : Checked C v xs) (pow : ∃ k : Nat, C = 2^k)
    (lb : 2 < C) (small : C/4 ≤ (contents v).length+2) :
    let D := adjust C (contents v).length
    ∃ t' ys, Checked D v ys ∧ Route p (8*C) (atCheck C i t xs) (atCheck D i t' ys) := by
  obtain ⟨four,eight⟩ := divisibility pow lb
  dsimp only [adjust]
  split
  · next full =>
      obtain ⟨ys,a,b⟩ := growRoute p i t h ((checkSize h).1.mpr full) four
      exact ⟨_,ys,a,b.widen (by omega)⟩
  split
  · next low =>
      obtain ⟨ys,a,b⟩ := shrinkRoute p i t h (by omega) (eight (by omega)) pow
      exact ⟨_,ys,a,b.widen (by omega)⟩
  · exact ⟨t,xs,h,0,.here _⟩

theorem afterRoute (p : Program (m+1)) (f g : Frame (Fin (m+1))) (t : Bool)
    (wf : well f) (go : move p f = some g) :
    ∃ n u ys, 0 < n ∧ Checked g.cap g.slots ys ∧ Trail (machine p) (8*f.cap) n
      (bank (4*f.cap) t (f.pc,.exec none false) (stream (rows f.cap f.slots)))
      (atCheck g.cap g.pc u ys) := by
  have run := editScan p f t wf (frameBuffer wf)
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
    obtain ⟨u,ys,a,k,path⟩ := resizeRoute p out.1 t c wf.1.1 (by have := wf.1.2.2;omega) low
    simp only [rebuild,reordered]
    refine ⟨n+k,u,ys,by omega,?_,(tr.widen (by omega)).join path⟩
    exact ⟨⟨a.len,by rw [restored,live,reordered];exact a.loadEq,a.count⟩,a.sorted,a.buf⟩


end SerialTag32.Live
