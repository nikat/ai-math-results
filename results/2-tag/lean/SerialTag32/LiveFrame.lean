import SerialTag32.LiveResize

/-! Physical instruction boundaries. The local bound uses the current
capacity only. No maximum over prior or future configurations occurs. -/
namespace SerialTag32.Live
open Source Stacks Eco ByteMachine
variable {m : Nat} {p : Program (m+1)}
  {f g : Frame (Fin (m+1))} {w : Word}

def Mounted (p : Program (m+1)) (f : Frame (Fin (m+1))) (w : Word) :=
  ∃ b, Eco.Boundary p f b ∧ current (machine p) b w

theorem capacity_le (step : move p f = some g) : g.cap ≤ 2*f.cap := by
  unfold move at step
  cases eq : edit (p f.pc) f.slots with
  | none => rw [eq] at step;contradiction
  | some o =>
    rw [eq,Option.map_some,Option.some.injEq] at step
    subst g
    simp only [rebuild,adjust]
    split <;> first | omega | (split <;> omega)

theorem progress (wf : well f) (h : Mounted p f w) (go : move p f = some g) :
    ∃ z, Forward (limit (machine p) (8*f.cap)) w z ∧ Mounted p g z := by
  obtain ⟨b,r,v⟩ := h
  obtain ⟨t,rfl⟩ : ∃ t, b = entry f t := by
    rcases r with r | ⟨e,_⟩
    · exact r
    · simp [move,e,edit] at go
  obtain ⟨n,u,ys,pos,c,tr⟩ := afterRoute p f g t wf go
  obtain ⟨z,k,l,a,x⟩ := tr.raw v
  by_cases e : p g.pc = .halt
  · exact ⟨z,⟨k,by omega,a⟩,_,.inr ⟨e,u,ys,c,rfl⟩,x⟩
  have r := resume p g u ys ((simulate p f wf).2 _ go) c
  have eq : halted (p g.pc) = false := by cases d : p g.pc <;> first | rfl | contradiction
  rw [eq] at r
  have fz : Room (4*g.cap) (atCheck g.cap g.pc u ys) := fits c.buf _ _
  have := capacity_le go
  obtain ⟨w',⟨i,_,b⟩,y⟩ := byteStep (N:=8*f.cap) x r
    (by have := fz.1;omega) (by have := fz.2;omega)
  exact ⟨w',⟨k+i,by omega,a.trans b⟩,_,.inl ⟨u,rfl⟩,y⟩

theorem finalFrame (wf : well f) (h : Mounted p f w) (done : move p f = none) :
    Forever (limit (machine p) (8*f.cap)) w := by
  have e : p f.pc = .halt := by cases q : p f.pc <;> simp [move,q,edit] at done ⊢
  have finish (z : Word) (t : Bool) (xs : Rows) (c : Checked f.cap f.slots xs)
      (r : current (machine p) (atCheck f.cap f.pc t xs) z) :
      Forever (limit (machine p) (8*f.cap)) z := by
    have fz : Room (4*f.cap) (atCheck f.cap f.pc t xs) := fits c.buf _ _
    exact reportStep r (Eco.report p f t xs wf c e).1
      (by have := fz.1;omega) (by have := fz.2;omega)
  obtain ⟨b,r,v⟩ := h
  rcases r with ⟨t,rfl⟩ | ⟨_,t,xs,c,rfl⟩
  · have run := editScan p f t wf (frameBuffer wf)
    simp only [runEdit,e,edit,Option.getD_none] at run
    obtain ⟨xs,_,c,_,tr⟩ := run
    obtain ⟨z,_,_,s,g⟩ := (tr.widen (show 4*f.cap ≤ 8*f.cap by omega)).raw v
    exact s.endAt (finish z t xs c g)
  · exact finish _ _ _ c v

theorem launch (M : Machine) (b : Config) (h : b.state.length = M.width) :
    ∃ z, Forward (3*(Burst.encode M b).length) (Burst.encode M b) z ∧ current M b z := by
  let code := Loop.plan (Burst.routine M)
  let k := Burst.exponent M
  let bs := startBanks M b
  refine ⟨Loop.At (Burst.routine M) k (2^k*0) bs,?_,bs,0,valid _ _,Burst.represents M b h,rfl⟩
  unfold Loop.At Packet.boundary Packet.atBit station State.raw
  rw [Nat.mul_zero,Nat.mul_zero,Nat.add_zero]
  exact (Live.start (mount (Packet.wave k code) 0 (2^(23+k)) bs).cells).forward (Nat.le_refl _)

end SerialTag32.Live
