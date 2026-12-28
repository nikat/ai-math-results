import SerialTag32.Universal

/-! Exact initial word length. The general decomposition isolates the
cost of the clock and the finite control from the two stack inputs. -/
namespace SerialTag32
namespace Space
open ByteMachine

def dataSize : Banks → Nat
  | [] => 0
  | (_,v)::bs => v.length + dataSize bs

theorem cells (f : Signal.Stream) (t n : Nat) (bs : Banks) (h : Fits n bs) :
    (mount f t n bs).cells.length = n + dataSize bs := by
  induction n generalizing t bs with
  | zero =>
    cases bs with
    | nil => rfl
    | cons a bs => cases a;simp [Fits] at h
  | succ n ih =>
    cases bs with
    | nil =>
      rw [mount,Line.cells,List.length_cons,ih _ [] trivial]
      omega
    | cons a bs =>
      obtain ⟨j,v⟩ := a
      rw [Fits] at h
      by_cases e : j = n
      · subst j
        simp only [mount,↓reduceIte,Line.cells,List.length_cons,List.length_append,
          List.length_map,ih _ _ h.2,dataSize]
        omega
      · have a : Fits n ((j,v)::bs) := ⟨by omega,h.2⟩
        rw [mount,ite_eq_right e,Line.cells,List.length_cons,ih _ _ a]
        omega

theorem seed_size (cs : List Cell) : (seed cs).length = 2*cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => cases c <;> simp [seed,ih] <;> omega

theorem compiled (p : Loop.Routine) (k : Nat) (bs : Banks) (valid : Packet.Valid bs) :
    (Loop.initial p k bs).length = 2 + 2*(2^(23+k) + dataSize bs) := by
  unfold Loop.initial Packet.compile input
  rw [List.length_cons,List.length_cons,seed_size,cells _ _ _ _ (Packet.fitsClock k valid)]
  omega

theorem start_size (M : Machine) (b : Config) (h : b.state.length = M.width) :
    dataSize (startBanks M b) = b.u.length + b.w.length + 4*width M + 8 := by
  have e : (fields b).length = (control M).width := by simp [fields,ByteMachine.control,h]
  have l := room M
  let v := fields b ++ Paired.blanks (width M - ((fields b).length+1))
  have g : v.length+1 = width M := by simp only [v,List.length_append,Paired.blank_length];omega
  have r : ((Raw.padded (false::v)).tail ++ [false]).length = 4*width M := by
    simp [Raw.padded];omega
  change dataSize (Assembly.closed (frontOf b) v) = _
  unfold Assembly.closed
  simp only [Raw.put,Control.pack,Control.flip,frontOf,Memory.mem,Memory.front,Control.registers,
    List.map_cons,List.map_nil,List.cons_append,List.nil_append,dataSize,
    toggled,List.length_map,List.length_cons,List.length_nil,List.length_take,List.length_drop,
    Ring.encode_length,r,Bool.false_eq_true,↓reduceIte]
  omega

theorem input_size (M : Machine) (b : Config) (h : b.state.length = M.width) :
    (ByteMachine.encode M b).length =
      2 + 2*(2^(23+exponent M) + (b.u.length+b.w.length+4*width M+8)) := by
  rw [ByteMachine.encode,compiled _ _ _ (valid _ _),start_size M b h]

def overhead (M : Machine) := 18+2*(2^(23+exponent M))+8*width M

theorem split (M : Machine) (b : Config) (h : b.state.length = M.width) :
    (ByteMachine.encode M b).length = overhead M + 2*(b.u.length+b.w.length) := by
  rw [input_size _ _ h,overhead];omega

end Space
namespace Wide
open Source
variable {m : Nat}

theorem exact_length (p : Program m) (s : Source.State (Fin m)) :
    (encode p s).length = Space.overhead (device p) + 32*count s := by
  have a := sizes (init_ready s).1
  rw [encode,Space.split _ _ (entry_len p s.pc)]
  simp only [startConfig,Fifo.config,a.1,a.2]
  omega

theorem count_bounds (s : Source.State (Fin m)) :
    let n := s.left.length + s.right.length
    n+2 < count s ∧ count s ≤ 2*(n+2) := by
  have e : count s = Stacks.initCap (s.left.length+s.right.length) := by
    have a := (Stacks.initial_fits (s.left.length+s.right.length)).2.2
    simp only [count,slots,Stacks.inputSlots,List.length_append,List.length_map,
      List.length_replicate]
    omega
  rw [e]
  refine ⟨(Stacks.initial_fits _).2.2,?_⟩
  rw [Stacks.initCap,Nat.pow_succ,Nat.mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.log2_self_le (by omega))

theorem data_bounds (p : Program (m+1)) (x y : Bits) :
    let n := x.length+y.length
    let a := Space.overhead (device p)
    a + 32*(n+2) < (input p x y).length ∧ (input p x y).length ≤ a + 64*(n+2) := by
  have h := count_bounds (Source.start x y m)
  rw [input,exact_length]
  dsimp only [Source.start] at h ⊢
  omega

end Wide
end SerialTag32
