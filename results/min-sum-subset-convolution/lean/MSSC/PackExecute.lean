import MSSC.PackTape

/-! Link generated commands to the actual refinement loop. The
compiler picks the register offset before any input is supplied.
The offset and all counters are charged on the same RAM. -/
namespace MSSC.Edition2
open RAM RAM.Flow

theorem link_slack {N w d a b x : Nat} (two : 2 ≤ N)
    (input : b ≤ N^w) (cap : x ≤ N^d*2^a) :
    1+b*(x+1) ≤ N^(w+d+2)*2^a ∧ b+x ≤ N^(w+d+2)*2^a := by
  let U := N^w
  let V := N^d*2^a
  have nu : 0 < U := Nat.pow_pos (by omega)
  have nv : 0 < V := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.two_pow_pos _)
  have lu : U ≤ U*V := Nat.le_mul_of_pos_right _ nv
  have lv : V ≤ U*V := Nat.le_mul_of_pos_left _ nu
  have bd : b*(x+1) ≤ U*(V+1) := Nat.mul_le_mul input (Nat.succ_le_succ cap)
  have room : 4*(U*V) ≤ N^(w+d+2)*2^a := by
    rw [Nat.add_comm (w+d) 2,Nat.pow_add,Nat.pow_add, Nat.mul_assoc, Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left two 2)
  change b ≤ U at input
  change x ≤ V at cap
  rw [Nat.mul_succ U V] at bd
  omega

def budget (g r d : Nat) (e : Nat → Nat) (x : Tape g) :=
  (x.size+2)^d * 2^(r*x.n/rateUnit + e x.n)

theorem middle_of_write {B : Design} {g d : Nat} {e : Nat → Nat}
    {result : Tape g → Mem} {H T V : Tape g → Nat}
    (loss : Allowance e)
    (code : Write (Tape.scope g H) result T)
    (time : ∀ x, T x ≤ budget g B.timeRate d e x)
    (space : ∀ x, H x ≤ budget g B.spaceRate d e x)
    (width : Poly Tape.size V) (ok : ∀ x : Tape g, x.Finished (result x) (V x)) :
    Middle B := by
  obtain ⟨b,far,gen⟩ := code (Tape.ports g H)
  obtain ⟨c,W,small,work⟩ := gen b (Nat.le_refl _)
  change 11 < b at far
  change Poly Tape.size W at small
  obtain ⟨w,cap⟩ := (small.add width).add (Poly.const _ (b+2))
  refine ⟨.seq (.op (.literal 10 b)) c,max g b,w+d+2,w,e,loss,?_⟩
  intro n β f h hf hh gap k hk m curr
  have large : g ≤ n := by
    have lt : 2^g < 2^n := Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.pow_le_pow_left (by omega : 2 ≤ n+β+2) _)
        (Nat.pow_le_pow_right (by omega) (Nat.le_max_left g b))) gap.2
    exact Nat.le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp lt)
  have sz : b ≤ 2^n :=
    Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      (Nat.le_trans (Nat.pow_le_pow_left (by omega : 2 ≤ n+β+2) _)
        (Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_max_right g b))
          (Nat.le_of_lt gap.2)))
  let x : Tape g := ⟨n,β,k,f,h,m,b,large,hf,hh,hk,curr,sz,by omega⟩
  obtain ⟨t,l,le,run,change⟩ := work x _ (x.source H)
  change Eval (b+H x) (W x) c (write m 10 b) t l at run
  have lim : W x+V x+(b+2) ≤ (n+β+2)^w := cap x
  have room : Addr (b+H x) ((n+β+2)^w) 10 := reg_room (by omega) (by omega)
  have fit : Data ((n+β+2)^w) b := by
    change b.log2+2 ≤ _
    have := Nat.log2_le_self b
    omega
  have first : Eval (b+H x) ((n+β+2)^w) (.op (.literal 10 b)) m (write m 10 b) 1 :=
    .op (.literal room fit)
  have price := (link_slack (N:=n+β+2) (w:=w) (by omega)
    (show W x ≤ (n+β+2)^w by omega) (time x)).1
  have high := (link_slack (N:=n+β+2) (w:=w) (by omega)
    (show b ≤ (n+β+2)^w by omega) (space x)).2
  exact ⟨t,1+l,Nat.le_trans (Nat.add_le_add_left le _) price,
    (first.seq (run.mono (Nat.le_refl _) (by omega))).mono high (Nat.le_refl _),
    (Tape.physical (ok x) change).mono (by omega)⟩

end MSSC.Edition2
