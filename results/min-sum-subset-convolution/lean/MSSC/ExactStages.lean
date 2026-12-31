import MSSC.ExactStageRAM

/-! A fixed sequence of scoring commands. At each position the
command only needs to handle the modulus selected by previous scans. -/
namespace MSSC.RAM.Flow.Exact
open MSSC.ExactFilter MSSC.Joint

variable {D B A m Q u H W T : Nat} {g : Pool} {ps : List Pool}
    {R : Nat → Prop} {c : Nat → Cmd} {s t : Mem}

def Workers (c : Nat → Cmd) (D B A u H W T : Nat) (g : Pool)
    (R : Nat → Prop) (s : Mem) : Nat → Nat → List Pool → Prop
  | _,_,[] => True
  | m,Q,P::rest =>
    (∀ v, Registers B u m Q v → Preserve R s v →
      StageWorker (c rest.length) D A m Q B u H W T g P rest R v) ∧
    Workers c D B A u H W T g R s (m*u) (Q * pick D B A m Q u g P rest) rest

theorem Preserve.trans {v : Mem} (first : Preserve R s t) (next : Preserve R t v) :
    Preserve R s v :=
  fun j hj a b d => (next j hj a b d).trans (first j hj a b d)

private theorem fits_nat {i k : Nat} (h : Data W (k : Int)) (le : i ≤ k) :
    Data W (i : Int) :=
  (Addr.down (H:=k+1) (i:=k) ⟨Nat.le_refl _,h⟩ le).data

theorem stages_eval (h : Bound D B A m Q (g::ps))
    (moving : ∀ P ∈ ps, Moving P) (hb : 0 < B) (hu : 0 < u)
    (workers : Workers c D B A u H W T g R s m Q ps)
    (reg : Addr H W 61) (width : Data W (limit (B*u) : Int))
    (bits : Data W ((Q*(limit (B*u))^ps.length : Nat) : Int))
    (den : Data W ((m*u^ps.length : Nat) : Int))
    (state : Registers B u m Q t) (fr : Preserve R s t) :
    let rs := factors D B A u g m Q ps
    ∃ v l, l ≤ ps.length * stageCost B u T ∧ Eval H W (stages c ps.length) t v l ∧
      Registers B u (m*u^ps.length) (Q*rs.prod) v ∧ Preserve R s v := by
  induction ps generalizing m Q t with
  | nil =>
    simp only [List.length_nil,Nat.pow_zero,Nat.mul_one,factors,List.prod_nil,Nat.zero_mul]
    exact ⟨_,0,Nat.le_refl _,.skip _,state,fr⟩
  | cons P rest ih =>
    obtain ⟨current,later⟩ := workers
    rw [List.length_cons,Nat.pow_succ',←Nat.mul_assoc] at den bits
    have lp : 0 < limit (B*u) := Nat.mul_pos
      (Nat.mul_pos (by decide) (Nat.mul_pos hb hu)) (Nat.succ_pos _)
    have ok (p : Nat) (le : p ≤ limit (B*u)) :
        Data W ((Q*p*(limit (B*u))^rest.length : Nat) : Int) :=
      fits_nat bits (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le))
    obtain ⟨x,l,time,ev,st,same,range,next⟩ :=
      stage_eval h (moving P List.mem_cons_self) hb hu (current t state fr) reg width
        (fun p le => fits_nat (ok p le) (Nat.le_mul_of_pos_right _ (Nat.pow_pos lp)))
        (fits_nat den (Nat.le_mul_of_pos_right _ (Nat.pow_pos hu))) state
    obtain ⟨v,j,cost,tail,out,saved⟩ :=
      ih next (fun L hl => moving L (List.mem_cons_of_mem _ hl)) later
        (ok _ range.2) den st (fr.trans same)
    dsimp only [factors]
    rw [List.length_cons,List.prod_cons,Nat.pow_succ',←Nat.mul_assoc,←Nat.mul_assoc Q]
    exact ⟨_,_,by rw [Nat.succ_mul,Nat.add_comm]; exact Nat.add_le_add cost time,
      ev.seq tail,out,saved⟩

end MSSC.RAM.Flow.Exact
