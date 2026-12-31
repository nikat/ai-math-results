import MSSC.ExactCap
import MSSC.ExactScanRAM

/-! The scan returns the same multiplier as the exact deterministic
selector. A scorer may stop as soon as it rejects a trial. -/
namespace MSSC.RAM.Flow.Exact
open MSSC.ExactFilter MSSC.Joint

theorem pick_eval {D B A m Q u H W T : Nat} {g P : Pool} {rest : List Pool}
    {c : Cmd} {R : Nat → Prop} {s : Mem}
    (h : Bound D B A m Q (g::P::rest)) (move : Moving P) (hb : 0 < B) (hu : 0 < u)
    (worker : Scorer c (capped D A (m*u) Q g P rest) (limit (B*u)) H W T R s)
    (reg : Addr H W 55) (width : Data W (limit (B*u) : Int)) (size : s 50 = limit (B*u)) :
    let p := pick D B A m Q u g P rest
    ∃ t l, l ≤ limit (B*u)*(T+15)+6 ∧ Eval H W (scanCmd c) s t l ∧
      t 52 = p ∧ t 53 = value (Q*p) (flatten D (g::P::rest)) ∧
      Data W (t 53) ∧ Frame R s t ∧ t 2 = 0 ∧ t 3 = 1 ∧
      (0 < p ∧ p ≤ limit (B*u)) ∧ m*u * count (Q*p) P ≤ A * P.cap ∧
      Bound D B A (m*u) (Q*p) (g::rest) := by
  rw [capped_eq] at worker
  obtain ⟨t,l,le,ev,idx,win,fits,fr,z,o,_⟩ := scan_eval worker reg width size
  have spec := pick_spec h move hb hu
  let f := test D A (m*u) Q g P rest
  let p := pick D B A m Q u g P rest
  have pass : f p = some (value (Q*p) (flatten D (g::P::rest))) := ite_eq_left spec.2.1
  obtain ⟨q,x,eq,_⟩ := scan_le spec.1.1 spec.1.2 pass
  have qp : p = q := by
    change ((scan f (limit (B*u))).getD (0,0)).1 = q
    rw [eq]; rfl
  have out := (scan_mem eq).2
  rw [←qp,pass] at out
  rw [←qp,←Option.some.inj out] at eq
  unfold f at eq
  rw [eq] at idx win fits
  exact ⟨t,l,le,ev,idx,win,win.symm ▸ fits,fr,z,o,spec⟩

end MSSC.RAM.Flow.Exact
