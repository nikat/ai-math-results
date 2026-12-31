import MSSC.ExactSetup
import MSSC.ExactStages
import MSSC.ExactPrefix

/-! All parameter arithmetic and all candidate scans for one
exact modular filter round. The remaining command interface is
the score for a single candidate at each stage. -/
namespace MSSC.RAM.Flow.Exact
open MSSC.ExactFilter MSSC.Joint

def filterCmd (J : Nat) (c : Nat → Cmd) : Cmd := .seq (setup J) (stages c J)

def filterWidth (n β J : Nat) :=
  100*(n+β+J+10) + (24*J+1)*(n+β+2) + n + 2

def filterCost (n β J B K T : Nat) :=
  100*(n+β+J+10) + J * stageCost B (2^bitWidth J K) T

def stable (R : Nat → Prop) (j : Nat) := R j ∧ (j < 58 ∨ 63 < j)

variable {n β D B A J K H W T : Nat} {g : Pool} {ps : List Pool}
  {R : Nat → Prop} {s : Mem} {c : Nat → Cmd}

private theorem product_fits (hj : 0 < J) (pos : 0 < B)
    (hk : K ≤ 2^n) (hb : B ≤ n+β+10) (width : filterWidth n β J ≤ W) :
    let u := 2^bitWidth J K
    Data W (limit (B*u) : Int) ∧ Data W ((limit (B*u)^J : Nat) : Int) ∧
      Data W ((u^J : Nat) : Int) := by
  let u := 2^bitWidth J K
  let P := n+β+2
  let N := limit (B*u)
  have cap : N^J ≤ 2^((24*J+1)*P+n) := by
    apply Nat.le_trans (schedule_bound hk hb)
    rw [Nat.pow_add 2 _ n,Nat.mul_comm (24*J+1),Nat.pow_mul 2 P]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _)
  have dom : u ≤ N := by
    have k := Nat.le_mul_of_pos_left u pos
    have l := Nat.le_mul_of_pos_left (B*u) (by decide : 0 < 64)
    exact Nat.le_trans k (Nat.le_trans l (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  have fits (x : Nat) (le : x ≤ N^J) : Data W (x : Int) :=
    setup_pow_data (Nat.le_trans le cap) (by unfold filterWidth at width; unfold P; omega)
  exact ⟨fits _ (Nat.le_self_pow (by omega) _),fits _ (Nat.le_refl _),
    fits _ (Nat.pow_le_pow_left dom _)⟩

theorem filter_eval (hj : 0 < J) (hb : 0 < B) (hk : 0 < K)
    (large : K ≤ 2^n) (small : B ≤ n+β+10)
    (len : ps.length = J) (h : Bound D B A 1 1 (g::ps))
    (moving : ∀ P ∈ ps, Moving P)
    (workers : Workers c D B A (2^bitWidth J K) H W T g (stable R) s 1 1 ps)
    (reg : Addr H W 63) (width : filterWidth n β J ≤ W)
    (bound : s 56 = B) (size : s 57 = K) :
    let u := 2^bitWidth J K
    let rs := factors D B A u g 1 1 ps
    ∃ v l, l ≤ filterCost n β J B K T ∧ Eval H W (filterCmd J c) s v l ∧
      Registers B u (u^J) rs.prod v ∧ Preserve (stable R) s v := by
  obtain ⟨t,j,le,init,z,o,step,range,modulus,den,fr⟩ :=
    setup_eval J bound size hb hk large small reg (by unfold filterWidth at width; omega)
  have start : Registers B (2^bitWidth J K) 1 1 t := ⟨z,o,step,range,modulus,den⟩
  have saved : Preserve (stable R) s t := fun i hi a b _ => fr i a b hi.2
  obtain ⟨fits,bits,digits⟩ := product_fits hj hb large small width
  obtain ⟨v,k,cap,run,finish,same⟩ :=
    stages_eval h moving hb (Nat.two_pow_pos _) workers (reg.down (by decide)) fits
      (by rw [Nat.one_mul,len]; exact bits) (by rw [Nat.one_mul,len]; exact digits) start saved
  rw [len] at cap run
  rw [len,Nat.one_mul,Nat.one_mul] at finish
  exact ⟨v,j+k,Nat.add_le_add le cap,init.seq run,finish,same⟩


/-- Register 60 contains the entire modulus. The reported false
positive bound concerns exactly the trial computed by that modulus. -/
theorem round_eval {α : Type} {r : α → Int} {cs : Cells.Groups α}
    (w : Mixed.Form r) (ready : ExactFilter.Ready r B K J ps cs)
    (large : K ≤ 2^n) (small : B ≤ n+β+10)
    (workers : Workers c (common (genuine w K cs::ps)) B (J+1) (2^bitWidth J K) H W T
      (genuine w K cs) (stable R) s 1 1 ps)
    (reg : Addr H W 63) (width : filterWidth n β J ≤ W)
    (bound : s 56 = B) (size : s 57 = K) :
    ∃ v l, l ≤ filterCost n β J B K T ∧ Eval H W (filterCmd J c) s v l ∧
      Preserve (stable R) s v ∧ 0 < v 60 ∧
      v 60 = (ExactFilter.selected w B K J ps cs).prod ∧
      2 * Cells.falseHits (ExactFilter.trial r (v 60).toNat) cs ≤ cs.length := by
  have h := initial_bound (ps:=genuine w K cs::ps) (B:=B) (by
    intro P hp
    rcases List.mem_cons.mp hp with rfl|hm
    · simp only [genuine,List.length_map]; exact Joint.capacity ready.width
    exact ready.fits _ hm) (by
      intro P hp e he
      rcases List.mem_cons.mp hp with rfl|hm
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
        simp only [Greedy.encode,w.eq]
        exact ready.bound x hx
      exact ready.small _ hm e he)
  rw [List.length_cons,ready.size] at h
  obtain ⟨v,l,cost,ev,out,fr⟩ :=
    filter_eval ready.stagesPos ready.bitsPos ready.widthPos large small ready.size h ready.moving
      workers reg width bound size
  have eq : v 60 = (ExactFilter.selected w B K J ps cs).prod := out.modulus
  obtain ⟨ok,half⟩ := ExactFilter.round_spec w ready
  refine ⟨v,l,cost,ev,fr,?_,eq,?_⟩
  · rw [eq]; exact Int.natCast_pos.mpr ok.prod.2.1
  · rw [eq,Int.toNat_natCast]
    exact half

end MSSC.RAM.Flow.Exact
