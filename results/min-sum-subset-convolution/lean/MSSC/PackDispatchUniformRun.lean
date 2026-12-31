import MSSC.PackDispatchUniform
import MSSC.PackCoverageSound
import MSSC.PackSearchCatalogue
import MSSC.PackSearchCharge

/-! Compile a corrected trial with the catalogue generated from the
same order. The dimensions used for its price are those of the fixed
letter, independent of both the profile histogram and the round. -/
namespace MSSC.Edition2.Profile.Fixed.Order
noncomputable section
open MSSC.Edition2.Dense MSSC.Edition2.Dense.Contraction

variable {D : Design} {c digit : ℕ} {F : Fixed D c digit} (v : Order F)

theorem dispatch_sound (j : ℕ) : (v.dispatch j).v.Sound := by
  intro c u
  rw [v.length]
  exact (Pattern.Coverage.sound v.profile v.slots v.ok (v.tau j) c u).2.2

private theorem capacity (s : Sample D) :
    s.sheet.L.need + s.sheet.L.q ≤ s.front.length := by
  change s.front.count 0 + s.front.count 1 ≤ s.front.length
  rw [Sample.front,Rows.form_zero,Rows.form_one,Rows.form_length]
  exact Nat.le_add_right ..

theorem priced (j : ℕ) :
    (SearchKey.allKeys (v.dispatch j).v (capacity F.base)).Priced F.base.localZone := by
  have len : F.base.localZone.n = F.base.front.length := (Rows.form_length ..).symm
  have left : F.base.localZone.i = F.base.sheet.L.need := (Rows.form_zero ..).symm
  have right : F.base.localZone.j = F.base.sheet.L.q := (Rows.form_one ..).symm
  refine ⟨SearchKey.exact _ _,SearchKey.count_eq _,fun i => SearchKey.right_bound
    (SearchKey.get (v:=(v.dispatch j).v) i),?_,?_,?_⟩
  · exact SearchKey.left_total _ _ len left right
  · exact SearchKey.right_total _ _ len left right
  · exact SearchKey.pair_total _ _ len left right

variable {I : Type} {S : Scope I} {v : I → Order F}

theorem Input.complete (h : Input S v) (hc : 2 ≤ c) {j : I → ℕ}
    (round : Reads S j) (step : ∀ i, j i ≤ Rounds.jMax (v i).profile.n (v i).profile.K)
    {t : I → Trial}
    (data : Trial.Input S (fun i => ((v i).dispatch (j i)).v.n) (fun i => (v i).cells) t)
    (unif : ∀ i, Rounds.Uniform (v i).profile.n (j i) (t i).cs)
    (o : Dense.Output) (l : Leg) {dest : I → ℕ} (base : Reads S S.h) (addr : Reads S dest)
    (reg : ∀ i, 80 ≤ S.h i) (zero : ∀ i k, k < 80 → S.data i k = 0)
    (room : ∀ i, S.h i + (F.dispatchSpace (v i).profile.n+1) ≤ dest i) :
    Increment S dest (fun i => Back.size o ((v i).dispatch (j i)).v l)
      (fun i => 3*(v i).profile.passCost digit)
      (fun i => (t i).corrected ((v i).dispatch (j i)).v o l) := by
  have run := h.dispatchAt round
  have book := SearchKey.read_catalogue (capacity F.base) run.pat run.second
    (fun i => (v i).priced (j i))
  have space (i : I) := (v i).uniform_space hc (t i) (j i) (step i) (unif i) (room i)
  have act := Dispatch.Input.complete (p:=F.base.sheet) (K:=F.K) (J:=2^F.base.phi)
    (digit:=digit) (Z:=F.Z) (s:=fun i => (v i).dispatch (j i))
    (t:=t) (z:=F.base.localZone) (gain:=fun i => Rounds.d (v i).profile.n (j i))
    run book data F.base.format (fun i => (v i).dispatch_sound (j i))
    F.binary.1 F.free_roles.1 o l base addr reg zero
    (fun i => (space i).1) (fun i => (space i).2.1) (fun i => (space i).2.2)
  exact act.mono (fun i => (v i).uniform_price (t i) (j i) (step i) (unif i))

end
end MSSC.Edition2.Profile.Fixed.Order
