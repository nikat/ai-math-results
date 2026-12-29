import HeapBounds.GuardBill

/-!
# Joint output and comparison law for the partner insertion

The conditional samples are precisely the ones reached by the
ordinary continuation. The open and closed sides can be exchanged
whenever the exposed partner is the one receiving the insertion.
-/
namespace HeapBounds.HeldVisit.Posterior
open HeapBounds.Shuffle HeapBounds.Shuffle.Early HeapBounds.Seven
open HeapBounds.EarlyProgram HeapBounds.MarkedBuild Finset
open HeapBounds.Truncation.Concrete
open scoped Classical
noncomputable section
namespace Exact
open HeapBounds.OrdinaryFifteen (down7 put7)
open Encoding
open Boundary (u d)
open HeapBounds.Truncation.Concrete.Swap

variable {s : Sample} {x y : ℕ} {w b : Block} {z : Ready} {delay : Bool}

theorem partnerPrice (a : Scene s x y w b z) (allow : Allowed delay w) (f : Price) :
    Means s (partnerInsert x y delay (.ready z) w b) f
      ((Boundary.Paid.uStep (act w b) (state15 z) delay).price f) := by
  have count : 30 * (high s x z.root).card = s.card := by
    have q := localPrior w b z
    exact (Draw.discard a (q.free x)).chance q (fun _ h => h.1)
  rw [← active_eq]
  change Means _ _ _ ((goal w b z delay).run.price f)
  rw [TripleRow.run,Step.mix_price,Step.mix_price]
  exact Means.split (by decide : 0 < 30) count (upper a allow f)
    (Means.split (by decide : 0 < 15) (slot7 a.lower.1).1 (middle a allow f) (bottom a allow f))

theorem exchange {r : ℕ} {p q : Block} (a : Scene s x y w b ⟨r,p,q,true⟩) :
    Scene s x y p q ⟨r,w,b,true⟩ := by
  have perm : (sides w b ⟨r,p,q,true⟩).Perm (sides p q ⟨r,w,b,true⟩) := List.perm_append_comm
  apply Draw.convert a (((perm.cons _).cons _).cons _)
  intro v
  exact and_congr (high_perm perm) and_comm

theorem directions {r : ℕ} {p q : Block} (a : Scene s x y w b ⟨r,p,q,false⟩) :
    Scene (high s p.root q.root) x y w b ⟨r,p,q,true⟩ ∧
    Scene (low s p.root q.root) x y w b ⟨r,q,p,true⟩ := by
  have sub (i : ℕ) (h : i ∈ p.keys ++ q.keys) :
      i ∈ y :: x :: r :: ((w.keys ++ b.keys) ++ (p.keys ++ q.keys)) :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
  have i := sub p.root (List.mem_append_left _ List.mem_cons_self)
  have j := sub q.root (List.mem_append_right _ List.mem_cons_self)
  have nd : (p.keys ++ q.keys).Nodup :=
    (List.nodup_append.mp (List.nodup_cons.mp (List.nodup_cons.mp
      (List.nodup_cons.mp (Draw.unique a)).2).2).2).2.1
  have ne : p.root ≠ q.root := (List.nodup_append.mp nd).2.2 _ List.mem_cons_self
    _ List.mem_cons_self
  constructor
  · apply (Draw.win a i j).convert .rfl
    simp only [L14,Bool.false_eq_true,false_implies,true_implies,and_true]
    tauto
  · apply (Draw.below_of a i j ne).convert
      ((((List.perm_append_comm.append_left _).cons _).cons _).cons _)
    simp only [L14,Bool.false_eq_true,false_implies,true_implies,and_true,higher_append]
    tauto

theorem largerHeld {u : Val} {w b : Block} {k : ℕ} (h : L14 w b true u) :
    Higher u k (w.keys ++ b.keys) ↔ u k > u w.root := by
  rw [higher_append,high7 h.1.1,high7 h.1.2]
  exact ⟨And.left,fun m => ⟨m,lt_trans (h.2 rfl) m⟩⟩

variable {i : Inventory31} {t : Staged} {h : Log} {σ : Ranks 31}
  (lab : i.labels.Perm (List.range 31)) (e : Executes i.make (value σ) h t) (a : Prepared t h)

theorem onPartner :
    Scene (onU (a.frame (reach e a stop))) t.x t.y t.held.win t.held.alt t.ready := by
  let D := a.frame (reach e a stop)
  have eq : onU D = high (paths 31 (i.make stop) h) t.ready.root t.held.win.root := by
    ext τ; rw [onU_mem D τ,high,mem_filter]; rfl
  rw [eq]
  apply ((draw e a).win (x:=t.ready.root) (y:=t.held.win.root)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_append_left _ List.mem_cons_self))))).convert ((List.perm_middle.cons _).cons _)
  intro v
  rw [higher_append,L31,L15]
  exact ⟨fun m => ⟨⟨(largerHeld m.1.1).mpr m.2,m.1.2.1⟩,m.1.1,m.1.2.2⟩,
    fun m => ⟨⟨m.2.1,m.1.2,m.2.2⟩,(largerHeld m.2.1).mp m.1.1⟩⟩

include e a in
theorem average {q : Cmd Heap} {f : Price} {m : ℝ} (ne : s.Nonempty)
    (hs : s ⊆ paths 31 (i.make stop) h) (paid : Means s q f m)
    (run : ∀ τ ∈ s, ∀ k, (ordinaryOrder t k).run (value τ) = (q k).run (value τ)) :
    avg s (rate (q finish) (marked lab f)) = m := by
  unfold avg
  have pos : (s.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ne).ne'
  rw [paid _ ?_]
  · field_simp
  intro τ ht n o u
  obtain ⟨_,old,_⟩ := same_marked lab e a (hs ht)
  let test := fun z : thirtyOne.S => if z = o then Tree.nil else leaf 0
  have g := u.mark test
  rw [← run τ ht,old.out,Prog.run] at g
  have eq : read31 (actualRun lab τ).output = o := by
    by_contra no
    simp [test,no,leaf] at g
  simp only [rate,marked,u.cost,eq]

def routed (t : Staged) (w b : Block) : Cmd Heap :=
  if kind w = 2 then
    partnerInsert t.x t.y true (.node t.ready.root .D (.seven w) (.seven b))
      t.held.win t.held.alt
  else
    partnerInsert t.x t.y (decide (kind w = 3))
      (.node t.ready.root .D (.seven t.held.win) (.seven t.held.alt)) w b

theorem heldSide {w b : Block} (hw : kind w = 2) (hb : kind b = 2) :
    r15.known (act w b) Boundary.held := by
  have j {i : Block} (g : kind i = 2) : r7.state (state7 i) (Boundary.sevenOf 2) := by
    unfold state7
    rw [UpperT.read_two i g]
    exact .r (.u (.r rfl) (.r rfl))
  exact .d (j hw) (j hb)

theorem routePrice (q : Scene s t.x t.y t.held.win t.held.alt ⟨t.ready.root,w,b,true⟩)
    (hw : kind t.held.win = 2) (hb : kind t.held.alt = 2)
    (cw : Storage.Directed w) (cb : Storage.Directed b)
    (f : Price) (rel : Related r31.state f f) :
    Means s (routed t w b) f (((prediction (kind w) (kind b)).run).price f) := by
  have i := heldSide hw hb
  have j : r15.known (act w b) (.d (Boundary.sevenOf (kind w)) (Boundary.sevenOf (kind b))) :=
    .d (Storage.block_code _ cw) (Storage.block_code _ cb)
  rw [orient_plan]
  unfold Boundary.Paid.orient routed
  dsimp only
  by_cases pick : kind w = 2
  · rw [ite_eq_left pick,ite_eq_left pick]
    exact (partnerPrice q (allAllowed _) f).changePrice (Storage.u_invariant true i (.l j) rel)
  · rw [ite_eq_right pick,ite_eq_right pick]
    exact (partnerPrice (exchange q) (can_partner pick cw) f).changePrice
      (Storage.u_invariant _ j (.l i) rel)

theorem routed_price (ne : s.Nonempty) (hs : s ⊆ onU (a.frame (reach e a stop)))
    (q : Scene s t.x t.y t.held.win t.held.alt ⟨t.ready.root,w,b,true⟩)
    (hw : kind t.held.win = 2) (hb : kind t.held.alt = 2)
    (cw : Storage.Directed w) (cb : Storage.Directed b)
    (f : Price) (rel : Related r31.state f f)
    (run : ∀ τ ∈ s, ∀ k, (ordinaryOrder t k).run (value τ) =
      (routed t w b k).run (value τ)) :
    avg s (rate (orientPlan t w b) (marked lab f)) =
      (prediction (kind w) (kind b)).run.price f := by
  have eq : orientPlan t w b = routed t w b finish := by
    unfold orientPlan routed
    split <;> rfl
  rw [eq]
  exact average lab e a ne (fun _ ht => ((onU_mem _ _).mp (hs ht)).1)
    (routePrice q hw hb cw cb f rel) run

theorem partner_agree (hw : kind t.held.win = 2) (hb : kind t.held.alt = 2)
    (f : Price) (rel : Related r31.state f f) :
    ((physical lab (a.frame (reach e a stop)) t).u t.ready.code).price f =
      ((planned t).u t.ready.code).price f := by
  let D := a.frame (reach e a stop)
  have pos := (both D).2
  have st := onPartner e a
  have cw := Storage.built_sound e
  rw [priceU lab e a (reach e a stop)]
  unfold afterU Table.u
  by_cases skip : t.ready.code = 18
  · rw [ite_eq_left skip,ite_eq_left skip]
    have p := partnerPrice st (allAllowed _) f
    apply average lab e a pos (fun _ ht => ((onU_mem _ _).mp ht).1)
      (p.changePrice (Storage.u_invariant true (heldSide hw hb) (Storage.code_on_cut e) rel))
    intro τ ht k
    have gt : value τ t.ready.root > value τ t.held.win.root := ((onU_mem D τ).mp ht).2
    rw [ordinaryOrder,Staged.ordinary,greater_run,ite_eq_left gt]
    simp only [attach,partner,skip,ite_true]
  rw [ite_eq_right skip,ite_eq_right skip]
  by_cases small : t.ready.code < 25
  · have lost := (unexposed _).mp small
    have split := unknown e a (reach e a stop) lost
    have eq : t.ready = ⟨t.ready.root,t.ready.first,t.ready.other,false⟩ :=
      by rw [← lost]
    have sub : Scene (onU D) t.x t.y t.held.win t.held.alt
        ⟨t.ready.root,t.ready.first,t.ready.other,false⟩ := by rw [← eq]; exact st
    obtain ⟨l,r⟩ := directions sub
    have sl : high (onU D) t.ready.first.root t.ready.other.root = selectL t (onU D) :=
      filter_congr (fun _ _ => Iff.rfl)
    have sr : low (onU D) t.ready.first.root t.ready.other.root = selectR t (onU D) :=
      filter_congr (fun _ _ => Iff.rfl)
    rw [sl] at l
    rw [sr] at r
    rw [ite_eq_left small,ite_eq_left small,Step.mix_price]
    apply congrArg₂ Prob.half.combine
    · apply routed_price lab e a split.1.exists_rank (filter_subset _ _) l hw hb cw.1 cw.2 f rel
      intro τ ht k
      have gt : value τ t.ready.root > value τ t.held.win.root :=
        ((onU_mem D τ).mp (mem_filter.mp ht).1).2
      have b : value τ t.ready.first.root > value τ t.ready.other.root := (mem_filter.mp ht).2
      rw [ordinaryOrder,Staged.ordinary,greater_run,ite_eq_left gt]
      simp only [attach,partner,ite_eq_right skip,exposeReady,lost,Bool.false_eq_true,ite_false,
        greater_run,b,ite_true,routed]
      split <;> rfl
    · apply routed_price lab e a split.2.exists_rank (filter_subset _ _) r hw hb cw.2 cw.1 f rel
      intro τ ht k
      have gt : value τ t.ready.root > value τ t.held.win.root :=
        ((onU_mem D τ).mp (mem_filter.mp ht).1).2
      have b : ¬value τ t.ready.first.root > value τ t.ready.other.root := (mem_filter.mp ht).2
      rw [ordinaryOrder,Staged.ordinary,greater_run,ite_eq_left gt]
      simp only [attach,partner,ite_eq_right skip,exposeReady,lost,Bool.false_eq_true,ite_false,
        greater_run,ite_eq_right b,routed]
      split <;> rfl
  · have known : t.ready.known := by
      cases eq : t.ready.known
      · exact False.elim (small ((unexposed _).mpr eq))
      · rfl
    have eq : t.ready = ⟨t.ready.root,t.ready.first,t.ready.other,true⟩ :=
      by rw [← known]
    have sub : Scene (onU D) t.x t.y t.held.win t.held.alt
        ⟨t.ready.root,t.ready.first,t.ready.other,true⟩ := by rw [← eq]; exact st
    rw [ite_eq_right small,ite_eq_right small]
    apply routed_price lab e a pos (Finset.Subset.refl _) sub hw hb cw.1 cw.2 f rel
    intro τ ht k
    have gt : value τ t.ready.root > value τ t.held.win.root := ((onU_mem D τ).mp ht).2
    rw [ordinaryOrder,Staged.ordinary,greater_run,ite_eq_left gt]
    simp only [attach,partner,ite_eq_right skip,exposeReady,known,ite_true,routed]
    split <;> rfl
end Exact
end
end HeapBounds.HeldVisit.Posterior
#print axioms HeapBounds.HeldVisit.Posterior.Exact.partner_agree
