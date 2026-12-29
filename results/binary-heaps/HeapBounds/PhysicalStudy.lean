import HeapBounds.PhysicalPartition

/-! Compiling finite, observable sequences of comparison programs. -/
namespace HeapBounds.HeldVisit.Physical
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open Posterior Posterior.Exact Encoding Upper Upper.Realization
open HeldSites HeldSites.Calendar HeldSites.Calendar.Matching Inventory
open Inventory.Lower.Fifteen Inventory.Lower.Fifteen.Allocation
open scoped Classical
noncomputable section
set_option maxHeartbeats 260000
set_option maxRecDepth 12000
set_option Elab.async false

variable {k : ℕ} {s t : Inventory.Sample k}



variable {A B C : Type} {a : Sample k → A} {b : Sample k → B} {c : Sample k → C}
    {m n : Sample k → ℕ}

def Study (a : Sample k → A) (b : Sample k → B) (n : Sample k → ℕ) : Prop :=
  ∃ q : A → Cmd B, ∀ s, ∃ l, Executes (q (a s)) (value s) l (b s) ∧
    Inside (List.range (2^k-1)) l ∧ l.length = n s

theorem Study.join (x : Study a b m) (y : Study b c n) :
    Study a c (fun s => m s + n s) := by
  obtain ⟨p,hp⟩ := x
  obtain ⟨q,hq⟩ := y
  refine ⟨fun u f => p u (fun v => q v f),?_⟩
  intro s
  obtain ⟨l,e,ep,el⟩ := hp s
  obtain ⟨r,h,hp,hr⟩ := hq s
  exact ⟨_,e.seq (f:=q) h,ep.join hp,by simp [el,hr]⟩

theorem Study.fork (x : Study a b m) (y : Study a c n) :
    Study a (fun s => (b s,c s)) (fun s => m s + n s) := by
  obtain ⟨p,hp⟩ := x
  obtain ⟨q,hq⟩ := y
  refine ⟨fun u f => p u (fun v => q u (fun z => f (v,z))),?_⟩
  intro s
  obtain ⟨l,e,ep,el⟩ := hp s
  obtain ⟨r,h,hp,hr⟩ := hq s
  let cont : B → Cmd (B × C) := fun v f => q (a s) (fun z => f (v,z))
  have d : Executes (cont (b s)) (value s) r (b s,c s) :=
    ⟨fun f => h.out (fun z => f (b s,z)),fun f => h.log (fun z => f (b s,z))⟩
  exact ⟨_,e.seq (f:=cont) d,ep.join hp,by simp [el,hr]⟩

theorem Study.project (x : Study a b m) (u : ∀ s t, b s = b t → c s = c t) : Study a c m := by
  obtain ⟨p,hp⟩ := x
  let pick : B → (C → Prog) → Prog := fun w f =>
    if h : ∃ s, b s = w then f (c h.choose) else .pure .nil
  have same (s) (f : C → Prog) : pick (b s) f = f (c s) := by
    have h : ∃ t, b t = b s := ⟨s,rfl⟩
    simp only [pick,dite_eq_left h,u _ _ h.choose_spec]
  refine ⟨fun z f => p z (fun w => pick w f),?_⟩
  intro s
  obtain ⟨l,e,h,r⟩ := hp s
  refine ⟨l,⟨?_,?_⟩,h,r⟩
  · intro f; rw [e.out,same]
  · intro f; rw [e.log,same]

theorem sum_succ {r : ℕ} (u : Fin (r+1) → ℕ) :
    (∑ i, u i) = u 0 + ∑ i : Fin r, u i.succ := by
  let e : Fin r ↪ Fin (r+1) := ⟨Fin.succ,Fin.succ_injective _⟩
  have p : (univ : Finset (Fin (r+1))) = insert 0 (univ.map e) := by
    ext i
    refine iff_of_true (mem_univ i) ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_map.mpr ⟨j,mem_univ _,rfl⟩)
  have q : (0 : Fin (r+1)) ∉ univ.map e := by
    intro h
    obtain ⟨j,_,eq⟩ := mem_map.mp h
    exact Fin.succ_ne_zero j eq
  rw [p,sum_insert q,sum_map]
  rfl

theorem Study.batch {r : ℕ} (f : Sample k → Fin r → B) (u : Sample k → Fin r → ℕ)
    (x : ∀ i, Study a (fun s => f s i) (fun s => u s i)) :
    Study a f (fun s => ∑ i, u s i) := by
  induction r with
  | zero =>
    refine ⟨fun _ g => g Fin.elim0,fun s => ⟨[],?_,by simp [Inside],by simp⟩⟩
    rw [show f s = Fin.elim0 by funext i; exact Fin.elim0 i]
    exact Executes.ret _ _
  | succ r ih =>
    have z := ih (fun s i => f s i.succ) (fun s i => u s i.succ) (fun i => x i.succ)
    simp only [sum_succ]
    refine ((x 0).fork z).project ?_
    intro s t h
    obtain ⟨l,r⟩ := Prod.mk.inj h
    funext i
    exact Fin.cases l (fun j => congrFun r j) i

theorem Study.id : Study a a (fun _ => 0) := by
  refine ⟨fun x f => f x,fun s => ⟨[],Executes.ret _ _,by simp [Inside],rfl⟩⟩

theorem Study.keep (x : Study a b m) : Study a (fun s => (a s,b s)) m := by
  simpa only [zero_add] using (Study.id.fork x)

end
end HeapBounds.HeldVisit.Physical


#print axioms HeapBounds.HeldVisit.Physical.Study.batch
