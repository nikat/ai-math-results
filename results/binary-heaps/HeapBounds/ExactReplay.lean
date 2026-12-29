import HeapBounds.OrderDraw

/-!
# Complete description of a staged transcript by marked inequalities

Each observed build fixes precisely the ancestor and directed-sibling
inequalities. The reverse implication follows the physical comparisons
back through the promoted roots of the two insertions.
-/
namespace HeapBounds.HeldVisit.Posterior
open HeapBounds.Shuffle HeapBounds.Shuffle.Early HeapBounds.Seven
open HeapBounds.EarlyProgram HeapBounds.MarkedBuild Finset
open HeapBounds.Truncation.Concrete
open scoped Classical
noncomputable section
namespace Exact
open HeapBounds.OrdinaryFifteen (down7 put7)

def L2 (a : Triple) : Condition := fun v => a.known → v a.first > v a.other
def L3 (a : Triple) : Condition := fun v => Higher v a.root [a.first,a.other] ∧ L2 a v
def L6 (a b : Triple) (k : Bool) : Condition := fun v =>
  (L3 a v ∧ L3 b v) ∧ (k → v a.root > v b.root)
def L7 (w : Block) : Condition := fun v =>
  Higher v w.root (below7 w) ∧ L6 w.first w.other w.known v
def L14 (w b : Block) (k : Bool) : Condition := fun v =>
  (L7 w v ∧ L7 b v) ∧ (k → v w.root > v b.root)
def L15 (z : Ready) : Condition := fun v =>
  Higher v z.root (z.first.keys ++ z.other.keys) ∧ L14 z.first z.other z.known v
def L31 (z : Staged) : Condition := fun v =>
  L14 z.held.win z.held.alt true v ∧ L15 z.ready v

theorem local2 (a : Triple) : LocalTo [a.first,a.other] (L2 a) :=
  fun _ _ e => imp_congr_right fun _ => e _ (by simp) _ (by simp)

theorem local3 (a : Triple) : LocalTo a.keys (L3 a) := (local2 _).top _

theorem local6 (a b : Triple) (k : Bool) :
    LocalTo (a.keys ++ b.keys) (L6 a b k) :=
  fun _ _ e => and_congr ((local3 a).both (local3 b) e)
    (imp_congr_right fun _ => e _ (List.mem_append_left _ List.mem_cons_self)
      _ (List.mem_append_right _ List.mem_cons_self))

theorem local7 (w : Block) : LocalTo w.keys (L7 w) := (local6 _ _ _).top _

theorem local14 (w b : Block) (k : Bool) :
    LocalTo (w.keys ++ b.keys) (L14 w b k) :=
  fun _ _ e => and_congr ((local7 w).both (local7 b) e)
    (imp_congr_right fun _ => e _ (List.mem_append_left _ List.mem_cons_self)
      _ (List.mem_append_right _ List.mem_cons_self))

theorem local15 (z : Ready) : LocalTo z.keys (L15 z) := (local14 _ _ _).top _

theorem local31 (z : Staged) : LocalTo z.labels (L31 z) :=
  (((local14 _ _ _).both (local15 _)).free _).free _

theorem larger {v : Val} {x y : ℕ} {l : Word} (h : Higher v y l) :
    Higher v x (y::l) ↔ v x > v y :=
  ⟨fun t => t _ List.mem_cons_self,fun t _ j => (List.mem_cons.mp j).elim
    (fun e => e ▸ t) (fun e => lt_trans (h _ e) t)⟩

theorem high3 {a : Triple} {v : Val} {x : ℕ} (h : L3 a v) :
    Higher v x a.keys ↔ v x > v a.root := larger h.1

theorem high7 {a : Block} {v : Val} {x : ℕ} (h : L7 a v) :
    Higher v x a.keys ↔ v x > v a.root := larger h.1

theorem l7_iff (a : Block) (v : Val) :
    L7 a v ↔ v a.root > v a.first.root ∧ v a.root > v a.other.root ∧
      L6 a.first a.other a.known v := by
  rw [L7,below7,higher_append,← and_assoc]
  exact and_congr_left fun h => and_congr (high3 h.1.1) (high3 h.1.2)

theorem l15_iff (a : Ready) (v : Val) :
    L15 a v ↔ v a.root > v a.first.root ∧ v a.root > v a.other.root ∧
      L14 a.first a.other a.known v := by
  rw [L15,higher_append,← and_assoc]
  exact and_congr_left fun h => and_congr (high7 h.1.1) (high7 h.1.2)

def Heard (v : Val) (h : Log) := ∀ e ∈ h, Answers v e

theorem Heard.append {v : Val} {l r : Log} (a : Heard v l) (b : Heard v r) : Heard v (l++r) :=
  fun _ j => (List.mem_append.mp j).elim (a _) (b _)

theorem Heard.gt {v : Val} {l : Log} {x y : ℕ} (h : Heard v l) (g : v x > v y) :
    Heard v (⟨y,x,false⟩::l) :=
  fun _ j => (List.mem_cons.mp j).elim
    (fun e => e.symm ▸ (show Answers v ⟨y,x,false⟩ from by simp [Answers,g])) (h _)

theorem Heard.lt {v : Val} {l : Log} {x y : ℕ} (h : Heard v l) (g : v y > v x) :
    Heard v (⟨y,x,true⟩::l) :=
  fun _ j => (List.mem_cons.mp j).elim
    (fun e => e.symm ▸ (show Answers v ⟨y,x,true⟩ from by simp [Answers,g.le])) (h _)

theorem Heard.nil (v : Val) : Heard v [] := by simp [Heard]

theorem build3 (v : Val) (x i j : ℕ) :
    ∃ t h, Executes (make3 x i j) v h t ∧ ∀ u, L3 t u → Heard u h := by
  by_cases win : v i > v j
  · by_cases p : v x > v i
    · refine ⟨⟨x,i,j,true⟩,_,((Executes.ret _ v).gt p _).gt win _,fun u h => ?_⟩
      exact ((Heard.nil u).gt (h.1 i (by simp))).gt (h.2 rfl)
    · refine ⟨⟨i,x,j,false⟩,_,((Executes.ret _ v).le p _).gt win _,fun u h => ?_⟩
      exact ((Heard.nil u).lt (h.1 x (by simp))).gt (h.1 j (by simp))
  · by_cases p : v x > v j
    · refine ⟨⟨x,j,i,true⟩,_,((Executes.ret _ v).gt p _).le win _,fun u h => ?_⟩
      exact ((Heard.nil u).gt (h.1 j (by simp))).lt (h.2 rfl)
    · refine ⟨⟨j,x,i,false⟩,_,((Executes.ret _ v).le p _).le win _,fun u h => ?_⟩
      exact ((Heard.nil u).lt (h.1 x (by simp))).lt (h.1 i (by simp))

def Lift7 (a b : Triple) (z : Block) (v : Val) :=
  (z.known → z.first.root = a.root) ∧ (z.known = false → z.root = a.root) ∧
    L6 a b true v

theorem put_run (v : Val) (x i j : ℕ) (a b : Triple)
    (old : ∀ u : Val, u a.root > u i → u i > u j → L3 a u) :
    ∃ w l, Executes (put7 x i j a b) v l w ∧ (w.known → w.root = x) ∧
      ∀ u, L7 w u → Lift7 a b w u ∧ u i > u j ∧ Heard u l := by
  let c := 6 + (!a.known).toNat
  by_cases high : v x > v i
  · by_cases win : v x > v a.root
    · refine ⟨⟨x,⟨a.root,i,j,true⟩,b,true,c+1⟩,_,
        ((Executes.ret _ v).gt win _).gt high _,fun _ => rfl,fun u t => ?_⟩
      have h := (l7_iff _ _).mp t
      have one : u x > u a.root := h.1
      have two : u a.root > u i := h.2.2.1.1.1 _ List.mem_cons_self
      have three : u i > u j := h.2.2.1.1.2 rfl
      exact ⟨⟨fun _ => rfl,by simp,⟨old u two three,h.2.2.1.2⟩,h.2.2.2⟩,
        three,((Heard.nil _).gt one).gt (lt_trans two one)⟩
    · refine ⟨⟨a.root,⟨x,i,j,true⟩,b,false,c+1⟩,_,
        ((Executes.ret _ v).le win _).gt high _,by simp,fun u t => ?_⟩
      have h := (l7_iff _ _).mp t
      have one : u a.root > u x := h.1
      have two : u x > u i := h.2.2.1.1.1 _ List.mem_cons_self
      have three : u i > u j := h.2.2.1.1.2 rfl
      exact ⟨⟨by simp,fun _ => rfl,⟨old u (lt_trans two one) three,h.2.2.1.2⟩,fun _ => h.2.1⟩,
        three,((Heard.nil _).lt one).gt two⟩
  · refine ⟨⟨a.root,⟨i,x,j,false⟩,b,false,c⟩,_,(Executes.ret _ v).le high _,
      by simp,fun u t => ?_⟩
    have h := (l7_iff _ _).mp t
    have one : u a.root > u i := h.1
    have two : u i > u x := h.2.2.1.1.1 _ List.mem_cons_self
    have three : u i > u j := h.2.2.1.1.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    exact ⟨⟨by simp,fun _ => rfl,⟨old u one three,h.2.2.1.2⟩,fun _ => h.2.1⟩,
      three,(Heard.nil _).lt two⟩

theorem down_run (v : Val) (x : ℕ) (a b : Triple) :
    ∃ w l, Executes (fun k => down7 x a b k) v l w ∧ (w.known → w.root = x) ∧
      ∀ u, L7 w u → Lift7 a b w u ∧ Heard u l := by
  have usual : ∀ u : Val, u a.root > u a.first → u a.first > u a.other → L3 a u := by
    intro u m n
    refine ⟨?_,fun _ => n⟩
    simp [Higher,m,lt_trans n m]
  by_cases known : a.known
  · obtain ⟨w,l,r,p,m⟩ := put_run v x a.first a.other a b usual
    exact ⟨w,l,by simpa only [down7,known,ite_true] using r,p,
      fun u h => ⟨(m u h).1,(m u h).2.2⟩⟩
  simp only [down7,known]
  by_cases win : v a.first > v a.other
  · obtain ⟨w,l,r,p,m⟩ := put_run v x a.first a.other a b usual
    exact ⟨w,_,r.gt win _,p,fun u h =>
      ⟨(m u h).1,((m u h).2.2).gt (m u h).2.1⟩⟩
  · obtain ⟨w,l,r,p,m⟩ := put_run v x a.other a.first a b (by
      intro u j k; simp [L3,L2,known,Higher,j,lt_trans k j])
    exact ⟨w,_,r.le win _,p,fun u h =>
      ⟨(m u h).1,((m u h).2.2).lt (m u h).2.1⟩⟩

theorem build7 (v : Val) (s : SevenInput) :
    ∃ w h, Executes s.make v h w ∧ ∀ u, L7 w u → Heard u h := by
  obtain ⟨a,l,f,fa⟩ := build3 v s.a s.i s.j
  obtain ⟨b,r,g,gb⟩ := build3 v s.b s.s s.t
  let next := fun (i j : Triple) (k : Block → Prog) => greater i.root j.root
    (down7 s.x i j k) (down7 s.x j i k)
  by_cases win : v a.root > v b.root
  · obtain ⟨z,h,u,_,t⟩ := down_run v s.x a b
    have step : Executes (next a b) v (⟨b.root,a.root,false⟩::h) z := u.gt win _
    refine ⟨z,_,f.seq (f := fun a k => make3 s.b s.s s.t (fun b => next a b k))
      (g.seq (f := next a) step),fun q o => ?_⟩
    obtain ⟨⟨_,_,⟨i,j⟩,m⟩,p⟩ := t q o
    exact (fa q i).append ((gb q j).append (p.gt (m rfl)))
  · obtain ⟨z,h,u,_,t⟩ := down_run v s.x b a
    have step : Executes (next a b) v (⟨b.root,a.root,true⟩::h) z := u.le win _
    refine ⟨z,_,f.seq (f := fun a k => make3 s.b s.s s.t (fun b => next a b k))
      (g.seq (f := next a) step),fun q o => ?_⟩
    obtain ⟨⟨_,_,⟨i,j⟩,m⟩,p⟩ := t q o
    exact (fa q j).append ((gb q i).append (p.lt (m rfl)))

def Aligned (w z : Block) (u : Val) : Prop :=
  (z.known → u w.root > u z.first.root) ∧
  (z.known = false → u w.root > u z.root)

theorem Aligned.was {w z : Block} {a b : Triple} {u : Val}
    (p : Aligned w z u) (t : Lift7 a b z u) : u w.root > u a.root ∧ u w.root > u b.root := by
  have h : u w.root > u a.root := by
    cases c : z.known with
    | true => rw [← t.1 c]; exact p.1 c
    | false => rw [← t.2.1 c]; exact p.2 c
  exact ⟨h,lt_trans (t.2.2.2 rfl) h⟩

theorem align_run (v : Val) (x : ℕ) (w : Block) :
    ∃ z l, Executes (align7 x w) v l z ∧ (z.known → z.root = x) ∧
      ∀ u, L7 z u → Aligned w z u → L7 w u ∧ Heard u l := by
  by_cases known : w.known
  · obtain ⟨z,l,r,q,t⟩ := down_run v x w.first w.other
    refine ⟨z,l,by unfold align7; simpa only [known,ite_true] using r,q,fun u h p => ?_⟩
    obtain ⟨i,j⟩ := t u h
    exact ⟨(l7_iff _ _).mpr ⟨(p.was i).1,(p.was i).2,by rw [known]; exact i.2.2⟩,j⟩
  unfold align7
  simp only [known]
  by_cases first : v w.first.root > v w.other.root
  · obtain ⟨z,l,r,q,t⟩ := down_run v x w.first w.other
    refine ⟨z,_,r.gt first _,q,fun u h p => ?_⟩
    obtain ⟨i,j⟩ := t u h
    exact ⟨(l7_iff _ _).mpr ⟨(p.was i).1,(p.was i).2,i.2.2.1,fun _ => i.2.2.2 rfl⟩,
      j.gt (i.2.2.2 rfl)⟩
  · obtain ⟨z,l,r,q,t⟩ := down_run v x w.other w.first
    refine ⟨z,_,r.le first _,q,fun u h p => ?_⟩
    obtain ⟨i,j⟩ := t u h
    exact ⟨(l7_iff _ _).mpr ⟨(p.was i).2,(p.was i).1,i.2.2.1.symm,fun c => (known c).elim⟩,
      j.lt (i.2.2.2 rfl)⟩

theorem placement (v : Val) (x : ℕ) (w b : Block) :
    ∃ a m, Executes (fun k => align7 x w (fun z => placeReady x w b z k)) v m a ∧
      ∀ u, L15 a u → L14 w b true u ∧ Heard u m := by
  obtain ⟨z,l,pre,info,m⟩ := align_run v x w
  let f := placeReady x w b
  have normal {u : Val} (a : L15 ⟨w.root,z,b,false⟩ u) :
      L14 w b true u ∧ Heard u l ∧ u w.root > u z.root := by
    have h := (l15_iff _ _).mp a
    have vz : L7 z u := h.2.2.1.1
    obtain ⟨i,j⟩ := m u vz ⟨fun _ => lt_trans ((l7_iff _ _).mp vz).1 h.1,fun _ => h.1⟩
    exact ⟨⟨⟨i,h.2.2.1.2⟩,fun _ => h.2.1⟩,j,h.1⟩
  by_cases known : z.known
  · by_cases win : v x > v w.root
    · have ok : Executes (f z) v [⟨w.root,x,false⟩] ⟨x,{z with root := w.root},b,true⟩ := by
        have a : f z = fun k => greater x w.root (k ⟨x,{z with root := w.root},b,true⟩)
            (k ⟨w.root,z,b,false⟩) := by funext k; simp only [f,placeReady,known,ite_true]
        rw [a]
        exact (Executes.ret _ _).gt win _
      refine ⟨_,_,pre.seq (f := f) ok,fun u t => ?_⟩
      have h := (l15_iff _ _).mp t
      have low := (l7_iff _ _).mp h.2.2.1.1
      have vz : L7 z u := (l7_iff _ _).mpr
        ⟨by rw [info known]; exact lt_trans low.1 h.1,
          by rw [info known]; exact lt_trans low.2.1 h.1,low.2.2⟩
      obtain ⟨i,j⟩ := m u vz ⟨fun _ => low.1,by simp [known]⟩
      exact ⟨⟨⟨i,h.2.2.1.2⟩,h.2.2.2⟩,j.append ((Heard.nil u).gt h.1)⟩
    · have ok : Executes (f z) v [⟨w.root,x,true⟩] ⟨w.root,z,b,false⟩ := by
        have a : f z = fun k => greater x w.root (k ⟨x,{z with root := w.root},b,true⟩)
            (k ⟨w.root,z,b,false⟩) := by funext k; simp only [f,placeReady,known,ite_true]
        rw [a]
        exact (Executes.ret _ _).le win _
      refine ⟨_,_,pre.seq (f := f) ok,fun u t => ?_⟩
      obtain ⟨i,j,q⟩ := normal t
      rw [info known] at q
      exact ⟨i,j.append ((Heard.nil u).lt q)⟩
  · have ok : Executes (f z) v [] ⟨w.root,z,b,false⟩ := by
      have a : f z = fun k => k ⟨w.root,z,b,false⟩ := by funext k; simp [f,placeReady,known]
      rw [a]; exact Executes.ret _ _
    refine ⟨_,_,pre.seq (f := f) ok,fun u t => ?_⟩
    obtain ⟨i,j,_⟩ := normal t
    exact ⟨i,j.append (.nil _)⟩

theorem build15 (v : Val) (s : ReadyInput) :
    ∃ z h, Executes s.make v h z ∧ ∀ u, L15 z u → Heard u h := by
  obtain ⟨i,l,f,bi⟩ := build7 v s.a
  obtain ⟨j,r,g,bj⟩ := build7 v s.b
  by_cases win : v i.root > v j.root
  · obtain ⟨z,m,e,d⟩ := placement v s.x i j
    have step : Executes (fillReady s.x i j) v (⟨j.root,i.root,false⟩::m) z := e.gt win _
    refine ⟨z,_,f.seq (f := fun i k => s.b.make fun j => fillReady s.x i j k)
      (g.seq (f := fillReady s.x i) step),fun u h => ?_⟩
    obtain ⟨⟨⟨a,b⟩,t⟩,q⟩ := d u h
    exact (bi u a).append ((bj u b).append (q.gt (t rfl)))
  · obtain ⟨z,m,e,d⟩ := placement v s.x j i
    have step : Executes (fillReady s.x i j) v (⟨j.root,i.root,true⟩::m) z := e.le win _
    refine ⟨z,_,f.seq (f := fun i k => s.b.make fun j => fillReady s.x i j k)
      (g.seq (f := fillReady s.x i) step),fun u h => ?_⟩
    obtain ⟨⟨⟨a,b⟩,t⟩,q⟩ := d u h
    exact (bi u b).append ((bj u a).append (q.lt (t rfl)))

theorem build14 (v : Val) (a b : SevenInput) :
    ∃ d h, Executes (orientTwo a b) v h d ∧ ∀ u, L14 d.win d.alt true u → Heard u h := by
  obtain ⟨i,l,f,bi⟩ := build7 v a
  obtain ⟨j,r,g,bj⟩ := build7 v b
  let choose := fun (j m : Block) (k : Duo → Prog) =>
    greater j.root m.root (k ⟨j,m⟩) (k ⟨m,j⟩)
  by_cases win : v i.root > v j.root
  · have cmp : Executes (choose i j) v [⟨j.root,i.root,false⟩] ⟨i,j⟩ :=
      (Executes.ret _ _).gt win _
    refine ⟨_,_,f.seq (f := fun i k => b.make (fun j => choose i j k))
      (g.seq (f := choose i) cmp),fun u h => ?_⟩
    exact (bi u h.1.1).append ((bj u h.1.2).append ((Heard.nil u).gt (h.2 rfl)))
  · have cmp : Executes (choose i j) v [⟨j.root,i.root,true⟩] ⟨j,i⟩ :=
      (Executes.ret _ _).le win _
    refine ⟨_,_,f.seq (f := fun i k => b.make (fun j => choose i j k))
      (g.seq (f := choose i) cmp),fun u h => ?_⟩
    exact (bi u h.1.2).append ((bj u h.1.1).append ((Heard.nil u).lt (h.2 rfl)))

theorem reverse {i : Inventory31} {h : Log} {z : Staged} {v : Val}
    (e : Executes i.make v h z) : ∀ u, L31 z u → Heard u h := by
  obtain ⟨d,l,f,a⟩ := build14 v i.a i.b
  obtain ⟨b,r,g,t⟩ := build15 v i.partner
  let k := fun (m : Duo) (t : Staged → Prog) => i.partner.make (fun y => t ⟨i.x,i.y,m,y⟩)
  have q : Executes (k d) v r ⟨i.x,i.y,d,b⟩ :=
    ⟨fun j => g.out (fun y => j ⟨i.x,i.y,d,y⟩),fun j => g.log (fun y => j ⟨i.x,i.y,d,y⟩)⟩
  have run : Executes i.make v (l++r) ⟨i.x,i.y,d,b⟩ := f.seq (f := k) q
  have same := (trace_stop e (fun _ => .nil)).symm.trans (trace_stop run (fun _ => .nil))
  obtain ⟨rfl,rfl⟩ := unique_return e run (by rw [same])
  exact fun u h => (a u h.1).append (t u h.2)
end Exact
end
end HeapBounds.HeldVisit.Posterior
#print axioms HeapBounds.HeldVisit.Posterior.Exact.reverse
