import MSSC.SweepLayout

/-! Reduce the packet obligation to preparing the template and
supplying the streams for one invocation at a time. -/
namespace MSSC.RAM.Flow.SweepK
open Covering Covering.Bundle ExactFilter ScoreK BundleK CollectK

variable {V H W T a d A B : Nat} {m t v : Mem} {R : Nat → Prop} {c : Cmd}

variable {n β k i j q L J b K x t₀ : Nat} {r : Roles} {f g h : Table n}
    (p : Part n) (ps : List (Part n))

variable {I z y : Nat} {ls : List (Join.Label n)}

variable {δ : Type} {U S : Nat → Prop} {w : Mem} {ws : List (Nat × Nat)}
    {root base work : Part n → Nat} {labels : Part n → List (Join.Label n)}
    {body : Cmd} {tasks : List δ} {jobs : δ → List Request} {cost : δ → Nat}

def program (j : Nat) (body : Cmd) := Cmd.seq (init j) (command body)

def time (ws : List (Nat × Nat)) (tasks : List δ) (cost : δ → Nat) :=
  8*ws.length+9+charge tasks cost

theorem program_eval (hn : 1 ≤ n) (pos : 0 < V) (quiet : Quiet R)
    (whole : ∀ p ∈ ps, p.plan.Whole p.field)
    (width : ∀ p ∈ ps, 2*n+2*(p.maps i).bits+7 ≤ W)
    (layout : Layout ps β k f g h q i B j J H W d x y a b R v ws U S w
      root base work labels tasks.length)
    (cover : ((tasks.flatMap jobs).map erase).Perm (allRequests ps id (slotOf base labels)
      (fun _ _ => 0) labels β k f g h i V))
    (run : Schedule body H W x y V d (Avoid U (slots ps base labels)) w tasks jobs cost)
    (anc : Anchor R v m) (zero : m 2 = 0) (one : m 3 = 1) (mod : m 46 = V) :
    ∃ t l, l ≤ time ws tasks cost ∧ Eval H W (program j body) m t l ∧
      t 2 = 0 ∧ t 3 = 1 ∧ t 46 = V ∧ t 55 = m 55 ∧ t 54 = m 54 ∧ Frame R m t ∧
      Directory S t H W d (ps.map root) ∧
      (∀ p ∈ ps, ∃ a b z ls I, StageK.Seed p β k f g h q i V B j J I H W S t
        (root p) a b z ls) := by
  obtain ⟨s,setup,z,o,len,cap,acc,frame,image⟩ :=
    layout.image.run quiet anc zero one layout.give
  have same : Anchor S w s := fun l hl => image l (layout.live _ hl)
  have low (p : Part n) (hp : p ∈ ps) : 80 ≤ base p := by
    obtain ⟨_,_,rd⟩ := layout.ready p hp
    exact rd.low
  have keys (p : Part n) (hp : p ∈ ps) : (labels p).Perm (id p).keys := by
    obtain ⟨_,_,rd⟩ := layout.ready p hp
    exact rd.keys
  have input (p : Part n) (hp : p ∈ ps) :
      QuotaK.Tape s (base p) (blank p i (work p) (labels p)) := by
    obtain ⟨_,_,rd⟩ := layout.ready p hp
    exact rd.change p same
  have room : Enough W s (tasks.flatMap jobs) := enough_erase.mp
    (enough_parts ps id _ _ _ cover layout.apart.nodup keys whole pos width
      (fun p hp => blank_zero p (input p hp)))
  let A := Avoid U (slots ps base labels)
  have sub (l : Nat) (hl : R l) : A l := by
    refine ⟨layout.live _ (layout.sub _ hl),?_⟩
    intro h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact layout.fixed _ hp hl
  have clear (p : Part n) (hp : p ∈ ps) : ¬ A (slotOf base labels p) :=
    fun h => h.2 (List.mem_map_of_mem hp)
  have ptr := (same _ layout.table.reg).trans layout.table.base
  obtain ⟨t,l,le,ev,zero',one',ptr',mod',cap',acc',fr,delta⟩ :=
    command_eval ptr ((image _ layout.start.1).trans layout.start.2)
      ((image _ layout.len.1).trans layout.len.2) z o (len.trans mod) layout.table.low
      layout.mid layout.sep layout.last (fun l hl => layout.hold l ⟨hl.1.1,hl.2⟩)
      layout.fits run (fun l hl => image l hl.1.1)
      (targets_of_perm cover low layout.endAt) (clear_of_perm cover clear) room
  have final := anchor_after ps delta (ptr'.trans ptr.symm) layout.hold image cover
  have held : Anchor (Avoid S (slots ps base labels)) w t :=
    fun l hl => final l ⟨layout.live _ hl.1,hl.2⟩
  refine ⟨_,_,Nat.add_le_add_left le _,setup.seq ev,zero',one',mod',cap'.trans cap,
    acc'.trans acc,frame.trans ?_,directory_transfer layout.table ?_ (slots_low ps low labels) held,?_⟩
  · intro l hl
    exact fr l (Or.imp_left (sub l) hl)
  · rw [List.length_map]
    exact layout.clear
  · intro p hp
    obtain ⟨a',I,rd⟩ := layout.ready p hp
    have out := packets_of_delta cover low layout.endAt layout.apart keys input delta p hp
    exact ⟨a',_,_,_,I,rd.finish p hn held
      ((final _ (layout.pad p hp)).trans (located_zero rd.found)) out⟩

/-- The read charge is per occurrence, independently of how the jobs
are packed. The remaining 8 per batch includes the last read test. -/
theorem time_eq (ws : List (Nat × Nat)) (kernel : δ → Nat)
    (cover : ((tasks.flatMap jobs).map erase).Perm
      (allRequests ps id (slotOf base labels) (fun _ _ => 0) labels β k f g h i V))
    (keys : ∀ p ∈ ps, (labels p).Perm p.keys) :
    time ws tasks (fun u => kernel u + 23*(jobs u).length + 1) =
      (tasks.map kernel).sum + 23*(active ps).length + 8*tasks.length + 8*ws.length + 26 := by
  have eq : (tasks.map fun u => (jobs u).length).sum = (active ps).length :=
    (cover_length tasks jobs ps labels id _ _ _ _ _ _ _ _ cover keys).trans (keyCount_eq ps)
  rw [← eq]
  unfold time charge
  clear eq cover
  induction tasks with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

end MSSC.RAM.Flow.SweepK
