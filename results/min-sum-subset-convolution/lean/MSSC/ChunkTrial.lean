import MSSC.ChunkTemplate
import MSSC.SweepTrial

/-! Run the ordinary sweep and retain the local storage bounds on
the very same witnesses that supply its output packets. -/
namespace MSSC.RAM.Flow.ChunkK
open Covering Covering.Bundle ExactFilter ScoreK BundleK CollectK SweepK

variable {V H W a d : Nat} {m v : Mem} {R : Nat → Prop}

variable {n β k i j q J b x y : Nat} {f g h : Table n} (ps : List (Part n))

variable {δ : Type} {U S : Nat → Prop} {w : Mem} {ws : List (Nat × Nat)}
    {root base work : Part n → Nat} {labels : Part n → List (Join.Label n)}
    {body : Cmd} {tasks : List δ} {jobs : δ → List Request} {cost : δ → Nat}

theorem program_eval (hn : 1 ≤ n) (pos : 0 < V) (quiet : Quiet R)
    (whole : ∀ p ∈ ps, p.plan.Whole p.field)
    (width : ∀ p ∈ ps, 2*n+2*(p.maps i).bits+7 ≤ W)
    (template : Template ps β k f g h q i j J H W d x y a b R v ws U S w
      root base work labels tasks.length)
    (cover : ((tasks.flatMap jobs).map erase).Perm (allRequests ps id (slotOf base labels)
      (fun _ _ => 0) labels β k f g h i V))
    (run : Schedule body H W x y V d (Avoid U (slots ps base labels)) w tasks jobs cost)
    (anc : Anchor R v m) (zero : m 2 = 0) (one : m 3 = 1) (mod : m 46 = V) :
    ∃ t l, l ≤ SweepK.time ws tasks cost ∧ Eval H W (SweepK.program j body) m t l ∧
      t 2 = 0 ∧ t 3 = 1 ∧ t 46 = V ∧ t 55 = m 55 ∧ t 54 = m 54 ∧ Frame R m t ∧
      Directory S t H W d (ps.map root) ∧
      (∀ p ∈ ps, ∃ a b z ls I, StageK.Seed p β k f g h q i V 0 j J I H W S t
        (root p) a b z ls ∧ PayK.reservedLimit n b (2^(p.maps i).bits) ls.length
          (storage n ls.length) ≤ root p-ScoreK.offset (I-1)-3) := by
  have layout := template.lay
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
    obtain ⟨a',I,rd,bound⟩ := template.ready p hp
    have out := packets_of_delta cover low layout.endAt layout.apart keys input delta p hp
    exact ⟨a',_,_,_,I,rd.finish p hn held
      ((final _ (layout.pad p hp)).trans (located_zero rd.found)) out,bound⟩

end MSSC.RAM.Flow.ChunkK
