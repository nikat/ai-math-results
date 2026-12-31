import MSSC.ChunkRebase
import MSSC.ChunkHandoff
import MSSC.ChunkHeld
import MSSC.ChunkPrice

/-! The buffered reader only needs space for this split's open keys.
A local report-count bound is absent from its preconditions. -/
namespace MSSC.RAM.Flow.ChunkK
open Covering Covering.Bundle ExactFilter ScoreK BundleK

variable {V H W T a d A B : Nat} {m t v : Mem} {R : Nat → Prop} {c : Cmd}
variable {n β k i j q L J b K x t₀ : Nat} {r : Roles} {f g h : Table n}
    (p : Part n) (ps : List (Part n))
variable {I z y : Nat} {ls : List (Join.Label n)}

def localCmd (j J : Nat) := Cmd.seq (StageK.command j J)
  (.seq (.seq StageK.zeroOne relocate) correction)

def workItem (β k : Nat) (f g h : Table n) (q i V x : Nat) : BundleK.Job :=
  ⟨x,count V (p.genuine β k f g h),(p.genuine β k f g h).cap,
    StageK.cost p i + trialTime p β k f g h i V (AxisK.digits n β q) + 70⟩

theorem runs (hn : 1 ≤ n) (whole : p.plan.Whole p.field) (hk : k ≤ β)
    (pos : 0 < V) (fits : V ≤ 2^q) (bits : AxisK.digits n β q+4 ≤ W)
    (width : 2*n+2*(p.maps i).bits+7 ≤ W)
    (rd : StageK.Seed p β k f g h q i V 0 j J I H W R v x a b z ls)
    (room : PayK.reservedLimit n b (2^(p.maps i).bits) ls.length (storage n ls.length) ≤
      x-offset (I-1)-3) :
    Runs (localCmd j J) V H W R v (workItem p β k f g h q i V x) := by
  refine ⟨rd.found.far.down (by change x ≤ KeyK.within (p.stage i) x; rw [KeyK.within_eq]; omega),?_⟩
  intro m anc _ one mod ptr
  obtain ⟨u,first,ready,keep⟩ := handoff p hn whole pos width rd anc one mod ptr
  obtain ⟨w,second,z',o',data,hold⟩ :=
    relocate_ready p.plan p.field p.opened p.maps ready room whole pos width
  obtain ⟨t,l,time,third,zero,unit,answer,cap,save⟩ :=
    post_eval p data whole hk pos width bits fits z' o' rd.allowed
  refine ⟨_,_,?_,first.seq (second.seq third),zero,unit,answer,cap,?_⟩
  · rw [rd.keys.length_eq] at time
    simp only [workItem,trialTime,relocateTime]
    omega
  · intro j hj
    rw [save _ hj]
    have low := ready.lo
    rw [reserve_eq] at room
    have := Nat.two_pow_pos (p.maps i).bits
    have := Nat.two_pow_pos n
    obtain ⟨st,ne,off⟩ := held_region (i:=i) p low (by omega) rd.allowed j hj
    exact (hold _ st.1.1 ne off).trans (keep _ hj)

end MSSC.RAM.Flow.ChunkK
