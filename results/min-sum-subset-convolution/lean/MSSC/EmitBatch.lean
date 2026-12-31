import MSSC.EmitVisit
import MSSC.EmitStack

/-! Read a run of positive payloads backwards without destroying it.
Invoke the client once per matching pair. -/
namespace MSSC.RAM.Flow.OrderK
open List

variable {H W w a b c r i j N T : Nat} {m s t : Mem}
  {act : Cmd} {ds expected : List Report} {ps : List Int} {x y : Int}
  {R : Mem → List Report → Prop} {work : Nat → Prop}

def visitRun (act : Cmd) := Cmd.loop 17 2 (.seq pop act)

def Unchanged (work : Nat → Prop) (m t : Mem) :=
  ∀ j, j < 15 ∨ 17 < j → ¬work j → t j = m j

theorem Visitor.low (v : Visitor act H W T b N work R expected) (hj : j ≤ 33) : ¬ work j :=
  fun h => Nat.not_lt_of_ge hj (v.reserved j h).1

theorem Visitor.stack (v : Visitor act H W T b N work R expected) (lo : b ≤ j) (hi : j < b+N) :
    ¬work j := by
  intro h
  have := (v.reserved j h).2
  unfold Away at this
  omega

theorem visitRun_eval (v : Visitor act H W T b N work R expected)
    (h : R m ds) (want : ds ++ ps.map (fun p => (p,y)) <+: expected)
    (zero : m 2 = 0) (one : m 3 = 1) (val : m 14 = y)
    (ptr : m 16 = ↑(b+ps.length : Nat)) (len : m 17 = ps.length)
    (src : Stack m b ps) (lo : 80 ≤ b) (last : Addr H W (b+N))
    (size : ps.length ≤ N) (fit : ∀ p ∈ ps, Data W p) :
    ∃ t l, l ≤ ps.length*(T+5)+1 ∧ Eval H W (visitRun act) m t l ∧
      R t (ds ++ ps.map (fun p => (p,y))) ∧ Unchanged work m t := by
  have reg := last.down (j:=17) (by omega)
  induction ps generalizing m ds with
  | nil => exact ⟨m,1,by simp,.done reg (by rw [len]; simp),by simpa,fun _ _ _ => rfl⟩
  | cons p ps ih =>
    rw [List.length_cons] at size ptr len ⊢
    rw [List.map_cons,←List.singleton_append,←List.append_assoc] at want ⊢
    obtain ⟨s,ev,s₁,s₂,top,keep⟩ := pop_eval ptr len src one lo
      (last.down (by omega)) (fit _ List.mem_cons_self)
    have fr (j : Nat) (hj : j < 15 ∨ 17 < j) : s j = m j :=
      keep j (by omega) (by omega) (by omega)
    have fresh := v.stable h (t:=s) (fun j hj _ => fr j (by omega))
    have first : ds ++ [(p,y)] <+: expected := List.IsPrefix.trans ⟨_,rfl⟩ want
    obtain ⟨u,l,time,call,ok,hold⟩ := v.visit fresh ((fr _ (by decide)).trans zero)
      ((fr _ (by decide)).trans one) top ((fr _ (by decide)).trans val) first
    have same (j : Nat) (hj : j < 15 ∨ 17 < j) (nw : ¬work j) :=
      (hold j nw).trans (fr j hj)
    have z := (same 2 (by decide) (v.low (by decide))).trans zero
    obtain ⟨t,k,cost,run,ans,frame⟩ := ih ok want z
      ((same 3 (by decide) (v.low (by decide))).trans one)
      ((same 14 (by decide) (v.low (by decide))).trans val)
      ((hold 16 (v.low (by decide))).trans s₁) ((hold 17 (v.low (by decide))).trans s₂)
      (stack_congr src.2 (fun j hj high => same j (by omega) (v.stack hj (by omega))))
      (by omega) (fun q hq => fit q (List.mem_cons_of_mem _ hq))
    exact ⟨_,_,by rw [Nat.succ_mul]; omega,.again reg (by omega) (ev.seq call)
      (reg.down (by decide)) (Int.le_of_eq z) run,ans,
      fun j hj nw => (frame j hj nw).trans (same j hj nw)⟩

end MSSC.RAM.Flow.OrderK
