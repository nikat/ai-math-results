import MSSC.ShapeCore

/-! Flat input for a split. The target and second-operand slices use
the same record format. A reserved zero after the number of slices
is the workspace of the outer key loop. -/
namespace MSSC.RAM.Flow.ShiftK
open Covering Covering.Quota Covering.Tier ShapeK

variable {n a d : Nat} {m : Mem} {ps : List (Part n)} {test : Part n → Nat}

def encoding (test : Part n → Nat) (ps : List (Part n)) : List Nat :=
  ps.flatMap fun p => [p.positions.length,p.quota,test p] ++ weights p.positions

theorem encoding_cons (test : Part n → Nat) (p : Part n) (ps : List (Part n)) :
    encoding test (p::ps) =
      p.positions.length :: p.quota :: test p :: (weights p.positions ++ encoding test ps) := by
  simp only [encoding,List.flatMap_cons,List.cons_append,List.nil_append]

theorem encoding_length (test : Part n → Nat) (ps : List (Part n)) :
    (encoding test ps).length = span ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [encoding_cons,span_cons]
    simp only [List.length_cons,List.length_append,ih,weights,List.length_map]
    omega

theorem tape_append_iff (xs ys : List Nat) :
    QuotaK.Tape m a (xs ++ ys) ↔ QuotaK.Tape m a xs ∧ QuotaK.Tape m (a+xs.length) ys := by
  induction xs generalizing a with
  | nil => simp [QuotaK.Tape]
  | cons x xs ih =>
    rw [List.cons_append,QuotaK.Tape,ih,QuotaK.Tape,List.length_cons,
      show a+(xs.length+1) = a+1+xs.length by omega,and_assoc]

theorem encoding_iff :
    QuotaK.Tape m a (encoding test ps) ↔ ShapeK.Source m a test ps := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih =>
    rw [encoding_cons,QuotaK.Tape,QuotaK.Tape,QuotaK.Tape,tape_append_iff,
      ih,ShapeK.Source,weights,List.length_map]

theorem encoding_spec (read : QuotaK.Tape m a (encoding test ps)) :
    ShapeK.Source m a test ps := encoding_iff.mp read

theorem encoding_bound (fit : ∀ p ∈ ps, Fits test p) :
    ∀ v ∈ encoding test ps, v ≤ 2^n := by
  intro v hv
  obtain ⟨p,hp,mem⟩ := List.mem_flatMap.mp hv
  rcases List.mem_append.mp mem with head | weight
  · have power : n+1 ≤ 2^n := Nat.lt_two_pow_self
    obtain ⟨h₁,h₂,h₃⟩ := fit p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at head
    omega
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp weight
    exact Nat.pow_le_pow_right (by decide) (Nat.le_of_lt i.isLt)

variable (s : Plan n)

def dataWords :=
  s.B.length :: 0 :: (encoding s.testQuota s.tp ++ encoding (fun _ => 0) s.jp)

theorem dataWords_length : (dataWords s).length = 2+2*(3*s.B.length+n) := by
  rw [dataWords,List.length_cons,List.length_cons,List.length_append,
    encoding_length,encoding_length,span_tp,span_jp]
  omega

theorem dataWords_spec (read : QuotaK.Tape m (d+1) (dataWords s)) :
    m (d+1) = s.B.length ∧ ShapeK.Source m (srcA d) s.testQuota s.tp ∧
      ShapeK.Source m (srcC d s.B.length n) (fun _ => 0) s.jp := by
  rw [dataWords,QuotaK.Tape,QuotaK.Tape,tape_append_iff,encoding_length,span_tp] at read
  exact ⟨read.1,encoding_spec read.2.2.1,encoding_spec read.2.2.2⟩

theorem dataWords_bound : ∀ v ∈ dataWords s, v ≤ 2^n + s.B.length := by
  intro v hv
  rw [dataWords,List.mem_cons,List.mem_cons,List.mem_append] at hv
  rcases hv with rfl | rfl | left | right
  · exact Nat.le_add_left ..
  · exact Nat.zero_le _
  · exact Nat.le_trans (encoding_bound (fits_tp s) v left) (Nat.le_add_right ..)
  · exact Nat.le_trans (encoding_bound (fits_jp s) v right) (Nat.le_add_right ..)

end MSSC.RAM.Flow.ShiftK
