import MSSC.PanelCore

/-! One set of tail and right offsets per outer prefix. The other
stream holds only shifted heads and four words per output request.
Both streams are independent of the input tables and trial modulus. -/
namespace MSSC.RAM.Flow.DocketK
open Covering Covering.Bundle Kron FuseK DonorK GridK MosaicK

variable {n u v b c s r K J w digit : Nat}
    (P : Batch n u v b c s w K) (Z : Engine u v b c s r K J w digit)
    (dest : Part n → Nat) (i : Nat)

def num := (P.parts.map fun p => (P.labels p).length).sum

def records :=
  P.parts.flatMap fun p => (P.labels p).flatMap fun l =>
    [P.rows Z p l,134*2^n+l.1.val,CellSumK.weight p.plan p.field p.maps i l,dest p]

def varying :=
  SweepK.pairs (P.C.parts.heads.map (P.C.leftOffsets Z.hk Z.a₀)) ++ records P Z dest i

def shared :=
  SweepK.pairs (P.C.parts.tails.map (P.C.tailOffsets Z.hk Z.a₀)) ++
    ([0,133*2^n] ++ SweepK.pairs (P.C.parts.right.map (rightOffsets Z.hk Z.b₀ P.C.second P.C.loc)))

theorem jobs_length (β k : Nat) (f g h : Table n) (V : Nat) :
    (P.jobs Z dest β k f g h i V).length = num P := by
  simp only [Batch.jobs,CollectK.allRequests,List.length_flatMap,CollectK.requests_length,num]

theorem jobs_tape (β k : Nat) (f g h : Table n) (V : Nat) :
    CollectK.tape (P.jobs Z dest β k f g h i V) = records P Z dest i := by
  simp only [Batch.jobs,CollectK.allRequests,CollectK.tape,List.flatMap_assoc,
    CollectK.requests,List.flatMap_map,CollectK.Request.words,records,id]

theorem records_length : (records P Z dest i).length = 4*num P := by
  rw [←jobs_tape P Z dest i 0 0 (fun _ => 0) (fun _ => 0) (fun _ => 0) 1,
    CollectK.tape_length,jobs_length]

theorem varying_length :
    (varying P Z dest i).length = 2*P.C.parts.heads.length+4*num P := by
  rw [varying,List.length_append,SweepK.pairs_length,List.length_map,records_length]

theorem shared_length :
    (shared P Z).length = 2*P.C.parts.tails.length+2+2*P.C.parts.right.length := by
  simp only [shared,List.length_append,SweepK.pairs_length,List.length_map,List.length_cons,
    List.length_nil]
  omega

def header :=
  [P.a₁,P.C.parts.heads.length,P.b₁,P.C.parts.tails.length,P.z₁,
   P.a₂,1,P.b₂,P.C.parts.right.length,P.z₂,P.startAt,num P,P.m/K+1]

theorem header_eq (st : Mem) :
    GridK.header (P.G Z st) (P.F Z st) P.startAt (num P) (P.m/K+1) =
      DocketK.header P := by
  simp only [GridK.header,Grid.header,Batch.G,Batch.F,expand,List.length_map,
    List.length_cons,List.length_nil,DocketK.header,List.cons_append,List.nil_append]

end MSSC.RAM.Flow.DocketK
