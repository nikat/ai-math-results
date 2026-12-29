import ClockSpectra.Batch
import ClockSpectra.ProfileRay

/-! Products preserving a constant ray cannot complement it. A separate
finite action excludes the pulse. -/
namespace ClockSpectra.Profile
open Window

def verifyRay (g : Pair) (R : Ray) (G : Orbit) :=
  R.valid g && G.check g && decide (translation G.depth one ∉ G.nodes)

theorem ray_sound {g : Pair} {R : Ray} {G : Orbit}
    (h : verifyRay g R G = true) : Resolved g .II 9 := by
  intro P he hg
  subst g
  obtain ⟨h₀,ht⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hr,hg⟩ := Bool.and_eq_true_iff.mp h₀
  refine tests he (by decide) ?_ ?_
  · exact witnesses_sound (S := [([],nul)]) he (by
      simp [witnesses,closed,root,child,tails,nul,next])
  · intro t h
    simp [probes] at h
    rcases h with rfl|rfl
    · exact G.excludes he hg (of_decide_eq_true ht)
    · exact R.excludes he hr

private def certs : List (Pair × Ray × Orbit) := [
  (⟨⟨true,[],[false,true]⟩,⟨true,[false],[false]⟩⟩,⟨[[false],[true],[],[false,true],[false,true,false],[false,true,false,false,true],[false,false,true,false],[false,true,false,false,true,false],[false,false,true,false,false,true]],true,5⟩,⟨3,[0,13,19,30,97,108,114,127]⟩),
  (⟨⟨false,[false],[true]⟩,⟨true,[false],[false]⟩⟩,⟨[[false],[true]],false,1⟩,⟨3,[0,11,19,24,34,37,49,54,73,78,90,93,103,108,116,127]⟩),
  (⟨⟨true,[false,true],[]⟩,⟨true,[false],[false]⟩⟩,⟨[[false],[true],[false,true],[],[false,true,false],[false,true,false,false,true],[false,true,false,false,true,false],[false,false,true,false],[false,false,true,false,false,true]],false,5⟩,⟨3,[0,13,19,30,97,108,114,127]⟩),
  (⟨⟨true,[],[true,false]⟩,⟨true,[false],[false]⟩⟩,⟨[[false],[true],[],[true,false],[false,true,false],[true,false,false,true,false],[false,true,false,false],[false,true,false,false,true,false],[true,false,false,true,false,false]],false,4⟩,⟨3,[0,13,19,30,97,108,114,127]⟩),
  (⟨⟨false,[true],[false]⟩,⟨true,[false],[false]⟩⟩,⟨[[false],[true]],true,1⟩,⟨3,[0,11,19,24,34,37,49,54,73,78,90,93,103,108,116,127]⟩),
  (⟨⟨true,[true,false],[]⟩,⟨true,[false],[false]⟩⟩,⟨[[false],[true],[true,false],[],[false,true,false],[true,false,false,true,false],[false,true,false,false,true,false],[false,true,false,false],[true,false,false,true,false,false]],true,4⟩,⟨3,[0,13,19,30,97,108,114,127]⟩),
  (⟨⟨false,[false,true],[true]⟩,⟨true,[false],[]⟩⟩,⟨[[false],[true],[false,true],[],[false,true,false],[false,true,false,true],[true,false,true],[true,false,true,false]],false,4⟩,⟨3,[0,13,19,30,97,108,114,127]⟩),
  (⟨⟨false,[true],[false,true]⟩,⟨true,[],[false]⟩⟩,⟨[[false],[true],[false,true],[],[false,true,false],[true,false,true],[false,true,false,true],[true,false,true,false]],true,4⟩,⟨3,[0,13,19,30,97,108,114,127]⟩),
  (⟨⟨false,[true,false],[true]⟩,⟨true,[],[false]⟩⟩,⟨[[false],[true],[true,false],[],[false,true,false],[true,false,true],[true,false,true,false],[false,true,false,true]],false,4⟩,⟨3,[0,13,19,30,97,108,114,127]⟩),
  (⟨⟨false,[true],[true,false]⟩,⟨true,[false],[]⟩⟩,⟨[[false],[true],[true,false],[],[false,true,false],[true,false,true,false],[true,false,true],[false,true,false,true]],true,4⟩,⟨3,[0,13,19,30,97,108,114,127]⟩)]

def rayCases : Answers := certs.map (fun q => (q.1,.II))

theorem rayCases_correct : Correct 9 rayCases := by
  have e : certs.all (fun q => verifyRay q.1 q.2.1 q.2.2) = true := by decide +kernel
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact ray_sound (List.all_eq_true.mp e q hq)

end ClockSpectra.Profile
