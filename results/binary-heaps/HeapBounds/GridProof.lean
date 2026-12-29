import HeapBounds.Grid6
import HeapBounds.RadixBridge

/-! The 45 checked layers share all intermediate tables. The final
length and unit filters specialize that computation to the five tests. -/
namespace HeapBounds.Truncation.Routing.Fast
open Fast.Tree Sparse


def report (t : Tree) (digits : ℕ) :=
  Sparse.keep (((view t).filter short).map (finalN digits))

theorem exact_report {k r : ℕ} (h : 50-k = r+1) (d : ℕ) {t : Tree}
    (ht : sweep k (r+1) level50 = t) : (sparseRun k d).Perm (report t d) := by
  have start : List.Perm [(([] : Word),2^112)] (view level50) := by
    simp [view,level50,words,flatten,totalAt,Sparse.keep]
  have path := descend_perm k r start
  rw [ht] at path
  rw [sparseRun,h]
  exact (path.map (finalN d)).filter _

set_option maxHeartbeats 20000000
set_option maxRecDepth 20000
theorem table8 (d : ℕ) : (sparseRun 8 d).Perm (report level8 d) := by
  apply exact_report (r := 41) (by decide)
  rw [sweep,stage50,sweep,stage49,sweep,stage48,sweep,stage47,sweep,stage46,sweep,stage45,
    sweep,stage44,sweep,stage43,sweep,stage42,sweep,stage41,sweep,stage40,sweep,stage39,
    sweep,stage38,sweep,stage37,sweep,stage36,sweep,stage35,sweep,stage34,sweep,stage33,
    sweep,stage32,sweep,stage31,sweep,stage30,sweep,stage29,sweep,stage28,sweep,stage27,
    sweep,stage26,sweep,stage25,sweep,stage24,sweep,stage23,sweep,stage22,sweep,stage21,
    sweep,stage20,sweep,stage19,sweep,stage18,sweep,stage17,sweep,stage16,sweep,stage15,
    sweep,stage14,sweep,stage13,sweep,stage12,sweep,stage11,sweep,stage10,sweep,stage9,
    sweep]

theorem table7 (d : ℕ) : (sparseRun 7 d).Perm (report level7 d) := by
  apply exact_report (r := 42) (by decide)
  rw [sweep,stage50,sweep,stage49,sweep,stage48,sweep,stage47,sweep,stage46,sweep,stage45,
    sweep,stage44,sweep,stage43,sweep,stage42,sweep,stage41,sweep,stage40,sweep,stage39,
    sweep,stage38,sweep,stage37,sweep,stage36,sweep,stage35,sweep,stage34,sweep,stage33,
    sweep,stage32,sweep,stage31,sweep,stage30,sweep,stage29,sweep,stage28,sweep,stage27,
    sweep,stage26,sweep,stage25,sweep,stage24,sweep,stage23,sweep,stage22,sweep,stage21,
    sweep,stage20,sweep,stage19,sweep,stage18,sweep,stage17,sweep,stage16,sweep,stage15,
    sweep,stage14,sweep,stage13,sweep,stage12,sweep,stage11,sweep,stage10,sweep,stage9,
    sweep,stage8,sweep]

theorem table6 (d : ℕ) : (sparseRun 6 d).Perm (report level6 d) := by
  apply exact_report (r := 43) (by decide)
  rw [sweep,stage50,sweep,stage49,sweep,stage48,sweep,stage47,sweep,stage46,sweep,stage45,
    sweep,stage44,sweep,stage43,sweep,stage42,sweep,stage41,sweep,stage40,sweep,stage39,
    sweep,stage38,sweep,stage37,sweep,stage36,sweep,stage35,sweep,stage34,sweep,stage33,
    sweep,stage32,sweep,stage31,sweep,stage30,sweep,stage29,sweep,stage28,sweep,stage27,
    sweep,stage26,sweep,stage25,sweep,stage24,sweep,stage23,sweep,stage22,sweep,stage21,
    sweep,stage20,sweep,stage19,sweep,stage18,sweep,stage17,sweep,stage16,sweep,stage15,
    sweep,stage14,sweep,stage13,sweep,stage12,sweep,stage11,sweep,stage10,sweep,stage9,
    sweep,stage8,sweep,stage7,sweep]

theorem table5 (d : ℕ) : (sparseRun 5 d).Perm (report level5 d) := by
  apply exact_report (r := 44) (by decide)
  rw [sweep,stage50,sweep,stage49,sweep,stage48,sweep,stage47,sweep,stage46,sweep,stage45,
    sweep,stage44,sweep,stage43,sweep,stage42,sweep,stage41,sweep,stage40,sweep,stage39,
    sweep,stage38,sweep,stage37,sweep,stage36,sweep,stage35,sweep,stage34,sweep,stage33,
    sweep,stage32,sweep,stage31,sweep,stage30,sweep,stage29,sweep,stage28,sweep,stage27,
    sweep,stage26,sweep,stage25,sweep,stage24,sweep,stage23,sweep,stage22,sweep,stage21,
    sweep,stage20,sweep,stage19,sweep,stage18,sweep,stage17,sweep,stage16,sweep,stage15,
    sweep,stage14,sweep,stage13,sweep,stage12,sweep,stage11,sweep,stage10,sweep,stage9,
    sweep,stage8,sweep,stage7,sweep,stage6,sweep]

theorem test_of_report {k d lost : ℕ} {t : Tree}
    (h : (sparseRun k d).Perm (report t d))
    (eq : ((report t d).map Prod.snd).sum + lost = 2^112) : massTest k d lost = true :=
  decide_eq_true (((h.map Prod.snd).sum_eq ▸ eq) : ((sparseRun k d).map Prod.snd).sum + lost = 2^112)

theorem check5_14 : massTest 5 14 7665583772318691064917 = true :=
  test_of_report (table5 14) (by decide +kernel)

theorem check5_13 : massTest 5 13 19332856664213846490325 = true :=
  test_of_report (table5 13) (by decide +kernel)

theorem check6_13 : massTest 6 13 15870668322334096112750 = true :=
  test_of_report (table6 13) (by decide +kernel)

theorem check7_13 : massTest 7 13 9598981455230931084015 = true :=
  test_of_report (table7 13) (by decide +kernel)

theorem check8_13 : massTest 8 13 8993434995845859352777 = true :=
  test_of_report (table8 13) (by decide +kernel)

theorem tested : allTests = true := by
  rw [allTests,check5_14,check5_13,check6_13,check7_13,check8_13]
  rfl

end HeapBounds.Truncation.Routing.Fast

#print axioms HeapBounds.Truncation.Routing.Fast.tested
