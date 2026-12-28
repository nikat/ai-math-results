import SerialTag32.EcoStats

/-! The last end marker is still pending at CHECK. A dirty pass
recycles it, while a clean pass leaves the size decision to the caller. -/
namespace SerialTag32.Eco
open Source
variable {m n : Nat}

def inspect (xs : Rows) := Phase.check (false,vacancy xs,unmarked xs)

theorem normalize (p : Program (m+1)) (i : Fin (m+1)) (t : Bool)
    (xs : Rows) (h : Wide.Buffer n (stream xs)) (ne : xs ≠ []) :
    ∃ ys, ys.length = xs.length ∧ load ys = load xs ∧ weight ys = weight xs ∧
      fuel ys = 0 ∧ Wide.Buffer n (stop ++ data ys) ∧
      Path p (bank n t (i,.sort) (stream xs)) (bank n t (i,inspect ys) (stop ++ data ys)) := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    have eq : stream (x::xs) = byte x ++ stream xs := by simp [stream]
    rw [eq] at h ⊢
    have start := transfer p (i,.sort) _ _ h (byte_ok x) stop_ok false
      (i,.pair none x (status x)) (by simp [tick,next,unpack_byte]) t
    obtain ⟨b,c⟩ := (sortTail p i none x (status x) xs).all t start.1
    have r := (Path.one start.2).trans c
    obtain ⟨a,d,e⟩ := check_flags x xs
    by_cases hz : fuel (x::xs) = 0
    · have f : tally (status x) x xs = (false,vacancy (x::xs),unmarked (x::xs)) :=
        Prod.ext (a.mpr hz) (Prod.ext d e)
      rw [unchanged _ _ hz] at b r
      rw [f] at r
      exact ⟨_,rfl,rfl,rfl,hz,b,r⟩
    · have f : (flagsOf x xs).1 = true := by
        cases hh : (flagsOf x xs).1
        · exact False.elim (hz (a.mp hh))
        · rfl
      obtain ⟨l,u,w,k⟩ := bubble_effect x xs
      have step := transfer p (i,.check (flagsOf x xs)) stop (data (bubble x xs)) b
        stop_ok stop_ok false (i,.sort) (by simp [tick,decideSize,f,next]) t
      have lt : fuel (bubble x xs) < fuel (x::xs) := by omega
      have pos : bubble x xs ≠ [] := by intro emp;rw [emp] at l;simp at l
      obtain ⟨ys,ll,uu,ww,ff,bb,rr⟩ := normalize p i t (bubble x xs) step.1 pos
      exact ⟨ys,ll.trans l,uu.trans u,ww.trans w,ff,bb,
        (r.trans (Path.one step.2)).trans rr⟩
termination_by fuel xs

end SerialTag32.Eco
