import SerialTag32.Execute

/-! A fixed-table implementation of the cyclic mask language. The
observation at a given distance is independent of the compiled plan. -/
namespace SerialTag32

def numClocks : List Cell → Nat
  | [] => 0
  | .clock _ :: cs => numClocks cs + 1
  | .data _ :: cs => numClocks cs

def unpack (d : Nat) : List Cell → Bits
  | [] => []
  | .clock _ :: cs => unpack d cs
  | .data i :: cs =>
      if numClocks cs = d then i :: unpack d cs else unpack d cs

theorem count_line (l : Line) : numClocks l.cells = l.clock.length := by
  induction l with
  | stop => rfl
  | clk i t ih => simp [Line.cells, numClocks, Line.clock, ih]
  | bank v t ih =>
    induction v <;> simp_all [Line.cells, Line.clock, numClocks]

theorem unpack_above (d : Nat) (cs : List Cell) (h : numClocks cs < d) :
    unpack d cs = [] := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c <;> simp only [numClocks, unpack] at h ⊢
    · exact ih (by omega)
    · simp [Nat.ne_of_lt h, ih h]

theorem unpack_data (d : Nat) (cs : List Cell) (v : Bits) :
    numClocks (v.map Cell.data ++ cs) = numClocks cs ∧
    unpack d (v.map Cell.data ++ cs) =
      (if numClocks cs = d then v else []) ++ unpack d cs := by
  induction v with
  | nil => simp
  | cons i v ih =>
    by_cases e : numClocks cs = d <;> simp [numClocks, unpack, ih.1, ih.2, e]

theorem fits_lt {n : Nat} {bs : Banks} (fit : Fits n bs)
    {d : Nat} {v : Bits} (mem : (d,v) ∈ bs) : d < n := by
  induction bs generalizing n with
  | nil => contradiction
  | cons a bs ih =>
    obtain ⟨j,w⟩ := a
    rw [Fits] at fit
    rcases List.mem_cons.mp mem with h | h
    · cases h; exact fit.1
    · exact Nat.lt_trans (ih fit.2 h) fit.1

theorem unpack_front (f : Signal.Stream) (t n : Nat) (bs : Banks) :
    unpack n (mount f t n bs).cells = [] := by
  cases n with
  | zero => rfl
  | succ n =>
    have h : numClocks (mount f t (n+1) bs).cells = n+1 := by
      rw [count_line, mount_clock, Signal.triangle_length]
    cases bs with
    | nil =>
      simp only [mount, Line.cells, numClocks, unpack] at h ⊢
      apply unpack_above; omega
    | cons hd bs =>
      obtain ⟨a,v⟩ := hd
      simp only [mount, Line.cells, numClocks, unpack] at h ⊢
      apply unpack_above; omega

theorem unpack_mounted (f : Signal.Stream) (t : Nat) {n : Nat} {bs : Banks}
    (fit : Fits n bs) {d : Nat} {v : Bits} (mem : (d,v) ∈ bs) :
    unpack d (mount f t n bs).cells = v := by
  induction n generalizing bs t with
  | zero => have := fits_lt fit mem; omega
  | succ n ih =>
    cases bs with
    | nil => contradiction
    | cons hd bs =>
      obtain ⟨j,w⟩ := hd
      rw [Fits] at fit
      by_cases e : j = n
      · subst j
        simp only [mount, ↓reduceIte, Line.cells, unpack]
        rw [(unpack_data _ _ _).2, count_line, mount_clock, Signal.triangle_length]
        rcases List.mem_cons.mp mem with h|h
        · cases h
          simp [unpack_front]
        · have lt := fits_lt fit.2 h
          simp [Nat.ne_of_gt lt, ih (t+1) fit.2 h]
      · have fit' : Fits n ((j,w)::bs) := ⟨by omega,fit.2⟩
        simpa only [mount, e, ↓reduceIte, Line.cells, unpack] using ih (t+1) fit' mem

namespace Packet

def compile (k : Nat) (code : Plan) (bs : Banks) : Word :=
  input (mount (wave k code) 0 (2^(23+k)) bs).cells

def sequence (k : Nat) (code : Plan) (bs : Banks) : Nat → Banks
  | 0 => bs
  | j+1 => execute (row k code j) (sequence k code bs j)

def live (k : Nat) (code : Plan) (bs : Banks) (j : Nat) :=
  reports (row k code j) (sequence k code bs j) = false

theorem prefix_run (k : Nat) (code : Plan) {bs : Banks} (hv : Valid bs)
    (j : Nat) (ok : ∀ i < j, live k code bs i) :
    Valid (sequence k code bs j) ∧
    ∃ n, j < n ∧ Quiet n (compile k code bs) (boundary k code j (sequence k code bs j)) := by
  induction j with
  | zero =>
    refine ⟨hv, ?_⟩
    unfold boundary atBit station
    rw [Nat.mul_zero, Nat.add_zero]
    exact start _
  | succ j ih =>
    obtain ⟨valid,n,hn,pre⟩ := ih (fun i hi => ok i (by omega))
    obtain ⟨r,hr,post⟩ := continue_packet k code j valid (ok j (by omega))
    exact ⟨valid_apply valid _ _ _,n+r,by omega,pre.trans post⟩

theorem divergence (k : Nat) (code : Plan) {bs : Banks} (hv : Valid bs)
    (ok : ∀ i, live k code bs i) : Diverges (compile k code bs) := by
  intro i
  obtain ⟨_,n,hn,pre⟩ := prefix_run k code hv i (fun j _ => ok j)
  exact pre.before i hn

theorem termination (k : Nat) (code : Plan) {bs : Banks} (hv : Valid bs)
    (j : Nat) (ok : ∀ i < j, live k code bs i)
    (halt : reports (row k code j) (sequence k code bs j) = true) :
    ∃ data t stopAt, Finished (compile k code bs) data t stopAt ∧
      ∀ d v, (d,v) ∈ sequence k code bs (j+1) → unpack d data = v := by
  obtain ⟨valid,n,_,pre⟩ := prefix_run k code hv j ok
  obtain ⟨xs,⟨m,_,post⟩,eq⟩ := stop_packet k code j valid halt
  refine ⟨unmark xs, n+m, _, finish_at (pre.trans post), ?_⟩
  intro d v hm
  rw [eq]
  exact unpack_mounted _ _ (fitsClock k (valid_apply valid _ _ _)) hm

end Packet
end SerialTag32
