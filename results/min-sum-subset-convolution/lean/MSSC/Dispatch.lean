import MSSC.CountProducer
import MSSC.Relocate
import MSSC.Scalar

/-! A fixed wrapper for the two boundaries of the input domain. It branches
before touching any table entry. Zero width implies zero tables, and the
empty universe takes a single signed arithmetic calculation. -/
namespace MSSC.RAM
variable {n β : Nat} {f g : Table n}

def dispatch (core : Program) : Program :=
  [.jumpLE 0 (4+core.length), .jumpLE 1 (25+core.length)] ++
   (relocate 2 core ++ ([.literal 50 0, .jumpLE 50 (25+core.length)] ++
    relocate (4+core.length) scalarCode))

theorem dispatch_length (core : Program) : (dispatch core).length = 25+core.length := by
  simp only [dispatch, List.length_append, relocate_length,
    show scalarCode.length = 21 from rfl, List.length_cons, List.length_nil]
  omega

private def entered (s : State) (offset cost : Nat) : State :=
    shiftPC offset {s with elapsed := s.elapsed + cost}

private theorem enter_empty (core : Program) (β : Nat) (f g : Table 0) :
    run (dispatch core) (initial 0 β f g) 1 =
      entered (initial 0 β f g) (4+core.length) ((β+10)^2) := by
  simp [run, step, execute, touch, dispatch, initial, entered, shiftPC, List.getD]

private theorem enter_nonempty (core : Program) (hn : 0 < n) (β : Nat) (f g : Table n) :
    run (dispatch core) (initial n β f g) 2 =
      entered (initial n β f g) (if β = 0 then 25+core.length else 2) (2*(n+β+10)^2) := by
  have h0 : max (n + β + 10) 2 = n + β + 10 := Nat.max_eq_left (by omega)
  have h1 : max (2 + 3 * 2^n) 1 = 2 + 3 * 2^n := Nat.max_eq_left (by omega)
  have h2 : max (2 + 3 * 2^n) 2 = 2 + 3 * 2^n := Nat.max_eq_left (by omega)
  simp [run, step, initial, dispatch, List.getD, execute, touch, entered, shiftPC,
    Nat.ne_of_gt hn, h0, h1, h2, Nat.two_mul]

private theorem run_entered {p core : Program} {s : State} {d k : Nat}
    (code : Contains p d (relocate d core))
    (live : (run core s k).halted = false) (cost : Nat) :
    run p (entered s d cost) k = entered (run core s k) d cost := by
  unfold entered
  rw [run_relocate code (by rw [run_elapsed_add]; exact live), run_elapsed_add]

private theorem ready_entered {s : State} (r : CountReady s β f g) (d cost : Nat) :
    CountReady (entered s d cost) β f g :=
  ⟨r.live, r.size, r.bits, r.tape.pref, r.tape.zero, r.tape.one⟩

theorem dispatch_empty (core : Program) {f g : Table 0}
    (hf : Bounded β f) (hg : Bounded β g) :
    let k := 1 + scalarSteps β
    let t := run (dispatch core) (initial 0 β f g) k
    AtCounts (dispatch core) β f g k ∧ t.width = β+10 ∧ t.high = 70 ∧
    t.elapsed = k*(β+10)^2 := by
  have raw : Contains scalarCode 0 scalarCode := by intro i _; rw [Nat.zero_add]
  obtain ⟨pc,live,size,bits,tape,width,high,time⟩ := scalarCode_exact raw hf hg
  have emb : Contains (dispatch core) (4+core.length) (relocate (4+core.length) scalarCode) := by
    have all : Contains (dispatch core) 0 (dispatch core) := by intro i _; rw [Nat.zero_add]
    have h := all.right.right.right
    simp only [List.length_cons, List.length_nil, relocate_length] at h
    rw [show 0 + 2 + core.length + 2 = 4+core.length by omega] at h
    exact h
  have done := run_entered emb live ((β+10)^2)
  have eq := (run_append_steps (dispatch core) (initial 0 β f g) 1 (scalarSteps β)).trans
    ((congrArg (fun s => run (dispatch core) s (scalarSteps β)) (enter_empty core β f g)).trans done)
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · rw [eq, dispatch_length]
    change 4 + core.length + _ = _
    rw [pc, show scalarCode.length = 21 from rfl]; omega
  · rw [eq]
    exact ready_entered ⟨live,size,bits,tape.counts⟩ _ _
  · rw [eq]; exact width
  · rw [eq]; exact high
  · rw [eq]
    change (run scalarCode _ _).elapsed + (β+10)^2 = _
    rw [time, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem dispatch_zero (core : Program) (hn : 0 < n)
    (hf : Bounded 0 f) (hg : Bounded 0 g) :
    let t := run (dispatch core) (initial n 0 f g) 2
    AtCounts (dispatch core) 0 f g 2 ∧ t.width = n+10 ∧ t.high = 2+3*2^n ∧
    t.elapsed = 2*(n+10)^2 := by
  have eq := enter_nonempty core hn 0 f g
  rw [ite_eq_left rfl] at eq
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · rw [eq, dispatch_length]; rfl
  · rw [eq]
    exact ready_entered ⟨rfl,rfl,rfl,(initial_lastTape_zero f g hf hg).counts⟩ _ _
  · rw [eq]; rfl
  · rw [eq]; rfl
  · rw [eq]; exact Nat.zero_add _


private theorem bypass {p : Program} {s : State} {dest : Nat}
    (code : Contains p s.pc [.literal 50 0, .jumpLE 50 dest]) (live : s.halted = false)
    (cap : 10 ≤ s.width) :
    let t := run p s 2
    t.pc = dest ∧ t.halted = false ∧ t.width = s.width ∧ t.high = max s.high 51 ∧
    ∀ j, j ≠ 50 → t.mem j = s.mem j := by
  have wr : p.getD s.pc .stop = .literal 50 0 := code 0 (by change 0 < 2; decide)
  have jump : p.getD (s.pc+1) .stop = .jumpLE 50 dest := code 1 (by change 1 < 2; decide)
  have a : (50:Nat).log2+2 ≤ s.width := Nat.le_trans (by decide) cap
  have z : (0:Int).natAbs.log2+2 ≤ s.width := Nat.le_trans (by decide) cap
  simp only [run, step, live, Bool.false_eq_true, ↓reduceIte, wr, jump, execute, put, touch,
    Nat.max_eq_left a, Nat.max_eq_left z, Nat.max_eq_left (Nat.le_max_right s.high (50+1))]
  simp
  exact fun _ h he => (h he).elim

private theorem keepCounts {s t : State} (r : CountReady s β f g)
    (live : t.halted = false) (keep : ∀ j, j ≠ 50 → t.mem j = s.mem j) :
    CountReady t β f g := by
  have same (i : Index n) (j : Nat) :
      t.mem (recordAddr n i.val+j) = s.mem (recordAddr n i.val+j) :=
    keep _ (by unfold recordAddr; omega)
  have base (i : Index n) : t.mem (recordAddr n i.val) = s.mem (recordAddr n i.val) := same i 0
  refine ⟨live,(keep 0 (by decide)).trans r.size,(keep 1 (by decide)).trans r.bits,?_,?_,?_⟩
  · simpa only [base] using r.tape.pref
  · intro i; rw [base, same]; exact r.tape.zero i
  · intro i; rw [base, same]; exact r.tape.one i

theorem dispatch_positive {core : Program} {k : Nat}
    (hn : 0 < n) (hb : 0 < β) (h : AtCounts core β f g k) :
    let s := run core (initial n β f g) k
    let t := run (dispatch core) (initial n β f g) (2+k+2)
    AtCounts (dispatch core) β f g (2+k+2) ∧ t.width = s.width ∧ t.high = max s.high 51 := by
  let start := initial n β f g
  let s := run core start k
  let a := entered s 2 (2*(n+β+10)^2)
  have all : Contains (dispatch core) 0 (dispatch core) := by intro i _; rw [Nat.zero_add]
  have emb : Contains (dispatch core) 2 (relocate 2 core) := all.right.left
  have first : run (dispatch core) start (2+k) = a := by
    rw [run_append_steps, show run (dispatch core) start 2 = _ from enter_nonempty core hn β f g,
      ite_eq_right (Nat.ne_of_gt hb)]
    exact run_entered emb h.ready.live _
  have code : Contains (dispatch core) a.pc [.literal 50 0,.jumpLE 50 (25+core.length)] := by
    change Contains _ (2+s.pc) _
    rw [show s.pc = _ from h.entry]
    have q := all.right.right.left
    rw [relocate_length] at q
    exact q
  have cap : n+β+10 ≤ a.width := run_width core start k
  obtain ⟨pc,live,width,high,keep⟩ := bypass code h.ready.live (by omega)
  have done := keepCounts (ready_entered h.ready 2 (2*(n+β+10)^2)) live keep
  have eq : run (dispatch core) start (2+k+2) = run (dispatch core) a 2 := by
    rw [run_append_steps,first]
  unfold start at eq
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rw [eq, dispatch_length]; exact pc
  · rw [eq]; exact done
  · rw [eq]; exact width
  · rw [eq]; exact high

end MSSC.RAM
