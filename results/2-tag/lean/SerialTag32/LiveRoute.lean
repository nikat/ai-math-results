import SerialTag32.LivePeriod

/-! Replay the compact controller certificates with a common bound
on *both* banks at every byte boundary. The byte cost includes the
internal size operations and is established in LivePeriod. -/
namespace SerialTag32.Live
open Source ByteMachine Eco Stacks Sorting
variable {m n C N : Nat} {p : Program (m+1)}

def Room (N : Nat) (b : Config) := b.u.length ≤ N ∧ b.w.length ≤ N

theorem fits {v : Bits} (h : Wide.Buffer n v) (t : Bool) (q : Reg (m+1)) :
    Room n (bank n t q v) :=
  ⟨Nat.le_of_eq (Wide.sizes h).1,Nat.le_of_eq (Wide.sizes h).2.1⟩

inductive Trail (M : Machine) (N : Nat) : Nat → Config → Config → Prop where
  | here (b) : Trail M N 0 b b
  | more {b b' b'' i} (h : Room N b) (step : Edge M b false b')
      (tail : Trail M N i b' b'') : Trail M N (i+1) b b''

variable {M : Machine} {a b c : Config} {i j : Nat}

theorem Trail.widen (s : Trail M N i a b) {L : Nat} (e : N ≤ L) :
    Trail M L i a b := by
  induction s with
  | here => exact .here _
  | more h e _ ih => exact .more ⟨Nat.le_trans h.1 ‹N≤L›,Nat.le_trans h.2 ‹N≤L›⟩ e ih

theorem Trail.join (s : Trail M N i a b) (r : Trail M N j b c) : Trail M N (i+j) a c := by
  induction s with
  | here => rw [Nat.zero_add];exact r
  | more h e _ ih => rw [Nat.succ_add];exact .more h e (ih r)

def Route (p : Program (m+1)) (N : Nat) (b c : Config) :=
  ∃ j, Trail (machine p) N j b c

theorem Route.trans (s : Route p N a b) (r : Route p N b c) : Route p N a c := by
  obtain ⟨_,s⟩ := s
  obtain ⟨_,r⟩ := r
  exact ⟨_,s.join r⟩

theorem Route.widen (s : Route p N a b) {L : Nat} (e : N ≤ L) : Route p L a b := by
  obtain ⟨_,s⟩ := s
  exact ⟨_,s.widen e⟩

theorem Route.one (s : Edge (machine p) a false b) (h : Room N a) : Route p N a b :=
  ⟨1,.more h s (.here _)⟩

theorem once {q : Reg (m+1)} {t : Bool} {v : Bits}
    (s : Edge (machine p) (bank n t q v) false b) (h : Wide.Buffer n v) :
    Route p n (bank n t q v) b := .one s (fits h _ _)

theorem Trail.raw {w : Word} (s : Trail M N i a b) (h : current M a w) :
    ∃ z r, i ≤ r ∧ Segment (limit M N) r w z ∧ current M b z := by
  induction s generalizing w with
  | here => exact ⟨w,0,Nat.le_refl _,.zero _ _,h⟩
  | more f e _ ih =>
    obtain ⟨_,⟨r,g,t⟩,k⟩ := byteStep h e f.1 f.2
    obtain ⟨z,u,l,m,n⟩ := ih k
    exact ⟨z,r+u,by omega,t.trans m,n⟩

theorem passRun {q q' : Reg (m+1)} {x y : Bits} (a : Pass p q x y q')
    (t : Bool) (v : Bits) (h : Wide.Buffer n (x ++ v)) :
    Wide.Buffer n (v ++ y) ∧ Route p n (bank n t q (x ++ v)) (bank n t q' (v ++ y)) := by
  induction a generalizing v with
  | nil => simp only [List.append_nil,List.nil_append] at *;exact ⟨h,0,.here _⟩
  | @cons i ph d r x y q q' hd hr send act _ ih =>
    rw [List.append_assoc] at h ⊢
    have step := transfer p (i,ph) d (x ++ v) h hd (by rw [show (i,ph).2=ph by rfl,send];exact hr)
      false q act t
    dsimp only at step
    rw [send,List.append_assoc] at step
    obtain ⟨a,b⟩ := ih (v ++ r) step.1
    rw [List.append_assoc] at a b
    exact ⟨a,(once step.2 h).trans b⟩

theorem passAll {q q' : Reg (m+1)} {x y : Bits} (a : Pass p q x y q')
    (t : Bool) (h : Wide.Buffer n x) :
    Wide.Buffer n y ∧ Route p n (bank n t q x) (bank n t q' y) := by
  simpa using passRun a t [] (by simpa using h)

theorem sorting (p : Program (m+1)) (i : Fin (m+1)) (t : Bool)
    (xs : Rows) (h : Wide.Buffer n (stream xs)) (ne : xs ≠ []) :
    ∃ ys, ys.length = xs.length ∧ load ys = load xs ∧ weight ys = weight xs ∧
      fuel ys = 0 ∧ Wide.Buffer n (Eco.stop ++ data ys) ∧
      Route p n (bank n t (i,.sort) (stream xs)) (bank n t (i,inspect ys) (Eco.stop ++ data ys)) := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    have eq : stream (x::xs) = byte x ++ stream xs := by simp [stream]
    rw [eq] at h ⊢
    have start := transfer p (i,.sort) _ _ h (byte_ok x) stop_ok false
      (i,.pair none x (status x)) (by simp [Eco.tick,next,unpack_byte]) t
    obtain ⟨b,c⟩ := passAll (sortTail p i none x (status x) xs) t start.1
    have r := (once start.2 h).trans c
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
      have step := transfer p (i,.check (flagsOf x xs)) Eco.stop (data (bubble x xs)) b
        stop_ok stop_ok false (i,.sort) (by simp [Eco.tick,decideSize,f,next]) t
      have lt : fuel (bubble x xs) < fuel (x::xs) := by omega
      have pos : bubble x xs ≠ [] := by intro emp;rw [emp] at l;simp at l
      obtain ⟨ys,ll,uu,ww,ff,bb,rr⟩ := sorting p i t (bubble x xs) step.1 pos
      exact ⟨ys,ll.trans l,uu.trans u,ww.trans w,ff,bb,
        (r.trans (once step.2 b)).trans rr⟩
termination_by fuel xs

theorem sortAll (p : Program (m+1)) (i : Fin (m+1)) (t : Bool)
    {v : Slots} {xs : Rows} (a : Packed C v xs) (h : Wide.Buffer (4*C) (stream xs)) :
    ∃ ys, Checked C v ys ∧
      Route p (4*C) (bank (4*C) t (i,.sort) (stream xs))
        (bank (4*C) t (i,inspect ys) (Eco.stop ++ data ys)) := by
  have ne : xs ≠ [] := by
    intro e;have b := a.loadEq;rw [e] at b;simp [load,codes,contents,live] at b
  obtain ⟨ys,l,u,w,f,b,r⟩ := sorting p i t xs h ne
  exact ⟨ys,⟨⟨by rw [l,a.len],u.trans a.loadEq,w.trans a.count⟩,f,b⟩,r⟩

theorem editScan (p : Program (m+1)) (f : Frame (Fin (m+1))) (t : Bool)
    (wf : well f) (h : Wide.Buffer (4*f.cap) (stream (rows f.cap f.slots))) :
    let out := runEdit f.pc (p f.pc) f.slots
    ∃ xs k, Checked f.cap out.2 xs ∧ 0 < k ∧
      Trail (machine p) (4*f.cap) k (bank (4*f.cap) t (f.pc,.exec none false) (stream (rows f.cap f.slots)))
        (bank (4*f.cap) t (out.1,inspect xs) (Eco.stop ++ data xs)) := by
  obtain ⟨xs,e⟩ := first wf
  rw [e] at h ⊢
  let o := runEdit f.pc (p f.pc) (none::xs)
  have l : o.2.length+2 = f.cap := by
    have b := wf.2.1;rw [e] at b
    unfold o runEdit
    cases p f.pc with
    | pop s => rw [edit];dsimp;rw [(pop_correct s (none::xs)).2.2.2,b]
    | _ => exact b
  obtain ⟨a,n,tr⟩ := passAll (execPass p f.pc f.cap xs none) t h
  obtain ⟨b,st⟩ := transfer p (o.1,.turn) Eco.stop (data (rows f.cap o.2)) a stop_ok stop_ok
    false (o.1,.sort) rfl t
  obtain ⟨ys,c,k,z⟩ := sortAll p o.1 t (packed_rows o.2 l) b
  exact ⟨ys,n+(k+1),c,by omega,tr.join (.more (fits a _ _) st z)⟩

end SerialTag32.Live
