import MSSC.GridPair
import MSSC.GridLookup

/-! A batch is specified before execution by two offset grids and
a compact request tape. The grid arrays themselves can be shared. -/
namespace MSSC.RAM.Flow.GridK
open Kron HistK SweepK

variable {p q n H W a b z h L w y x u v r k s d V : Nat} {m t : Mem}
    {xs ys : List (Nat × Nat)} {P : Nat × Nat → Nat × Nat → Point p n}
    {e f : Nat × Nat}

variable {sp len : Nat} {G : Grid p n} {F : Grid q n}

variable {R : Nat → Prop} {req : List CollectK.Request} {pow : Nat} {st : Mem}

def reads (G : Grid p n) (F : Grid q n) (x b r a k j : Nat) :=
  j = x-10 ∨ b+13*r ≤ j ∧ j < b+13*r+13 ∨ G.reads j ∨ F.reads j ∨
    a ≤ j ∧ j < a+4*k ∨ j = 32 ∨ 40 ≤ j ∧ j ≤ 42

structure Place (H W x b r a pow : Nat) (R : Nat → Prop) (st : Mem)
    (G : Grid p n) (F : Grid q n) (req : List CollectK.Request) : Prop where
  start : 90 ≤ x
  last : Addr H W x
  ptr : st (x-10) = b
  low : 80 ≤ b
  high : b+13*r+13 ≤ x-9
  dirs : QuotaK.Tape st (b+13*r) (header G F a req.length pow)
  sep : G.stop ≤ F.z
  input : QuotaK.Tape st a (CollectK.tape req)
  lo : 80 ≤ a
  hi : a+4*req.length ≤ x-9
  fit : Data W (pow : Int)
  protect : ∀ j, reads G F x b r a req.length j → BundleK.fixed R j

structure Resident (H W L w x b r a pow : Nat) (R : Nat → Prop) (st : Mem)
    (G : Grid p n) (F : Grid q n) (req : List CollectK.Request) : Prop extends
    Place H W x b r a pow R st G F req where
  left : Image H W L w x st G
  right : Image H W L w x st F
  reg : ∀ j, j = 32 ∨ 40 ≤ j ∧ j ≤ 42 → Data W (st j)

def prepare := Cmd.seq lookup pair

theorem prepare_eval (cur : Cursor x V d r m)
    (rd : Resident H W L w x b r a pow R st G F req)
    (anc : ScoreK.Anchor (BundleK.fixed R) st m) :
    ∃ t, Eval H W prepare m t (9+(G.work+(F.work+5))) ∧ Cursor x V d r t ∧
      (∀ j, zone (x-9) j → t j = m j) ∧
      Source t H W G.z 4 5 L w G.items ∧ Source t H W F.z 6 7 L w F.items ∧
      BankK.Fit W t ∧ t 24 = a ∧ t 25 = req.length ∧ t 29 = pow ∧
      QuotaK.Tape t a (CollectK.tape req) := by
  have lo := rd.low
  have hi := rd.high
  have start := rd.start
  have read (j : Nat) (hj : reads G F x b r a req.length j) := anc j (rd.protect _ hj)
  obtain ⟨s,ev,ptr,same⟩ := lookup_eval cur.base ((read _ (.inl rfl)).trans rd.ptr)
    cur.count start rd.last (rd.last.down (by omega))
  have still (j : Nat) (hj : reads G F x b r a req.length j) (low : 22 < j) :=
    (same j (.inr low)).trans (read j hj)
  have tape : QuotaK.Tape s (b+13*r) (header G F a req.length pow) := by
    apply QuotaK.tape_congr rd.dirs
    intro j hj ht
    change j < b+13*r+13 at ht
    exact still j (.inr (.inl ⟨hj,ht⟩)) (by omega)
  have left := rd.left.change (t:=s) (fun j hj =>
    still j (.inr (.inr (.inl hj))) (by have := rd.left.range hj; omega))
  have right := rd.right.change (t:=s) (fun j hj =>
    still j (.inr (.inr (.inr (.inl hj)))) (by have := rd.right.range hj; omega))
  have room := rd.hi
  have fa := (rd.last.down (j:=a) (by omega)).data
  have fl := (rd.last.down (j:=req.length) (by omega)).data
  obtain ⟨t,run,src,dst,atTape,len,power,keep⟩ := pair_eval
    ((same 2 (by decide)).trans cur.zero) ((same 3 (by decide)).trans cur.unit) ptr
    (by omega) (by omega) tape left right rd.sep fa fl rd.fit
  have old (j : Nat) (hj : j < 4 ∨ j = 8 ∨ j = 9 ∨ 29 < j) (hr : j < x) :=
    (keep _ hj hr).trans (same _ (by omega))
  have fit (j : Nat) (hj : j = 32 ∨ 40 ≤ j ∧ j ≤ 42) : Data W (t j) := by
    rw [old _ (by omega) (by omega),read _ (by unfold reads; omega)]
    exact rd.reg j hj
  refine ⟨_,ev.seq run,?_,?_,src,dst,
    ⟨by rwa [atTape],by rwa [len],fit 32 (by decide),fit 40 (by decide),fit 41 (by decide),
      fit 42 (by decide),by rw [power]; exact rd.fit⟩,atTape,len,power,?_⟩
  · constructor
    all_goals rw [old _ (by omega) (by omega)]
    all_goals first | exact cur.zero | exact cur.unit | exact cur.modulus | exact cur.base |
      exact cur.saved | exact cur.count
  · intro j hj
    unfold zone at hj
    exact old j (by omega) (by omega)
  · apply QuotaK.tape_congr rd.input
    intro j hj ht
    rw [CollectK.tape_length] at ht
    have := rd.lo
    exact (old j (by omega) (by omega)).trans (read _ (by unfold reads; omega))

end MSSC.RAM.Flow.GridK
