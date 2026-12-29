import HeapBounds.StakePay

namespace HeapBounds.Truncation.Concrete.Stake
open Boundary
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def bank : Table :=
  let row := V.scale (D / (315 * 72307500))
  .cons (row ⟨40187500,28122000,8833000,19151493,15013381⟩) <|
  .cons (row ⟨42635644,30570144,8833000,19805535,16195447⟩) <|
  .cons (row ⟨43995820,31930320,8833000,20233587,16623499⟩) <|
  .cons (row ⟨57813004,45747504,8833000,26019285,21200689⟩) <|
  .cons (row ⟨60556108,48490608,8833000,27571797,22067425⟩) <|
  .cons (row ⟨66244564,54179064,8833000,30444060,23461504⟩) <|
  .cons (row ⟨69613980,57548480,8833000,32971122,24303858⟩) <|
  .cons (row ⟨71773596,59708096,8833000,34320882,24573810⟩) <|
  .cons (row ⟨71923116,59857616,8833000,34451712,24592500⟩) <|
  .cons (row ⟨72307500,60242000,8833000,34740000,24592500⟩) <|
  .last (row ⟨72307500,60242000,8833000,34740000,24592500⟩)

def answer : V := ⟨1015672345217736702065959134730209670837066159397910072171425486630204035342698283008000000000000000000000000000000000000000,769166881124899456533643698318816397552314658537949759360677012805354230046426923008000000000000000000000000000000000000000,208070068340949892810016723110031241002620601391054459475737480940618786390671360000000000000000000000000000000000000000000,439249379415859788104601963101622519760551680917261205031587289854672321365143453696000000000000000000000000000000000000000,324667344015836503008928842477695626545654385685537686515112384293450290290332008448000000000000000000000000000000000000000⟩

def V.same (x y : V) :=
  Nat.beq x.mass y.mass && Nat.beq x.l0 y.l0 && Nat.beq x.l1 y.l1 &&
  Nat.beq x.r0 y.r0 && Nat.beq x.r1 y.r1

theorem V.eq {x y : V} (h : x.same y = true) : x = y := by
  cases x
  cases y
  simp only [same,Bool.and_eq_true,Nat.beq_eq] at h
  rcases h with ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩
  rfl

def Table.same (x y : Table) : ℕ → Bool
  | 0 => (x.get 0).same (y.get 0)
  | k+1 => (x.get (k+1)).same (y.get (k+1)) && same x y k

theorem Table.eq {x y : Table} {n : ℕ} (h : x.same y n = true) :
    ∀ k, k ≤ n → x.get k = y.get k := by
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst k
    exact V.eq h
  | succ n ih =>
    rw [Table.same,Bool.and_eq_true] at h
    intro k hk
    by_cases e : k = n+1
    · subst k
      exact V.eq h.1
    · exact ih h.2 k (by omega)

def check {A : Type} (x : Option A) (p : A → Bool) :=
  match x with
  | some y => p y
  | none => false

theorem witness {A : Type} {x : Option A} {p : A → Bool}
    (h : check x p = true) : ∃ y, x = some y ∧ p y = true := by
  cases x
  · contradiction
  · exact ⟨_,rfl,h⟩

def first := check build fun t => t.same bank 10
def second := check (compute bank) fun x => x.same answer

theorem succeed (h : first = true) : Correct bank := by
  obtain ⟨t,he,ha⟩ := witness (x:=build) (p:=fun t => t.same bank 10) h
  intro q k hk
  rw [Table.val,← Table.eq ha k hk]
  exact build_ok he q k hk

theorem finish (h : second = true) : compute bank = some answer := by
  obtain ⟨t,he,ha⟩ := witness (x:=compute bank) (p:=fun t => t.same answer) h
  exact he.trans (congrArg some (V.eq ha))

theorem tests (h : first = true) (g : second = true) : Count.tests = true := by
  have a := succeed h
  have b := finish g
  simp only [Count.tests,Bool.and_eq_true]
  exact ⟨⟨⟨checked a b (b:=false) (i:=false) (by decide) (by decide +kernel),
    checked a b (b:=false) (i:=true) (by decide) (by decide +kernel)⟩,
    checked a b (b:=true) (i:=false) (by decide) (by decide +kernel)⟩,
    checked a b (b:=true) (i:=true) (by decide) (by decide +kernel)⟩

end
end HeapBounds.Truncation.Concrete.Stake
