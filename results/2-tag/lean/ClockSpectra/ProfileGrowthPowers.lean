import ClockSpectra.ProfileGrowthTrail

/-! Seven short copy tests and their bit complements. The first needs
    the two-copy reset. Each of the other six doubles an entire block. -/
namespace ClockSpectra.Profile.Growth

def A : Word := [false]
def B : Word := [true]
def AA : Word := [false,false]
def AB : Word := [false,true]
def BA : Word := [true,false]

def seeds (x : Bool) : List (Word × Word × Nat) :=
  let p := [x,x,x,!x]
  [(A,[x,x],3),(AA,[x,x],4),(AB,[x],4),(BA,[x],4),(A,p,4),(AB,p,4),(BA,p,4)]

def powers (g : Pair) : Bool :=
  (seeds false ++ seeds true).any fun t => (tokens g).pairs t.1 t.2.1 2 t.2.2

theorem powers_sound {g : Pair} (h : powers g = true) : ¬limited g := by
  obtain ⟨t,_,ht⟩ := List.any_eq_true.mp h
  exact fun lim => (tokens g).pairs_sound ht (lim t.1)

end ClockSpectra.Profile.Growth
