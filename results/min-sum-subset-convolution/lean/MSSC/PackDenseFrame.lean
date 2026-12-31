import MSSC.PackBlockRead
import MSSC.PackRowBatches

/-! Global coordinates, order and packed address matrix of one
task. All masks passed to the numerical layer are actual positions
of the respective role. -/
namespace MSSC.Edition2.Dense
open Block Masks Kron Binary MSSC.Edition2.Suffix

variable {m d r : Nat} {p : Sheet m d r}

structure Pattern (p : Sheet m d r) where
  z : Zone
  X : Nat
  Y : Nat
  W : Nat
  f : Nat
  b : Nat
  e : Nat
  t : Nat
  perm : Order (z.n+(X+Y+W+(f+(m+d)*b)))

namespace Pattern
variable (v : Pattern p)

def D := v.X+v.Y+v.W
def n := v.z.n+(v.D+(v.f+(m+d)*v.b))
def w := v.z.n+p.L.t*v.b
def action (a : Nat) := act v.w v.e a v.t
def delta (a : Nat) := v.action a % 2^v.z.n
def localCode (a : Nat) := v.action a / 2^v.z.n
def frame (j : Nat) := Outer.frame v.z (p.L.t*v.b) v.e v.t j
def combine (i u h x : Nat) := i + 2^v.z.n * (u + 2^v.D * (h + 2^v.f*x))
def atMask (i u h x : Nat) := v.perm.push (v.combine i u h x)

def first (e u : Nat) (j : p.Entries v.b) :=
  v.atMask e u (2^v.f-1) (p.maskX j)
def second (j w : Nat) (k : p.Values v.b) :=
  v.atMask j w 0 (p.maskY k)
def third (i j s : Nat) (c : p.Tests v.b) :=
  v.atMask (i ^^^ j) s (2^v.f-1) (p.maskZ c)

theorem first_lt (e u : Nat) (j : p.Entries v.b) : v.first e u j < 2^v.n :=
  v.perm.push_lt _

theorem second_lt (j w : Nat) (k : p.Values v.b) : v.second j w k < 2^v.n :=
  v.perm.push_lt _

theorem third_lt (i j s : Nat) (c : p.Tests v.b) : v.third i j s c < 2^v.n :=
  v.perm.push_lt _

theorem delta_lt (a : Nat) : v.delta a < 2^v.z.n := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem local_lt (a : Nat) : v.localCode a < 2^(p.L.t*v.b) := Binary.loose_high (act_lt ..)

theorem local_linear : Linear v.localCode := by
  intro x y
  have h : v.action (x ^^^ y) = v.action x ^^^ v.action y := act_linear ..
  rw [localCode,h,Nat.xor_div_two_pow]
  rfl

theorem delta_linear : Linear v.delta := by
  intro x y
  have h : v.action (x ^^^ y) = v.action x ^^^ v.action y := act_linear ..
  rw [delta,h,Nat.xor_mod_two_pow]
  rfl

theorem motion (j a : Nat) :
    scatter v.z.n (Suffix.flip v.z.n j) ((v.frame j).motion a) = Join.change v.z.n (v.delta a) j := by
  have eq : gather v.z.n (Suffix.flip v.z.n j) (v.action a) =
      gather v.z.n (Suffix.flip v.z.n j) (v.delta a) := by
    apply nsum_congr
    intro i hi
    rw [mod_cell (u:=v.action a) (v:=v.delta a) (d:=v.z.n) (by rw [delta,Nat.mod_mod]) i hi]
  change scatter _ _ (gather v.z.n (Suffix.flip v.z.n j) (v.action a)) = _
  rw [eq,scatter_gather _ _ _ (v.delta_lt a),Nat.and_comm]
  rfl

abbrev Front := Cell v.z.n v.z.i v.z.j

def physical (c : v.Front) (a : Nat) := c.I ^^^ Join.change v.z.n (v.delta a) c.J

theorem canonical (c : v.Front) (a : Nat) :
    let q := v.frame c.J
    let g := q.address (q.key c.code)
    scatter v.z.n c.free (q.donor (q.row c.code) (g ^^^ a)) = v.physical c a := by
  dsimp only
  rw [Nat.xor_comm,(v.frame _).at_cell,scatter_xor,c.restore,Cell.free,v.motion]
  rfl

end Pattern
end MSSC.Edition2.Dense
