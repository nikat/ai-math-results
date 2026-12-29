import DualColoring.BoundedBase
namespace DualColoring.Uniform.Bounded
def Code.rate (n k : Nat) : {b : Bool} → Code b → Nat
  | _, .arg => 1
  | _, .lit _ => 1
  | _, .bound d => d + 2
  | _, .calc _ x y z => 4 + x.rate n k + y.rate n k + z.rate n k
  | _, .up x => 1 + x.rate n k
  | _, .use x f => 2 + x.rate n k + f.rate n k
  | _, .save x f => 2 + x.rate n k + f.rate n k
  | _, .build d a f => 5 + d + a.rate n k + (n+2)^d * (5 + f.rate n k)
  | _, .map d a f => 5 + d + a.rate n k + (n+2)^d * (5 + f.rate n k)
  | _, .fold d a z f => 6 + d + a.rate n k + z.rate n k + (n+2)^d * (5 + f.rate n k)
  | _, .dense t f => 5 + t.rate n k + 2^k * (5 + 2*k + f.rate n k)
end DualColoring.Uniform.Bounded
