"""Exact profile certificates for Shared inputs across splits, second edition.

Run with Python 3.10 or newer. Only the standard library is used. An error
is fatal under both normal and optimized Python. All decimal strings are
rational input. The displayed upper bounds are always rounded upward.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache

# Each row specifies the time and space bases, the local prefix, the
# local suffix (third coordinate zero), the two mask weight pairs, the
# parameters (r, W, omega, xi, Phi), and the data at U, e and f.
# Vertex data are the ordinary counts, t, lambda and eta, in that order.

WALSH = (
    ("2.80645755 2.58048",
     ".008734724924 .015809932192 .020436275801",
     ".012152897588 .013096746020",
     ".33916899 1.45435691",
     ".84943490 .60835949",
     ".015705587218 .282058932073 .072512266834 .061670027482 .370672899492",
     ".099826003780 .073591902549 .137795655647 .105662176855 1 0",
     ".0852331 .0848127 .1526522 .1014588 .9627058 0",
     ".0921926 .0841245 .1311621 .1085553 .9362176 0"),
    ("2.80645846 2.57990",
     ".008749078404 .015875572691 .020367984783",
     ".012096185759 .013091782621",
     ".34015448 1.44433402",
     ".84913738 .60732122",
     ".015688666595 .281532201658 .072431751121 .061592009004 .370048056702",
     ".100119049694 .073408271484 .138223004073 .105579162295 1 0",
     ".0846204 .0854273 .1518485 .1014846 .9689159 0",
     ".0921384 .0842100 .1311810 .1085446 .9382090 0"),
    ("2.80653197 2.575",
     ".008833433888 .016388552147 .019810402792",
     ".011646960289 .013086533934",
     ".34705269 1.36852357",
     ".84643189 .59913405",
     ".015550786605 .277282043510 .071723880477 .060924746968 .364947003169",
     ".102534851972 .071893044412 .141630390901 .104928583315 1 0",
     ".0857368 .0844180 .1539635 .1010671 .9758368 0",
     ".0923852 .0841660 .1320998 .1082918 .9506162 0"),
    ("2.80690649 2.566",
     ".008852940306 .016992813648 .019129207067",
     ".011110238598 .013189742457",
     ".35222634 1.28747107",
     ".83845549 .59169649",
     ".015390193893 .271605634180 .070750969747 .060016324691 .358130602670",
     ".105390198076 .069980600500 .145545179857 .103970964151 1 .001062304432",
     ".0885487 .0816578 .1597774 .1005351 .9713785 0",
     ".0938624 .0823812 .1361251 .1072340 .9528701 .0013903"),
    ("2.80758776 2.5525",
     ".008765381412 .017031738868 .019092404246",
     ".011023349891 .013318481936",
     ".34865760 1.28886490",
     ".81811691 .60174904",
     ".015400711643 .268768677876 .070585595601 .059766034173 .355133752961",
     ".104466113443 .069901232300 .145106860072 .102948731021 1 .006495148705",
     ".0901443 .0796405 .1621532 .0998250 .9579634 .0036152",
     ".0938394 .0816210 .1362673 .1060606 .9496703 .0063086"),
    ("2.80776115 2.54913",
     ".008743238137 .017041738083 .019083054104",
     ".011001637206 .013351845653",
     ".34775472 1.28920805",
     ".81307235 .60430131",
     ".015403370320 .268057891898 .070544231995 .059703230543 .354383015544",
     ".104231564569 .069880959854 .144994703164 .102704362509 1 .007850215082",
     ".0899677 .0795798 .1620615 .0996415 .9584274 .0048681",
     ".0935920 .0816253 .1361356 .1057990 .9498724 .0076354"),
    ("2.80855400 2.534",
     ".008642754986 .017088140099 .019039498014",
     ".010903923882 .013506622968",
     ".34366569 1.29063974",
     ".79065689 .61593479",
     ".015414984861 .264862533045 .070356897237 .059419125608 .351006383416",
     ".103163567686 .069788022120 .144481226824 .101663823657 1 .013909338573",
     ".0892230 .0793198 .1617092 .0988583 .9570601 .0104575",
     ".0926366 .0815090 .1356547 .1046623 .9497978 .0134981"),
)

def require(test, label):
    if not test:
        raise ArithmeticError(label)


@dataclass(frozen=True)
class Bound:
    lo: F
    hi: F

    def __add__(self, other):
        other = enclose(other)
        return Bound(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Bound(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, value):
        require(isinstance(value, (int, F)), "only rational scalar products")
        a, b = self.lo*value, self.hi*value
        return Bound(min(a, b), max(a, b))

    __rmul__ = __mul__


def enclose(x):
    return x if isinstance(x, Bound) else Bound(F(x), F(x))


def atanh_pair(x):
    require(1 <= x <= 2, "log reduction")
    z = (x-1)/(x+1)
    s = sum(z**j/j for j in range(1, 49, 2))
    return s, s + z**49/(49*(1-z*z))


HALF_LOG_TWO = atanh_pair(F(2))


@lru_cache(None)
def log(x):
    x = F(x)
    require(x > 0, "nonpositive logarithm argument")
    k = x.numerator.bit_length() - x.denominator.bit_length()
    k -= int(x < F(2)**k)
    l, h = atanh_pair(x / F(2)**k)
    u, v = HALF_LOG_TWO
    unit = 10**23
    return Bound(k + F((l*unit)//v, unit), k - F((-h*unit)//u, unit))


def vec(s):
    return tuple(F(x) for x in s.split())


def H(x):
    require(len(x) > 0 and min(x) >= 0, "entropy domain")
    return sum((v * log(sum(x)/v) for v in x if v), enclose(0))


def tangent(x, at):
    require(min(x) >= 0 and min(at) > 0, "entropy tangent")
    return sum(v*log(sum(at)/u) for v, u in zip(x, at, strict=True))


def linear_mask(x, weights):
    a, b = vec(weights)
    return sum(x)*log((2+a+b+a*b)/2) - x[0]*log(a) - x[2]*log(b)


def J(x):
    return x[1], x[0]+x[2]


def union(x):
    return x[0]+x[1], x[2]


def mix(a, b, t=F(1, 2)):
    require(0 <= t <= 1, "convex parameter")
    return tuple(x*(1-t)+y*t for x, y in zip(a, b, strict=True))


# The two cuts are 0.096 of UE and 0.048 of UF, measured from U.
U = (F(1, 3),)*3
E = vec("0 .5 .5")
FAR = vec("0 1 0")


def exterior(e, f):
    return (mix(f, e, F(".73630")) + vec(".100780 .087658 .189109 0 0 0"),
            ".81711 .49997",
            (e + vec(".100215 .087359 .194648 .098094 0 0"),
             f + vec(".102568 .088702 .173878 .105245 0 0"),
             E + vec("0 .133409 .268956 0 0 0"), FAR + vec("0 .259925 0 0 0 0")))


def upper(x, digits=11):
    unit = 10**digits
    value = -((-x*unit)//1)
    return f"{value//unit}.{value%unit:0{digits}d}"


def check(data):
    pair, z, x, local, central, dims, pu, pe, pf = data
    time_base, space_base = vec(pair)
    Z, X = vec(z), vec(x+" 0")
    h = tuple(a+b for a, b in zip(Z, X, strict=True))
    r, w, *axes, phi = vec(dims)
    q = H(h) - H(Z) - H(X)
    d1 = H(J(Z)) + Z[0] + Z[2]
    m1 = 2*H(Z)-d1
    require(len(Z) == 3 and X[-1] == 0 and min(*Z, *X[:2], w, r, *axes) > 0, "local shape")
    require(q.lo > 0 and r < sum(Z) and sum(h) < 1, "local proportions")
    require(linear_mask(Z, local).hi < (H(Z)-r).lo and (H(Z)-r).hi < m1.lo, "zero address")
    first = H((h[0], h[1]+h[2]))
    b, c = axes
    require((d1+q).hi < r+b and first.hi < c, "frequency groups")
    require((w*b+b*c+c*w)**2 < 4*w*b*c*(phi-r), "rectangular inequality")
    require(r+max(w+b, b+c, c+w) < phi and sum(h) < phi, "axis lengths")
    cut = F(".096")
    e, f = mix(U, E, cut), mix(U, FAR, cut/2)
    u, a, b = U+vec(pu), e+vec(pe), f+vec(pf)
    out_anchor, outer_weights, outside = exterior(e, f)

    def pieces(v):
        y = v[3:6]
        p = v[:3]
        t, lam, eta = v[6:]
        g = tuple(pi-yi-lam*hi-di for pi, yi, hi, di in zip(p, y, h, (eta, 0, 0), strict=True))
        return g, y, t, lam, eta

    def inspect(v):
        g, y, t, lam, eta = pieces(v)
        require(sum(v[:3]) == 1 and 0 <= v[0] <= v[2] <= v[1], "sorted profile")
        require(min(*g, *y, t, lam, 1-lam, eta) >= 0, "nonnegative masses")
        require(t <= min(g[0]+g[2], (H(y[:2])+lam*H(X)).lo), "address length")

    def tight(v, anchor, weights):
        # The first three rows after the entropy cancellations.
        g, y, t, lam, _ = pieces(v)
        G = pieces(anchor)[0]
        ac = g[0], g[2]
        hp = tangent(v[:3], anchor[:3])
        return (
            hp-H(ac)-H(union(y))+lam*(phi-H(h)+H(X))+sum(y)+max(0, sum(ac)-t-lam*w),
            hp+tangent(ac, (G[0], G[2]))-sum(ac)-H(y[:2])+lam*(m1-H(Z)-H(X))+t,
            hp-H(g)+linear_mask(g, weights)+t-lam*r,
        )

    def rows(v, outer):
        g, y, t, lam, eta = pieces(v)
        G, Y = pieces(out_anchor if outer else u)[:2]
        ac = g[0], g[2]
        d = sum(y)
        k = sum(y[:2])+lam*sum(X)
        m = sum(g)+lam*sum(Z)
        s = tangent(union(y), union(Y))
        b0 = tangent(J(g), J(G))
        cells = tangent(g, G)+lam*H(Z)+s
        if outer:
            require(lam == eta == 0, "ordinary exterior")
            cover = tangent((sum(g), d), (sum(G), sum(Y)))-sum(H(vv) for vv in zip(g, y))
        else:
            cover = tangent(v[:3], U)-H(g)-H(y)-lam*(H(Z)+H(X))
        time = [
            cover+b0+sum(ac)+1-sum(g)-lam*q,
            cover+m*log(F(5, 2))+d+lam*H(X)+t,
            cover+cells,
            cover+1+k,
        ]
        space = cells+lam*q, lam*phi+d+k, m*log(3), 1+k
        if outer:
            time.extend((
                cover+b0+sum(ac)+d+k-t,
                cover+b0+2*tangent(ac, (G[0], G[2]))-sum(ac)+s+t,
                cover+linear_mask(g, outer_weights)+tangent(y, Y)+t,
            ))
        return time, space

    times, spaces = [], []
    for centre, entries in ((True, (u, a, b)), (False, outside)):
        for point in entries:
            inspect(point)
            costs, memory = rows(point, not centre)
            times.extend(costs)
            spaces.extend(memory)
    for point in (u, a, b):
        times.extend(tight(point, u, central))
    tmax = max(enclose(v).hi for v in times)
    smax = max(enclose(v).hi for v in spaces)
    require(tmax <= F(upper(tmax)) < log(time_base).lo, "time base "+pair)
    require(smax <= F(upper(smax)) < log(space_base).lo, "space base "+pair)
    print("Walsh", pair, upper(tmax), upper(smax))


if __name__ == "__main__":
    for row in WALSH:
        check(row)
