"""Regression checks for the pending-child cutoff and first ordinary prices.

Run from the project directory. These Python values are checked separately
in Lean. No Python output is imported as a proof.
"""
from fractions import Fraction
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "experiments" / "average-case"))
import bound


def require(label, got, expected):
    if got != expected:
        raise ValueError(f"{label} gave {got}, expected {expected}")
    print(label, got)


def main():
    u = bound.node(1, bound.U)
    pending = bound.node(2, bound.D, u, u)
    other = bound.node(2, bound.U, u, u)
    block = bound.node(3, bound.Q, pending, other)
    require("Q15 high", bound.high(block, True)[0], 5)
    require("Q15 low", bound.low(block, True)[0], Fraction(7, 2))
    require("Q15 completion", bound.finish(block), Fraction(17, 7))

    _, initial = bound.initial(5)
    for word, price in [
        ("", Fraction(6066896, 3075975)),
        ("L", Fraction(820662082212017, 102842455747500)),
        ("H", Fraction(2045000092531, 181379992500)),
        ("HH", Fraction(9399978321593, 544139977500)),
    ]:
        state, paid = initial, 0
        for letter in word:
            charge, state = bound.visit(state, letter)
            paid += charge
        require(f"ordinary {word or 'empty'}", paid + bound.finish(state), price)


if __name__ == "__main__":
    main()
