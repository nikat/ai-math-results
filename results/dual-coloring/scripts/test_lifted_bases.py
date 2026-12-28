"""Independent polynomial checks and comparisons of both search circuits."""
from random import Random
from local_bases import Field
from lifted_bases import AdditiveProduct, lifted
from test_local_bases import require, run


def test_products():
    rng = Random(20261228)
    F = Field(100)
    count = 0
    for t in list(range(18)) + [23, 31, 32, 33, 47, 64, 100]:
        mult = AdditiveProduct(t, F)
        for _ in range(5):
            a = [rng.randrange(F.q) for _ in range(t+1)]
            b = [rng.randrange(F.q) for _ in range(t+1)]
            c = [0]*(t+1)
            for i, x in enumerate(a):
                for j in range(t+1-i):
                    c[i+j] ^= F.mul(x, b[j])
            require(mult(a, b) == c, "additive product", t)
            count += 1
    print("Additive products against schoolbook:", count, flush=True)


if __name__ == "__main__":
    test_products()
    run(lifted)
