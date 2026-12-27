"""Reproduce the finite check in Guard v1, section 6. Run without -O."""
from check_edition import ROOT, program


def words(limit):
    # A word of weight s is a composition of s into parts a+1.
    # Bits at the s-1 internal positions specify the cuts between parts.
    for size in range(1, limit + 1):
        for cuts in range(1 << (size - 1)):
            word = [0]
            for i in range(size - 1):
                if cuts >> i & 1:
                    word.append(0)
                else:
                    word[-1] += 1
            yield size, word


def update(word):
    """Compute the next word with numerical digits, independently of the tape."""
    end = len(word)
    while end and word[end - 1] == 0:
        end -= 1
    if not end:
        return [len(word) + 2]
    c = word[end - 1]
    start = end - 1
    while start and word[start - 1] >= c:
        start -= 1
    out = word[:end]
    out[-1] -= 1
    donor = out[start:]
    remaining = len(word) - end + 2
    while remaining:
        for digit in donor:
            payment = min(remaining, digit + 1)
            out.append(payment - 1)
            remaining -= payment
            if not remaining:
                break
    return out


def encode(word, head):
    # A finite window with a checked boundary. Outside it all cells stay blank.
    live = b"\0\1" + b"".join(b"\1\0" * a + b"\1\1" for a in reversed(word)) + b"\1\1"
    tape = bytearray(128)
    assert 0 <= head and head + len(live) <= len(tape)
    tape[head:head + len(live)] = live
    return tape


def table(n):
    arms = program(ROOT / f"lean/Guard{n}.tm", 22, n)
    return [[(int(a[0]), 1 if a[1] == "R" else -1, int(a[2:])) for a in
             (arms[q, 0], arms[q, 1])] for q in range(n)]


def check_projection(a, b):
    def project(q):
        return 23 if q == 25 else q

    for q, row in enumerate(b):
        for bit, (write, move, target) in enumerate(row):
            assert (write, move, project(target)) == a[project(q)][bit]
            assert (target == 25) == ((q, bit) == (22, 0))


def dispatch(machine, size, word, expected):
    head, q = 32, 2
    tape = encode(word, head)
    signals = []
    marked = len(machine) == 25
    for tick in range(64 * (size + 1) ** 2):
        bit = tape[head]
        write, move, target = machine[q][bit]
        event = (q == 22 and bit == 0) if marked else (target == 25)
        if event:
            signals.append(tick)
        tape[head] = write
        head += move
        assert 0 <= head < len(tape), word
        q = target
        if q == 2 and head == 30 and tape == expected:
            if any(word):
                assert not signals, word
            else:
                assert signals == [2 * size + 6] and tick + 1 == 12 * size + 42, word
            return tick + 1
    raise AssertionError((word, "No matching dispatch within the quadratic bound"))


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    a, b = table(25), table(26)
    check_projection(a, b)
    count = total = longest = 0
    for size, word in words(18):
        expected = encode(update(word), 30)
        duration = dispatch(a, size, word, expected)
        assert dispatch(b, size, word, expected) == duration, word
        count += 1
        total += duration
        longest = max(longest, duration)
    print(f"Each machine passed {count:,} words in {total:,} moves. Longest dispatch {longest:,}.")
    assert (count, total, longest) == (262143, 47384968, 1214)


if __name__ == "__main__":
    main()
