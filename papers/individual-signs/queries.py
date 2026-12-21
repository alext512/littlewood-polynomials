"""Cold calls, threshold boundaries and exterior placement, Python 3.11+."""
from pathlib import Path
import math
import subprocess
import sys
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import digits as dg
import lift as lf


def cold():
    # A new isolated interpreter for each position. The requested site
    # depends on T and F, calculated outside the implementation.
    n = 24 * 4096**250
    F = 3072 * 134471841**31
    T = 4096**30 + (n-4096**30) % (2*F)
    B = T//2
    m = n//2
    x = m + B*(F-1)
    right = m + B + F*B*(F-1)*4096
    left = n-1-right
    expected = ((m-1, 1, 1), (m, 1, 1), (m+1, -1, -1),
                (x, 1, 1), (x+1, -1, -1), (right, 1, 1),
                (left, 1, -1), (left-F+1, -1, 1), (left-F, 1, 1))
    # For the last two positions obtain the seed endpoint by a separate
    # calculation: the last digit list is bad, so its value is sign A_(T0-1).
    R = (1, -4, 5, 0, -5, 4, -1)
    bits = []
    for j in range(3072-6):
        bits.append((1-sum(R[i]*bits[j-i] for i in range(1, min(6, j)+1))) % 2)
    assert bits[-1] == 1 and R[-1] == -1
    assert left-F > 0 and n-right >= F
    out = []
    for flag in (0, 1):
        values = []
        for record in expected:
            i = record[0]
            cmd = [sys.executable, "-I", "-B", "-X", "utf8", str(Path(__file__).resolve()),
                   "one", hex(n), str(flag), hex(i)]
            z = subprocess.run(cmd, check=True, stdout=subprocess.PIPE, text=True)
            got = int(z.stdout)
            assert got == record[flag+1], (expected.index(record), flag, got)
            values.append("+" if got == 1 else "-")
        out.append("".join(values))
    print("Fresh interpreter queries, reflected and asymmetric", 2*len(expected), *out)


def boundaries():
    for n, k, error in ((6, 2, "dyadic obstruction"),
                        (2, 1, "outside the sufficient test"),
                        (480, 13, "outside the sufficient test"),
                        (4096**250-8, 4, "outside the sufficient test")):
        try:
            lf.signs(n, k)
        except ValueError as ex:
            assert str(ex) == error
        else:
            raise AssertionError((k, error))
    n = 4096**250
    rule = lf.signs(n, 4)
    assert lf.threshold(n, 4, 4, 4096) == 4096**10
    assert rule(0) == rule(n-1) == -1
    for i in (-1, n):
        try:
            rule(i)
        except IndexError:
            pass
        else:
            raise AssertionError("index bounds")

    # The binary term binds. Avoid unrelated odd roots by including
    # every odd prime power through d. This tests the threshold only.
    k = 16383
    d, E = dg.parameters(k)
    a = math.factorial(d)
    n = (k+1)*(a//(a & -a))
    assert lf.charge(n, k) == 1 and E**10 < 2**k
    assert lf.threshold(n, k, d, E) == 2**k
    assert lf.forced(k, d, 2**k)[2] == 0  # equality in (18)
    # Strict transition at an odd base and a binary equality at a later power.
    assert lf.forced(4, 4, 9)[3] == 0
    assert lf.forced(4, 4, 8)[3] == 1
    assert lf.forced(8, 4, 4)[2] == 3
    assert lf.forced(8, 4, 4)[4] == 1
    print("Rejected requests, invalid indices, exact lower threshold", 4, 2, "passed")
    print("Binding binary term at order", k, "with d", d, "and S = 2^k")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    if len(sys.argv) == 5 and sys.argv[1] == "one":
        n, mode, i = (int(t, 0) for t in sys.argv[2:])
        assert mode in (0, 1)
        assert not dg.Seed.odd.cache_info().currsize
        assert not lf.phi.cache_info().currsize
        assert not lf.nilpotents.cache_info().currsize
        assert not lf.Template.__call__.cache_info().currsize
        print(lf.signs(n, 4, asymmetric=bool(mode))(i))
    elif len(sys.argv) == 1:
        cold()
        boundaries()
    else:
        raise ValueError("Run without arguments for the complete check.")
