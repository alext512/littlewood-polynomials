"""Exact norms, channel changes and cell moment repairs in finite examples."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import ceil, floor

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def mean(row):
    return sum(row)/len(row)


def distance(a, b):
    return mean([abs(x-y) for x, y in zip(a, b)])


def type_intervals(row, N):
    # Compress consecutive samples of the same original entry.
    p = len(row)
    samples = [Q(floor(x*N), N) for x in row]
    steps = [(ceil(Q(i*N, p)), samples[i]) for i in range(p)]
    return [(Q(j, N), Q(k, N), x) for (j, x), (k, _) in
            zip(steps, steps[1:]+[(N, None)]) if k > j]


def averages(row, N):
    p = len(row)
    ans = []
    error = Q(0)
    steps = type_intervals(row, N)
    for i, x in enumerate(row):
        start, end = Q(i, p), Q(i+1, p)
        total = Q(0)
        for left, right, y in steps:
            width = max(0, min(end, right)-max(start, left))
            total += y*width
            error += abs(x-y)*width
        ans.append(p*total)
    assert distance(ans, row) <= error <= Q(3, N)
    return ans


def quantiles():
    count = 0
    for p in (3, 5, 7):
        for row in combinations_with_replacement([Q(j, 3) for j in range(-3, 4)], p):
            for N in (2, 5, 13):
                samples = [Q(floor(row[j*p//N]*N), N) for j in range(N)]
                full = [v for a, b, v in type_intervals(row, N)
                        for _ in range(int((b-a)*N))]
                assert samples == full
                averages(row, N)
                count += 1
    print("sampled types and integrated errors:", count)


def mix(rows):
    # Half identity plus half a cyclic permutation.
    return [[(x+y)/2 for x, y in zip(a, b)] for a, b in zip(rows, rows[1:]+rows[:1])]


def transpose(rows):
    return [list(col) for col in zip(*rows)]


def move(rows, delta, N, stochastic):
    p = len(rows)
    before = [mean(c) for c in transpose(rows)]
    original = list(map(mean, rows))
    assert sorted(original) == original and sum(original) == 0
    approx = averages(original, N)
    if stochastic:
        rows = mix(rows)
        approx = [(a+b)/2 for a, b in
                  zip(approx, approx[1:]+approx[:1])]
    old = list(map(mean, rows))
    new = old[:]
    new[0] += Q(1, 16*N)
    new[-1] -= Q(1, 16*N)
    if stochastic:
        assert distance(approx, new) <= Q(3, N)
    else:
        assert type_intervals(old, N) == type_intervals(new, N)
    assert max(map(abs, old+new)) <= 1-delta
    assert distance(old, new) <= Q(6, N)
    moved = []
    for row, v, w in zip(rows, old, new):
        target = (1-delta/2)*(1 if w >= v else -1)
        ratio = (w-v)/(target-v)
        assert 0 <= ratio <= min(1, 2*abs(w-v)/delta)
        moved.append([x + ratio*(target-x) for x in row])
    changes = [mean(col)-v for col, v in zip(transpose(moved), before)]
    assert sum(changes) == 0 and max(map(abs, changes)) <= 24/(delta*N)
    result = [[x-y for x, y in zip(row, changes)] for row in moved]
    assert list(map(mean, result)) == new
    assert list(map(mean, transpose(result))) == before
    return result, sum(v != 0 for v in changes)


def transfers():
    delta = Q(1, 32)
    N = ceil(256*3/delta**2)
    nonzero = 0
    for p, q in ((3, 5), (5, 7)):
        time = 3
        a, b = [i-p//2 for i in range(p)], [i-q//2 for i in range(q)]
        z = [[Q(i, 11)+Q(j, 13)+Q(i*j*(t-1), 128) for j in b for t in range(time)]
             for i in a]
        first, used = move(z, delta, N, False)
        columns = [[first[i][j*time+t] for i in range(p) for t in range(time)]
                   for j in range(q)]
        final, more = move(columns, delta, N, True)
        nonzero += used+more
        assert max(abs(x) for row in final for x in row) <= 1-delta/4
        for t in range(time):
            assert sum(sum(row[t::time]) for row in final) == 0
        for i in range(p):
            assert mean([row[i*time+t] for row in final for t in range(time)]) == mean(first[i])
    assert nonzero
    print("two-base transfers, nonzero pointwise subtractions:", 2, nonzero)


def solve(matrix, rhs):
    a = [row+[x] for row, x in zip(matrix, rhs)]
    for i in range(len(rhs)):
        a[i] = [x/a[i][i] for x in a[i]]
        for j in range(len(rhs)):
            if j != i:
                a[j] = [x-a[j][i]*y for x, y in zip(a[j], a[i])]
    return [row[-1] for row in a]


def cells():
    checks = 0
    for M in (12, 24, 48):
        for size in range(1, 8):
            def row(i, m):
                return [Q((j+1)**(i+1)-j**(i+1), (i+1)*m**i) for j in range(m)]

            a = [row(i, M) for i in range(size)]
            ans = [Q((j*j+7*j+5) % 17-8, 24) for j in range(2*M)]
            target = [mean([x*y for x, y in zip(row(i, 2*M), ans)]) for i in range(size)]
            low = [(x+y)/2 for x, y in zip(ans[::2], ans[1::2])]
            dot = lambda x, y: mean([s*t for s, t in zip(x, y)])
            gram = [[dot(x, y) for y in a] for x in a]
            errors = [x-dot(r, low) for x, r in zip(target, a)]
            weights = solve(gram, errors)
            fixed = [v+sum(x*y for x, y in zip(weights, col))
                     for v, col in zip(low, transpose(a))]
            assert [dot(r, fixed) for r in a] == target
            assert max(map(abs, fixed)) < 1
            checks += 1
    print("exact cell repairs:", checks)


if __name__ == "__main__":
    quantiles()
    transfers()
    cells()
