#!/usr/bin/env python3
"""
Second check for the paper on truncated Niagara tables. It shares no code with verify.py.

It tests the steps of the proofs, with the notation of the paper:

  part A  Lemma 2.1 for many pairs a, b with fractions;
  part B  Proposition 4.1 for all targets, all levels m, all sets S and all top sets H in small cases. The
          costs c_m(S) come from a search over all vectors of loads, also with negative loads. In the
          same cases the recursion over the levels from Section 5.3 gives the same costs. Theorem 6.1 for
          all targets in small cases, also for targets with thirds, and Theorem 1.2 for these;
  part C  random targets, also with equal parts, zeros and fractions: Proposition 4.1 with the costs from
          the recursion, and for Niagara the phases, h, l, M, T, |R cap H| and K_1 to K_4 of Section 5.4;
  part D  the changed targets of Section 6, for which Niagara makes the same rules.

A target is given by integers P_i with the sum D*2^W and means p_i = P_i / D. All computations use integers.
The last line has to be CONFIRMED.
"""
import itertools
import random

ones = [bin(x).count('1') for x in range(1 << 12)]


def size_of_move(a, b, D):
    """Lemma 2.1(a), for max(a, b) >= D. All numbers are multiples of 1/D, and D stands for 1."""
    low, high = (a, b) if a < b else (b, a)
    s = D
    while 2 * s <= high:
        s *= 2
    if low <= s:
        return s
    return 2 * s if a + b >= 3 * s else s


class Run:
    """Niagara for a target, one rule at a time. rng decides between equal deviations."""

    def __init__(self, P, D, W, rng=None):
        self.D, self.rng, self.full = D, rng, D << W
        assert sum(P) == self.full
        self.d = list(P)
        self.rules = []
        i = self.pick(max(self.d))
        self.d[i] -= self.full
        self.rules.append((None, i, self.full))

    def pick(self, value):
        where = [i for i, x in enumerate(self.d) if x == value]
        return self.rng.choice(where) if self.rng else where[0]

    def error(self):
        return max(max(self.d), -min(self.d))

    def step(self):
        """One more rule. For errors below 1 the change of the algorithm for real targets is used: a move of
        size 1 if it makes the total deviation smaller, and otherwise the algorithm ends."""
        a, b = max(self.d), -min(self.d)
        if a <= 0:
            return False
        if max(a, b) >= self.D:
            s = size_of_move(a, b, self.D)
        elif a + b > self.D:
            s = self.D
        else:
            return False
        i, j = self.pick(a), self.pick(-b)
        self.d[i] -= s
        self.d[j] += s
        self.rules.append((j, i, s))
        return True


def level(P, D, m):
    """u, the remainders t*f_i as integers, F and the set A as a bit mask."""
    t = D << m
    u, rest = [x // t for x in P], [x % t for x in P]
    assert sum(rest) % t == 0
    return u, rest, sum(rest) // t, sum(1 << i for i, x in enumerate(rest) if x)


def top_sets(rest):
    yield 0
    for theta in sorted(set(rest)):
        if theta:
            yield sum(1 << i for i, x in enumerate(rest) if x >= theta)


def subsets(mask, size):
    bits = [1 << i for i in range(12) if mask >> i & 1]
    return [sum(c) for c in itertools.combinations(bits, size)]


# ------------------------------------------------------------------------------------------ part A

def lemma_2_1(rng):
    count = 0
    for D in (16, 48):
        for _ in range(12000):
            a, b = rng.randint(1, 40 * D), rng.randint(1, 40 * D)
            if rng.random() < 0.3:
                a = rng.choice([D // 2, D, 2 * D, 3 * D, 4 * D, 8 * D]) + rng.randint(0, 2)
            if rng.random() < 0.3:
                b = max(1, rng.choice([D, 2 * D, 3 * D, 4 * D, 6 * D, 8 * D]) - rng.randint(0, 2))
            if max(a, b) < D:
                continue
            powers = [D * 2 ** x // 16 for x in range(12)]                  # 1/16, 1/8, ..., 128
            best = min(abs(a - s) + abs(b - s) for s in powers)
            s = max(s for s in powers if abs(a - s) + abs(b - s) == best)
            assert s == size_of_move(a, b, D) >= D                          # (a), and (c) for m = 0
            top = max(a, b)
            assert -b <= min(a - s, s - b) and max(a - s, s - b) <= a and max(abs(a - s), abs(s - b)) < top   # (b)
            assert abs(a - s) + abs(b - s) < a + b                          # (d)
            m = D
            while m <= top:                                                 # (c)
                assert s >= m
                m *= 2
            count += 1
    for a, b in itertools.product(range(1, 41), repeat=2):                  # so the sizes never increase, Section 1.3
        for c, e in ((a - 1, b), (a, b - 1)):
            if c and e:
                assert size_of_move(c, e, 1) <= size_of_move(a, b, 1)
    return count


# ------------------------------------------------------------------------------------------ part B

def all_costs(w, k):
    """Smallest number of rules for every vector of k loads with sum 2^w, entries from -2^w to 2^(w+1)."""
    N = 1 << w
    now = {tuple(N if i == j else 0 for i in range(k)) for j in range(k)}
    cost = dict.fromkeys(now, 1)
    n = 1
    while now:
        n += 1
        new = set()
        for q in now:
            for i, j in itertools.permutations(range(k), 2):
                for x in range(w + 1):
                    a, b = q[i] - (1 << x), q[j] + (1 << x)
                    if a >= -N and b <= 2 * N:
                        r = list(q)
                        r[i], r[j] = a, b
                        r = tuple(r)
                        if r not in cost:
                            cost[r] = n
                            new.add(r)
        now = new
    return cost


def decreasing(total, k, cap):
    if k == 0:
        return [()] if total == 0 else []
    return [(x,) + y for x in range(min(total, cap), -1, -1) for y in decreasing(total - x, k - 1, x)]


def costs_by_levels(P, D, W):
    """c_m(S) for all m and S. The estimate (5.6) is an equality for the best set S': the moves of size t
    can be added again."""
    result = {}
    for m in range(W, -1, -1):
        u, rest, F, A = level(P, D, m)
        if m == W:
            result[m] = {S: 1 for S in subsets(A, F)}
            continue
        B = sum(1 << i for i, x in enumerate(u) if x % 2)
        above, now = result[m + 1], {}
        for S in subsets(A, F):
            both, one = B & S, B ^ S
            small = ones[one] // 2
            now[S] = small + min(above[both | Y] for Y in subsets(one, small))
        result[m] = now
    return result


def niagara_levels(P, D, W, rng):
    """T_m and R_m for m = W, ..., 0."""
    run, result = Run(P, D, W, rng), {}
    for m in range(W, -1, -1):
        t = D << m
        while run.error() >= t:
            assert run.step()
        u, rest, F, A = level(P, D, m)
        loads = [(x - d) for x, d in zip(P, run.d)]
        R = 0
        for i, q in enumerate(loads):
            assert q % t == 0 and q // t - u[i] in (0, 1)                   # formula (3.2)
            if q // t > u[i]:
                assert rest[i]
                R |= 1 << i
        assert bin(R).count('1') == F
        result[m] = (len(run.rules), R)
    return result


def proposition(P, D, W, cost, rng):
    """Proposition 4.1 for all S and H, and T_m as the smallest cost."""
    count, found = 0, niagara_levels(P, D, W, rng)
    for m in range(W + 1):
        T, R = found[m]
        assert T == min(cost[m].values())
        for H in top_sets(level(P, D, m)[1]):
            right = T - ones[R & H]
            for S, c in cost[m].items():
                assert c - ones[S & H] >= right
                count += 1
    return count


def small_cases(rng):
    table, targets, triples, totals, thirds = {}, 0, 0, 0, 0
    for k, top in ((2, 5), (3, 4), (4, 3), (5, 2)):
        for w in range(top + 1):
            table[w, k] = all_costs(w, k)
        for W in range(1, top + 1):
            layers = {}
            for q, n in table[W, k].items():
                layers.setdefault(n, []).append(q)
            for P in decreasing(1 << W, k, 1 << W):
                cost = costs_by_levels(P, 1, W)
                for m in range(W + 1):                                      # recursion against search
                    u = level(P, 1, m)[0]
                    for S, c in cost[m].items():
                        assert table[W - m, k][tuple(x + (S >> i & 1) for i, x in enumerate(u))] == c
                triples += proposition(P, 1, W, cost, rng)
                targets += 1
            for D in (1, 3):                                                # Theorem 6.1, and 1.2 for thirds
                if D == 3 and (W, k) == (5, 2):
                    continue
                for P in decreasing(D << W, k, D << W):
                    run, least, error = Run(P, D, W, rng), 10 ** 9, 10 ** 9
                    for n in range(1, max(layers) + 1):
                        if n > 1:
                            run.step()
                        for q in layers.get(n, ()):
                            d = [abs(x - D * y) for x, y in zip(P, q)]
                            least, error = min(least, sum(d)), min(error, max(d))
                        assert sum(map(abs, run.d)) == least
                        t = D
                        while t <= D << W:
                            assert error >= t or run.error() < t
                            t *= 2
                        totals += 1
                    thirds += D == 3
    return targets, triples, totals, thirds


# ------------------------------------------------------------------------------------------ part C

def random_target(rng, k, W):
    kind = rng.randrange(6)
    D = rng.choice([1, 1, 1, 3, 5, 12])
    full = D << W
    if kind == 0:
        cuts = sorted(rng.randint(0, full) for _ in range(k - 1))
        P = [b - a for a, b in zip([0] + cuts, cuts + [full])]
    elif kind == 1:                                                         # few different parts
        values = [rng.randint(0, full // k) for _ in range(2)]
        P = [rng.choice(values) for _ in range(k - 1)]
    elif kind == 2:                                                         # near powers of two
        P = [max(0, (D << rng.randrange(W)) + rng.randint(-1, 1)) for _ in range(k - 1)]
    elif kind == 3:                                                         # many zeros
        P = [rng.choice([0, rng.randint(0, full // k)]) for _ in range(k - 1)]
    elif kind == 4:                                                         # equal remainders
        g = D << rng.randrange(W)
        rest = rng.randrange(g)
        P = [g * rng.randint(0, full // (k * g)) + rest for _ in range(k - 1)]
    else:                                                                   # equal small parts
        P = [rng.randint(1, max(1, full // (2 * k)))] * (k - 1)
    if len(P) < k:
        P.append(full - sum(P))
    if min(P) < 0:
        return random_target(rng, k, W)
    rng.shuffle(P)
    return P, D


def phases(P, D, W, rng):
    """Section 5.4: follow Niagara from level m + 1 to level m and compare with the formulas."""
    run, count = Run(P, D, W, rng), 0
    for m in range(W - 1, -1, -1):
        t = D << m
        while run.error() >= 2 * t:
            assert run.step()
        T1 = len(run.rules)
        up1 = {i for i, d in enumerate(run.d) if (P[i] - d) // (2 * t) > P[i] // (2 * t)}   # the set R'
        F1 = sum(x % (2 * t) for x in P) // (2 * t)
        f = [x % t for x in P]
        B = {i for i, x in enumerate(P) if x // t % 2}
        A = {i for i, x in enumerate(f) if x}
        F, e = sum(f) // t, F1 - len(B)
        assert F == 2 * F1 - len(B) == F1 + e and len(up1) == F1
        for i, d in enumerate(run.d):                                       # formula (5.11)
            assert d == f[i] + t * (i in B) - 2 * t * (i in up1)

        def kind(i):
            d = run.d[i]
            if d >= t:
                return 'high'
            if d <= -t:
                return 'low'
            assert d == f[i] or (f[i] and d == f[i] - t)
            return 'down' if d == f[i] else 'up'

        kinds = [kind(i) for i in range(len(P))]
        h, l = kinds.count('high'), kinds.count('low')
        for _ in range(min(h, l)):                                          # first phase
            before = list(run.d)
            run.step()
            j, i, s = run.rules[-1]
            assert before[i] >= t and before[j] <= -t and s in (t, 2 * t)
            now = sorted((kind(i), kind(j)))
            assert now == ['down', 'up'] if before[j] < -t else now == ['down', 'down']
        middle = [kind(i) for i in range(len(P))]
        assert not ('high' in middle and 'low' in middle)
        while run.error() >= t:                                             # second phase
            run.step()
            assert run.rules[-1][2] == t
        T = len(run.rules)
        R = {i for i in range(len(P)) if kind(i) == 'up'}
        assert len(R) == F and T == T1 + max(h, l)
        for theta in [None] + sorted(set(f) - {0}):
            H = {i for i in A if theta is not None and f[i] >= theta}
            classes = [B & H, (B & A) - H, B - A, H - B, A - (B | H)]
            k1, _, _, k4, _ = map(len, classes)
            r1, r2, r3, r4, r5 = (len(c & up1) for c in classes)
            assert r1 + r2 + r3 + r4 + r5 == F1
            assert h == len(B) - (r1 + r2 + r3) == r4 + r5 - e and l == r3 + r4 + r5 and l - h == r3 + e
            M = sum(middle[i] in ('up', 'low') for i in H)
            assert M == min(k1 + r4, r1 + r4 + r5)                          # formula (5.13)
            K = r3 + r4 + r5 - k1 - k4, -r1 - e, r5 - k1 - e, -(r1 + r2 + r3) - 2 * e
            assert h - M == max(K[1], K[2])
            left = T - len(R & H) - T1
            assert left == (max(K[:3]) if l >= h else max(K[1:])) <= max(K)
            count += 1
    return count


# ------------------------------------------------------------------------------------------ part D

def changed_target(P, D, W, m, E):
    """The target t(u + g) of Section 6 with epsilon = 1/E, written with a common denominator."""
    t = D << m
    u, f = [x // t for x in P], [x % t for x in P]
    a, F = sum(1 for x in f if x), sum(f) // t
    if not a:
        return False
    factor = E * a                                                          # common denominator D * factor
    P2 = [factor * t * u[i] + ((E - 1) * F * t + a * f[i] if f[i] else 0) for i in range(len(P))]
    one, two = Run(P, D, W), Run(P2, D * factor, W)
    while True:
        assert (one.error() >= t) == (two.error() >= t * factor)
        assert [(j, i, s * factor) for j, i, s in one.rules] == two.rules
        if one.error() < t:
            return True
        one.step()
        two.step()


def main():
    rng = random.Random(2026)
    print('Part A: Lemma 2.1 for %d pairs a, b' % lemma_2_1(rng))
    print('Part B: %d targets, Proposition 4.1 for %d choices of m, S and H, Theorem 6.1 in %d cases (%d targets with thirds)' % small_cases(rng))
    triples = count = same = 0
    for _ in range(500):
        k, W = rng.randint(2, 7), rng.randint(2, 9)
        P, D = random_target(rng, k, W)
        triples += proposition(P, D, W, costs_by_levels(P, D, W), rng)
    for _ in range(3000):
        k, W = rng.randint(2, 20), rng.randint(2, 14)
        P, D = random_target(rng, k, W)
        count += phases(P, D, W, rng)
        same += sum(changed_target(P, D, W, m, E) for m in rng.sample(range(W + 1), 2) for E in (2, 1000))
    print('Part C: Proposition 4.1 for %d choices with random targets, the phases of Niagara for %d choices of m and H' % (triples, count))
    print('Part D: the same rules for %d changed targets' % same)
    print('CONFIRMED')


if __name__ == '__main__':
    main()
