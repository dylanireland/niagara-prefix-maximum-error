#!/usr/bin/env python3
"""
Truncated Niagara tables: checks for small numbers of addresses and servers.

The program knows only the definitions in Section 1 of the paper: tables of prefix rules, sequences
of rules, and the algorithm Niagara. It checks

  part 1  Table 1, and for all targets with at most 16 addresses (Section 1.3): the first n rules of Niagara
          are written down as prefix rules, and the server of every address is looked up;
  part 2  Theorem 1.2 and Corollary 1.3 against all sequences of rules with loads between -N and 2N;
  part 3  the same for more addresses and servers against all sequences in which no load becomes negative
          (these include all tables), the largest value of G_n / E_n in Section 8.1, and the statement on
          the largest overload in Section 8.2;
  part 4  the numbers in the examples of Sections 1 and 7.

All numbers are integers. The last line has to be CONFIRMED.
"""
from operator import sub


def niagara(target):
    """The complete run: a list of (from, to, size, deviations after this rule)."""
    total = sum(target)
    d = list(target)
    server = d.index(max(d))
    d[server] -= total
    run = [(None, server, total, tuple(d))]
    while any(d):
        i, j = d.index(max(d)), d.index(min(d))
        a, b = d[i], -d[j]
        best = size = None
        power = 1
        while power <= 2 * total:
            value = abs(a - power) + abs(b - power)
            if best is None or value <= best:      # with <= the largest of the best sizes is kept
                best, size = value, power
            power *= 2
        assert 1 <= size <= total
        d[i] -= size
        d[j] += size
        run.append((j, i, size, tuple(d)))
    return run


def maximum_error(d):
    return max(max(d), -min(d))


def targets(total, k, largest=None):
    """All vectors of k nonnegative integers with the given sum, in decreasing order."""
    if largest is None:
        largest = total
    if k == 1:
        if total <= largest:
            yield (total,)
        return
    for x in range(min(total, largest), -1, -1):
        if x * k < total:
            break
        for rest in targets(total - x, k - 1, x):
            yield (x,) + rest


# ---------------------------------------------------------------- part 1: real tables of prefix rules

def look_up(table, address):
    """The server of the longest prefix in the table with which the address begins."""
    for length in range(len(address), -1, -1):
        if address[:length] in table:
            return table[address[:length]]
    raise AssertionError('no rule for ' + address)


def add_rule(table, bits, move):
    """Write one rule of Niagara as a prefix rule: the first block of the right size that belongs to its server."""
    source, server, size, _ = move
    length = bits - (size.bit_length() - 1)
    if source is None:
        table[''] = server
        return ''
    assert max(map(len, table)) <= length          # the rules added before are not narrower
    for block in range(1 << length):
        prefix = format(block, '0%db' % length)
        if look_up(table, prefix + '0' * (bits - length)) == source:
            table[prefix] = server
            return prefix
    raise AssertionError('no block left')


def real_tables(bits, k):
    addresses = [format(x, '0%db' % bits) for x in range(1 << bits)]
    count = 0
    for p in targets(1 << bits, k):
        table = {}
        for n, move in enumerate(niagara(p), 1):
            add_rule(table, bits, move)
            servers = [look_up(table, x) for x in addresses]
            assert len(table) <= n
            assert tuple(p[i] - servers.count(i) for i in range(k)) == move[3]
            count += 1
    return count


def table_1():
    p, table, lines = (7, 6, 3), {}, []
    for n, move in enumerate(niagara(p), 1):
        prefix = add_rule(table, 4, move)
        row = ''.join(str(look_up(table, format(x, '04b')) + 1) for x in range(16))
        row = ' '.join(row[i:i + 4] for i in range(0, 16, 4))
        lines.append((n, prefix.ljust(4, '*'), move[1] + 1, row, move[3], maximum_error(move[3])))
    assert lines == [
        (1, '****', 1, '1111 1111 1111 1111', (-9, 6, 3), 9),
        (2, '0***', 2, '2222 2222 1111 1111', (-1, -2, 3), 3),
        (3, '000*', 3, '3322 2222 1111 1111', (-1, 0, 1), 1),
        (4, '1000', 3, '3322 2222 3111 1111', (0, 0, 0), 0)]
    return lines


# ------------------------------------------------ parts 2 and 3: the smallest numbers of rules by search

def rules_needed(bits, k, lowest, highest):
    """Breadth-first search over all vectors of loads. Servers can be renamed, so the loads are kept in
    decreasing order. No load may leave the range from lowest to highest on the way."""
    total = 1 << bits
    start = (total,) + (0,) * (k - 1)
    need, layer, n = {start: 1}, [start], 1
    while layer:
        n += 1
        following = []
        for q in layer:
            for i in range(k):
                if i and q[i] == q[i - 1]:
                    continue                       # the same move with another name
                for j in range(k):
                    if j == i or (j and q[j] == q[j - 1] and j - 1 != i):
                        continue
                    for x in range(bits + 1):
                        if q[i] - (1 << x) < lowest or q[j] + (1 << x) > highest:
                            break
                        r = list(q)
                        r[i] -= 1 << x
                        r[j] += 1 << x
                        r = tuple(sorted(r, reverse=True))
                        if r not in need:
                            need[r] = n
                            following.append(r)
        layer = following
    return need


def compare(bits, k, need, tables):
    """Test the theorem and the corollary for all targets and all n. The best way to give the loads of a
    vector to the servers is the sorted one, both for the maximum error and for the largest overload."""
    total = 1 << bits
    layers = {}
    for q, n in need.items():
        layers.setdefault(n, []).append(q)
    pairs = lost = 0
    ratio = (1, 1, None, None)
    for p in targets(total, k):
        run = niagara(p)
        assert need[p] == len(run)                 # the complete run is as short as possible
        smallest = overload = 2 * total
        for n in range(1, len(run) + 1):
            for q in layers.get(n, ()):
                d = list(map(sub, p, q))
                low, high = min(d), max(d)
                if high < smallest and -low < smallest:
                    smallest = max(high, -low)
                if tables and -low < overload:
                    overload = -low
            d = run[n - 1][3]
            error = maximum_error(d)
            pairs += 1
            lost += error > smallest
            power = 1
            while power <= 2 * total:              # Theorem 1.2
                assert not (smallest < power <= error), (p, n)
                assert not tables or not (overload < power <= -min(d)), (p, n)
                power *= 2
            if smallest == 0:                      # Corollary 1.3
                assert error == 0
            else:
                h = smallest.bit_length() - 1
                assert error <= 2 ** (h + 1) - 1 and 2 ** h * error <= (2 ** (h + 1) - 1) * smallest
                assert error < 2 * smallest
                if error * ratio[1] > ratio[0] * smallest:
                    ratio = (error, smallest, p, n)
    return pairs, lost, ratio


def largest_ratio(bits, k, ratio):
    """Section 8.1: the largest value of G_n / E_n is 2 - 4z/N."""
    total = 1 << bits
    if k == 2 or bits == 1:
        assert ratio[0] == ratio[1]
    else:
        z = -(-total // (2 * k - 2))
        assert ratio[0] * total == (2 * total - 4 * z) * ratio[1], (bits, k, ratio)


# ------------------------------------------------------------------------------------ part 4: examples

def errors(p, moves):
    """The deviations if the first rule belongs to server 0 and every move takes addresses from it."""
    d = list(p)
    d[0] -= sum(p)
    for server, size in moves:
        d[0] += size
        d[server] -= size
    return d


def examples(need):
    # Section 1.2
    p = (4, 1, 1, 1, 1)
    assert maximum_error(niagara(p)[1][3]) == 3 and maximum_error(errors(p, [(1, 2)])) == 2
    # Section 7.1
    for h in range(8):
        p = (2 ** (h + 1),) + (1,) * 2 ** (h + 1)
        assert maximum_error(niagara(p)[1][3]) == 2 ** (h + 1) - 1
        assert maximum_error(errors(p, [(1, 2 ** h)])) == 2 ** h
    # Section 7.2
    p = (8, 3, 3, 2)
    assert maximum_error(niagara(p)[1][3]) == 5 and maximum_error(errors(p, [(1, 4)])) == 4
    # Section 7.3: tables with the smallest total deviation and a large maximum error
    for bits, n, s in ((2, 2, 0), (3, 2, 1), (3, 3, 0), (3, 3, 1), (4, 2, 2), (4, 3, 2), (4, 4, 1), (4, 5, 1), (4, 6, 1), (4, 7, 1)):
        r, total = n * 2 ** s, 1 << bits
        p = (total - r,) + (1,) * r
        single = errors(p, [(i, 1) for i in range(1, n)])
        wide = errors(p, [(i, 2 ** s) for i in range(1, n)])
        assert sum(map(abs, single)) == 2 * (r + 1 - n) and maximum_error(single) == r - n + 1
        assert maximum_error(wide) == 2 ** s
        least = min(sum(map(abs, map(sub, p, q))) for q, m in need(bits, r + 1).items() if m <= n)
        assert least == 2 * (r + 1 - n)            # the sorted order is the best one here, too
    # Section 8.2
    assert min(max(b - a for a, b in zip((3, 3, 2), q)) for q, m in need(3, 3).items() if m <= 2) == 1


def main():
    print('Part 1: Niagara for the target (7, 6, 3), as in Table 1')
    for line in table_1():
        print('  %d  %s -> %d   %s   %-12s %d' % line)
    count = sum(real_tables(bits, k) for bits, k in [(1, 2), (2, 2), (2, 4), (3, 3), (3, 8), (4, 3), (4, 5), (4, 16)])
    print('  %d tables written down and looked up, all loads as computed' % count)

    print('Part 2: all sequences with loads between -N and 2N')
    for bits, k in [(1, 2), (2, 2), (3, 2), (4, 2), (5, 2), (1, 3), (2, 3), (3, 3), (4, 3), (5, 3), (2, 4), (3, 4), (4, 4), (2, 5), (3, 5)]:
        total = 1 << bits
        need = rules_needed(bits, k, -total, 2 * total)
        pairs, lost, ratio = compare(bits, k, need, False)
        largest_ratio(bits, k, ratio)
        print('  N = %2d, k = %d: %6d vectors of loads, %4d pairs (p, n), G_n > E_n in %3d of them' % (total, k, len(need), pairs, lost))

    print('Part 3: all sequences without negative loads')
    found = {}

    def need(bits, k):
        if (bits, k) not in found:
            found[bits, k] = rules_needed(bits, k, 0, 1 << bits)
        return found[bits, k]

    for bits, ks in [(1, range(2, 3)), (2, range(2, 5)), (3, range(2, 9)), (4, range(2, 17)), (5, range(2, 8)), (6, range(2, 5))]:
        for k in ks:
            pairs, lost, ratio = compare(bits, k, need(bits, k), True)
            largest_ratio(bits, k, ratio)
            print('  N = %2d, k = %2d: %4d targets, %5d pairs (p, n), G_n > E_n in %4d of them, largest ratio %d/%d' % (1 << bits, k, len(need(bits, k)), pairs, lost, ratio[0], ratio[1]))

    examples(need)
    print('Part 4: the examples of Sections 1, 7 and 8 have the stated numbers')
    print('CONFIRMED')


if __name__ == '__main__':
    main()
