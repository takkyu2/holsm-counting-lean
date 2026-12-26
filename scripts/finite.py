"""Exact finite stress tests, independent of the Lean proof.

Only Python's standard library is required. All comparisons are rational
or integral. The small models below do not test a thermodynamic limit.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import ceil, floor, lcm

if not __debug__:
    raise RuntimeError("enable assertions")


def orbit():
    # A diagonal hard-core gas. A translation orbit is the regular
    # representation of G/Stab, with one copy of each allowed character.
    configs = orbits = plateaux = comparisons = 0
    for a, b, tilt in [(3, 3, 0), (4, 3, 0), (10, 1, 3), (17, 1, 4)]:
        # The tilted periods (n,1),(-1,n) give x - n*y mod (n^2+1).
        v = a * b
        assert tilt == 0 or (a == tilt**2 + 1 and b == 1)
        den = lcm(a, b)
        sites = list(product(range(a), range(b)))
        def add(x, y):
            return ((x[0] + y[0]) % a, (x[1] + y[1]) % b)
        def scale(n, x):
            return (n*x[0] % a, n*x[1] % b)
        def annihilates(k, x):
            return (k[0]*x[0]*(den//a) + k[1]*x[1]*(den//b)) % den == 0
        moves = {x: [sites.index(add(y, x)) for y in sites] for x in sites}
        def shift(s, x):
            return sum(((s >> j) & 1) << i for i, j in enumerate(moves[x]))
        def energy(s):
            return 2*(s & shift(s, (1, 0))).bit_count() + (s & shift(s, (-tilt % a, 1 % b))).bit_count()
        seen = set()
        counts = defaultdict(lambda: dict.fromkeys(sites, 0))
        for s in range(1 << v):
            if s in seen:
                continue
            config = {x: shift(s, x) for x in sites}
            stabilizer = [x for x in sites if config[x] == s]
            o = set(config.values())
            seen.update(o)
            n, e = s.bit_count(), energy(s)
            assert len(o) * len(stabilizer) == v
            assert all((u.bit_count(), energy(u)) == (n, e) for u in o)
            allowed = [k for k in sites if all(annihilates(k, x) for x in stabilizer)]
            assert len(allowed) == len(o)
            for k in allowed:
                counts[n, e][k] += 1
            orbits += 1
        assert len(seen) == sum(sum(row.values()) for row in counts.values()) == 1 << v
        configs += len(seen)
        for n in range(v + 1):
            below = dict.fromkeys(sites, 0)
            for e in sorted(z for q, z in counts if q == n):
                row = counts[n, e]
                subgroup = {scale(n, p) for p in sites}
                for k in sites:
                    below[k] += row[k]
                for table in (row, below):
                    assert sum(table.values()) % len(subgroup) == 0
                    for k, p in product(sites, repeat=2):
                        assert table[k] == table[add(k, scale(n, p))]
                        comparisons += 1
                plateaux += 1
    print(f"charge and momentum: configurations={configs} orbits={orbits} cuts={plateaux} equalities={comparisons}")


def ward():
    # Energy basis on one two-site dimer in the N=1 sector.
    # Y = -i*d*n, J = [H,Y] = -i*G, and star(Y) = i*d*n.
    def comm(a, b):
        return [[sum(a[i][k]*b[k][j] - b[i][k]*a[k][j] for k in range(2))
                 for j in range(2)] for i in range(2)]
    cases = 0
    for t, d, e, r, cells in product((Q(1), Q(-2, 3), Q(2, 7)), (Q(-3, 5), Q(7, 4)),
                                    (Q(1, 31), Q(1), Q(12)), (Q(1, 71), Q(1), Q(41, 5)), (1, 8, 25)):
        # n projects onto the normalized vector (1,t).
        n = [[t**(i+j)/(1+t*t) for j in range(2)] for i in range(2)]
        h = [[0, 0], [0, e]]
        p = [[d*x for x in row] for row in n]
        g = comm(h, p)
        stress = comm(p, g)[0][0]
        assert stress == 2*e*d**2*n[0][1]**2
        def kernel(z):
            return z/(1+z*z)
        filt = [[g[i][j]*kernel((i-j)*e/r) for j in range(2)] for i in range(2)]
        # Cross-cell commutators vanish. The two factors of -i give a minus.
        local_corr = -r*comm(g, filt)[0][0]
        response = (cells*stress - cells*local_corr/r**2)/cells
        assert response == stress*r**2/(e**2 + r**2)
        assert local_corr == 2*e*abs(g[1][0])**2/(1+(e/r)**2)
        cases += 1
    print(f"uniform contact, commutator, both signs and cell normalization: rational cases={cases}")


def shell():
    # Maximal allowed pair step, a small step, and mixed paths.
    paths = offsets = 0
    for E, delta, b in product([Q(1, 23), Q(5), Q(117)], [Q(2, 5), Q(1, 23), Q(1, 101)],
                               [Q(1, 2), Q(21, 4), Q(37)]):
        m, hi, lo = floor(max(b, 1/delta)) + 1, Q(7), Q(1, 2)
        r = E/((m+1)*8*hi)
        assert m >= b and E + 2*hi*r < (1+delta)*E
        for residue in range(-301, 302):
            q, rem = divmod(residue, m+1)
            parts = [q]*(m+1-rem) + [q+1]*rem
            assert sum(parts) == residue and max(parts)-min(parts) <= 1
            offsets += 1
        for start, seq in product([0, E/2], [[lo], [hi], [lo, hi], [Q(13, 7), hi, lo]]):
            x = start
            steps = 0
            while x <= E:
                x += 2*r*seq[steps % len(seq)]
                steps += 1
            assert steps > m+1 and (1-delta)*E < x < (1+delta)*E
            paths += 1
    print(f"strict shell crossings={paths} exact momentum decompositions={offsets}")


def density():
    trials = 0
    for a, b, J, R, S, r in product([Q(1), Q(3, 7)], [Q(2), Q(7, 3)],
                                    [Q(1), Q(9)], [Q(1), Q(3)], [Q(5, 8), Q(4)],
                                    [Q(1), Q(2, 5), Q(1, 127)]):
        k = floor(2*b/a) + 1
        kappa = S/(4*k*R)
        D = max(2/kappa, 8*J/(kappa*b))
        for L in [ceil(D/r**4), 1 + ceil(D/r**4), 3*ceil(D/r**4)]:
            V = L**2
            m = floor(kappa*V*r**3)
            n = k*m
            assert 0 < m <= n and D <= L*r**4
            assert 4*J*L + m*b*r < n*a*r and 4*n*R/r**2 <= S*V*r
            assert m >= kappa*V*r**3/2
            assert kappa*a*V*r**4/2 <= m*a*r <= 4*J*L+m*b*r <= 2*kappa*b*V*r**4
            s, upper = kappa/2, 2*kappa*b
            y = s/(2*upper)
            T = r/y
            assert T*s*r**3 - upper*r**4 == s/2*y**3*T**4 > 0
            trials += 1
    print(f"boundary threshold, insertions, entropy and pressure rescaling: exact cases={trials}")


if __name__ == "__main__":
    orbit()
    ward()
    shell()
    density()
