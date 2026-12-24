"""Exact stress tests for the joint run argument. No input data or third-party modules."""
from math import isqrt


def prime(n):
    return n > 1 and all(n % j for j in range(2, isqrt(n) + 1))


def tables(p):
    # Invert (exp(t)-1)/t, cosh(t) and exp(t)+1 separately.
    fac = [1]
    for i in range(1, p):
        fac.append(i * fac[-1] % p)
    exp = [pow(f, -1, p) for f in fac]
    b, s, f, g = [1], [1], [1], [0]
    for m in range(1, p):
        if m <= p - 2:
            b.append(-sum(b[m-i]*exp[i+1] for i in range(1, m+1)) % p)
        s.append(-sum(s[m-i]*exp[i] for i in range(2, m+1, 2)) % p)
        f.append(((exp[m] if m % 2 else 0) -
                  sum(f[m-i]*exp[i] for i in range(2, m+1, 2))) % p)
        g.append((exp[m]-sum(g[m-i]*exp[i] for i in range(1, m+1))) *
                 ((p+1)//2) % p)
    B = [x * fac[j] % p for j, x in enumerate(b)]
    E = [x * fac[j] % p for j, x in enumerate(s)]
    assert f[::2] == s[::2] and not any(g[::2])
    assert all((g[i-1]*fac[i]-2*(pow(2, i, p)-1)*B[i]) % p == 0
               for i in range(2, p-2, 2))
    return B, E, g, f


def rank(mat, p):
    rows = [row[:] for row in mat]
    t = 0
    for j in range(len(rows[0])):
        i = next((i for i in range(t, len(rows)) if rows[i][j]), None)
        if i is None:
            continue
        rows[i], rows[t] = rows[t], rows[i]
        u = pow(rows[t][j], -1, p)
        for i in range(t+1, len(rows)):
            z = rows[i][j] * u % p
            if z:
                rows[i] = [(x-z*y) % p for x, y in zip(rows[i], rows[t])]
        t += 1
    return t


def offsets(h):
    return range(0, 2*(h//2)+1, 2), range(1, 2*((h+1)//2), 2)


def binomial_change(p, B):
    # Check signs directly in the largest square, hence also every smaller one.
    def basis(sign):
        poly = [1]
        for i in range(1, (p-1)//2):
            poly = [((x + sign*(i-1)*y) * pow(i, -1, p)) % p
                    for x, y in zip([0]+poly, poly+[0])]
            yield poly
    entries = 0
    for i, left in enumerate(basis(-1), 1):
        for j, right in enumerate(basis(1), 1):
            actual = sum(u*v*B[a+b] for a,u in enumerate(left) for b,v in enumerate(right))
            assert actual*(i+j)*(i+j+1) % p == (-1)**(i+1) % p
            entries += 1
    return entries


def coords(v, h, euler):
    ds, js = offsets(h)
    if euler:
        return list(range(0, v+ds[-1]+1, 2)) + list(range(-js[-1], v, 2))
    return list(range(0, v, 2))


def layers(p, B, h):
    ds, js = offsets(h)
    count = 0
    for c in range(-ds[-1], js[-1]+2):
        dr = [d for d in ds if d+c >= 0]
        jc = [j for j in js if j+1 >= c]
        r = rank([[B[d+j+1] for j in jc] for d in dr], p)
        assert r == min(len(dr), len(jc))
        count += r
    assert 2*count == h*h + 3*h + 2*(h % 2)
    return ds[-1]+js[-1]+2


def pairing(p, seq, B, v, h, euler):
    ds, js = offsets(h)
    slots = coords(v, h, euler)
    assert len(slots) == (v+h+1 if euler else (v+1)//2)
    assert len(slots)*2 >= h*h + 3*h + 2*(h % 2)
    total = 0
    for d in ds:
        for j in js:
            ell = d+j
            m = v+ell
            def at(i):
                return seq[i] if 0 <= i < len(seq) else 0
            for u in range(ell+2):
                full = sum(pow(x-j, u, p)*seq[x]*seq[m-x] for x in range(m+1)) % p
                factored = sum(pow(i, u, p)*at(i+j)*at(v+d-i) for i in slots) % p
                target = 0 if u <= ell else -2*v*seq[v]*B[ell+1] % p
                assert full == factored == target
                total += 1
    return total


def boundary_stress():
    # Adversarial support test. Every permitted coefficient is occupied.
    # Does not assume a series identity and does not simulate long arithmetic runs.
    cases = negative = 0
    for h in range(1, 30):
        ds, js = offsets(h)
        for euler in (False, True):
            for v0 in (1, 3, 9, 41):
                v = v0 + int(euler)
                allowed = set(coords(v, h, euler))
                def occupied(x):
                    if x % 2:
                        return euler or x <= v
                    return euler and x <= v
                reached = set()
                for d in ds:
                    for j in js:
                        m = v+d+j
                        reached.update(x-j for x in range(m+1)
                                       if occupied(x) and occupied(m-x))
                        cases += 1
                assert allowed == reached
                negative += len([i for i in reached if i < 0])
    return cases, negative


def main():
    blocks = checks = moments = primes = signs = 0
    observed = [0, 0]
    pairs = [[], []]
    for p in range(5, 600):
        if not prime(p):
            continue
        primes += 1
        B, E, g, f = tables(p)
        if p <= 73:
            signs += binomial_change(p, B)
            for h in range(1, (p-3)//2 + 1):
                blocks += layers(p, B, h)
        delta, eta = (next(k for k in range(3, p-1, 2) if seq[p-k])
                      for seq in (B, E))
        t = int(p % 4 == 1)
        assert E[p-1] == 2*(1-t)
        assert (delta+2)**2 <= 4*p+13
        assert (eta+2)**2 <= 8*p+9
        assert (eta+2+2*t)**2 <= 8*p+9+16*t
        # Check the alternating congruence for each even m up to p-1.
        terms = [2*(-1)**j for j in range(p//2)]
        squares = [(2*j+1)**2 % p for j in range(p//2)]
        for m in range(2, p, 2):
            terms = [x*y % p for x, y in zip(terms, squares)]
            assert sum(terms) % p == E[m]
            checks += 1
        for euler, seq in enumerate((g, f)):
            h = 0
            for n in range(2, p, 2):
                j = n-1+euler
                h = 0 if seq[j] else h+1
                if h:
                    observed[euler] += 1
                    v = j-2*h
                    assert seq[v] and v > 0
                    assert (1+euler)*n >= h*h+5*h+2*(h % 2)-2*euler
                    moments += pairing(p, seq, B, v, h, euler)
                    if h >= 2:
                        pairs[euler].append((p, n-2, n))
        if p in (149, 241):
            assert eta == 5 and E[p-1] == 0 and E[p-3] == 0
            print("terminal Euler pair", p, "E_(p-5), E_(p-3), E_(p-1)", E[p-5:p:2])
    print("primes 5..599", primes, "alternating sums", checks)
    print("nonempty runs by endpoint through p-1 (Genocchi, Euler)", observed)
    print("Genocchi pairs", pairs[0], "Euler pairs", pairs[1])
    print("moment comparisons", moments, "diagonal blocks through p=73", blocks)
    print("signed binomial changes through p=73", signs)
    print("support stress (offset pairs, distinct negative slots summed by instance)", boundary_stress())
    print("PASS")


if __name__ == "__main__":
    main()
