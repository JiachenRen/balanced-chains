"""Two-sided balanced chains. Exact checks, standard library, Python 3.9+."""
from collections import Counter
from fractions import Fraction as F
from itertools import product, permutations
from math import prod


def nodes(d):
    m = 3
    while m < d:
        m *= 2
    def visit(lo, n, side):
        if n <= 3 or lo >= d or lo+n <= 0:
            return
        c = lo + n//2
        if 0 < c < d:
            yield (n, side, c, max(lo, 0), min(lo+n, d))
        yield from visit(lo, n//2, side)
        yield from visit(c, n//2, side)
    yield from visit(0, m, 0)
    yield from visit(-m//3, 2*m, 1)


def crops():
    # Removing an earlier opposite cut can only enlarge an intersection.
    checked = [0, 0]
    high = [F(0), F(0)]
    for d in range(1, 385):
        done = [{0, d}, {0, d}]
        for n, side, t, l, h in sorted(nodes(d), key=lambda x: (-x[0], x[1])):
            assert t not in done[side] | done[1-side]
            assert l in done[side] and h in done[side]
            other = done[1-side]
            a, b = t-l, h-t
            r, s = t-max(l, max(x for x in other if x<t)), min(h, min(x for x in other if x>t))-t
            H = n//2
            assert max(a, b) <= H
            assert any(x >= min(c, H//3) and y >= min(e, H if side==0 else 2*H//3)
                       for x, y, c, e in [(r, s, a, b), (s, r, b, a)])
            ratio = F((a+1)*(b+1)*(r+s+1), (a+b+1)*(r+1)*(s+1))
            assert ratio <= (F(9, 4) if side else 2)
            high[side] = max(high[side], ratio)
            checked[side] += 1
            done[side].add(t)
    print("Cropped splits", *checked, "max ratios", *high)


def parts(d, labels, value):
    ends = [0] + [i+1 for i,x in enumerate(labels) if x==value] + [d]
    return [tuple(range(i,j)) for i,j in zip(ends,ends[1:])]


def shuffles(p):
    for w in product(*(permutations(block) for block in p)):
        yield sum(w, ())


def cycles(g):
    seen = set()
    ans = [1]
    for t in range(len(g)):
        if t in seen:
            continue
        j, k = t, 0
        while j not in seen:
            seen.add(j)
            k += 1
            j = g[j]
        assert j==t
        old = ans
        ans = old + [0]*k
        for i, a in enumerate(old):
            ans[i+k] += a
    return ans


def ratio(p, q):
    return F(prod(len(a)+1 for a in p+q),
             prod(1+len(set(a)&set(b)) for a in p for b in q))


def products():
    cases = pairs = hist = 0
    for d in range(1, 7):
        for cuts in product(range(3), repeat=d-1):
            p, q = [parts(d, cuts, j) for j in (1, 2)]
            total = [0]*(d+1)
            n = 0
            for u,v in product(shuffles(p), shuffles(q)):
                comp = tuple(u[j] for j in v)
                words = cycles(comp)
                double = cycles(tuple(d+j for j in u)+v)
                assert double[::2] == words and not any(double[1::2])
                for h,x in enumerate(words):
                    total[h] += x
                n += 1
            assert sum(total) == n*ratio(p,q)
            assert (max(map(len,p+q))+1)*max(total) <= sum(total)
            cases += 1
            pairs += n
            hist += d+1
    print("Disjoint-boundary pairs", cases, "shuffle pairs", pairs, "histograms", hist)
    # An aligned cut creates a component. The second local cost exceeds 9/4.
    p = [tuple(range(4)),tuple(range(4,8))]
    assert ratio(p,p) / ratio(p,[tuple(range(8))]) == F(25,9) > F(9,4)


def complete():
    # Four slots, two independent root options per side. One split per
    # tree. The rare singleton lies last on the left, first on the right.
    # Relabeling leaves two classes of stores per side, with weights 1 and 3.
    def plans(case, left):
        for t in (0,case):
            for rest in permutations(sorted(set(range(4))-{t})):
                yield rest+(t,) if left else (t,)+rest
    def inverse(w):
        return tuple(w.index(i) for i in range(4))
    def mul(g,h):
        return tuple(g[i] for i in h)
    def images(g,w):
        return tuple(w[t] for t in g)
    def words(h):
        return [w for w in product(range(2),repeat=4) if sum(w)==h]
    totals = [F(0)]*5
    for a,b in product(range(2),repeat=2):
        seq = list(product(plans(a,True),plans(b,False)))
        gs = Counter(mul(r,inverse(l)) for l,r in seq)
        rel = Counter()
        for i,r in gs.items():
            for j,s in gs.items():
                rel[mul(inverse(i),j)] += r*s
        for h in range(5):
            ws = words(h)
            scores = [sum(images(l,x)==images(r,y) for l,r in seq) for x,y in product(ws,repeat=2)]
            count = sum(n*cycles(g)[h] for g,n in rel.items())
            assert sum(scores)==len(seq)*len(ws) and sum(z*z for z in scores)==count
            totals[h] += F(count*3**(a+b), 16*len(seq)**2)
    # A different enumeration uses the comparison partitions only.
    law = [F(0)]*5
    actual = [F(0)]*5
    for a,b in product(range(2),repeat=2):
        p=parts(4,[0,0,a],1)
        q=parts(4,[b,0,0],1)
        pairs=list(product(shuffles(p),shuffles(q)))
        for h in range(5):
            cond = F(sum(cycles(mul(u,v))[h] for u,v in pairs), len(pairs))
            law[h] += cond/4
            actual[h] += cond * F((1 if a else 6)*(1 if b else 7), 56)
    assert law==totals
    print("Four-slot fixed-word means (2,2)", *law)
    assert actual == [1]+[F(505,504)]*3+[1]
    print("Four-slot fixed-word means (7,8)", *actual)


def recurrences():
    for b,c,u,v in ((7, F(2), F(3,2),6),(8,F(9,4),F(14,9),7)):
        f=g=F(1)
        for _ in range(12):
            f,g=(b-1+c*f*f)/b,(b-1+2*c*f*g)/b
            assert f<=u and g<=v
        assert b-1+c*u*u==b*u and b-1+c*2*u*v==b*v
    print("Exact split recurrences through depth 12")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    crops()
    products()
    complete()
    recurrences()
