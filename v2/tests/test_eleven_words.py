"""Exact coefficient checks for the block theorem in eleven-twelve.tex.

Standard library only. Words do not commute. The scalar a satisfies
3*a^4+60*a^2=910. These checks do not prove matrix positivity, the
existence of a contraction, or the passage to the operator norm.
"""
from collections import defaultdict
from fractions import Fraction as Q
import unittest


def reduce_a(terms):
    out = defaultdict(Q)
    todo = list(terms)
    while todo:
        n, w, c = todo.pop()
        if n >= 4:
            todo.extend(((n-4, w, Q(910, 3)*c), (n-2, w, -20*c)))
        else:
            out[n, w] += c
    return {k: v for k, v in out.items() if v}


def coerce(p):
    return p if isinstance(p, Poly) else Poly([(0, "", Q(p))])


class Poly:
    def __init__(self, terms):
        self.d = reduce_a(terms)

    def terms(self):
        for (n, w), c in self.d.items():
            yield n, w, c

    def __add__(self, other):
        return Poly([*self.terms(), *coerce(other).terms()])

    __radd__ = __add__

    def __neg__(self):
        return Poly((i, w, -c) for i, w, c in self.terms())

    def __sub__(self, other):
        return self + (-coerce(other))

    def __rsub__(self, other):
        return coerce(other) + (-self)

    def __mul__(self, other):
        return Poly((i+j, w+z, c*d) for i, w, c in self.terms()
                    for j, z, d in coerce(other).terms())

    __rmul__ = __mul__

    def __pow__(self, n):
        if not isinstance(n, int) or n < 0:
            raise ValueError(n)
        ans = coerce(1)
        for _ in range(n):
            ans = ans*self
        return ans

    def star(self):
        # A, Y, D, K, H are Hermitian. B/b and V/v are adjoint pairs.
        table = str.maketrans("BbVv", "bBvV")
        return Poly((i, w[::-1].translate(table), c) for i, w, c in self.terms())


def letter(w):
    return Poly([(0, w, 1)])


def rotate(w):
    return min(w[i:]+w[:i] for i in range(len(w))) if w else ""


def tr(x):
    # A has zero diagonal blocks, D=E(A^2), Y is block diagonal.
    # No cyclic permutation is used until a trace is actually taken.
    def terms():
        for i, w, c in x.terms():
            if not set(w) <= set("AYD"):
                raise ValueError(w)
            if w.count("A") == 1:
                continue
            w = rotate(w)
            if w == "AAD":
                w = "DD"
            if w == "DYY":
                w = "AAYY"
            yield i, w, c
    return Poly(terms())


def sq(x):
    return tr(x.star()*x)


class Check(unittest.TestCase):
    def equal(self, p, q):
        self.assertEqual((p-q).d, {})

    def test_one_sided_expansion(self):
        H, K, B, V = map(letter, "HKBV")
        F, G = H*B-B*K, B.star()*B-K*K
        Z, W = H-B*V, B.star()-K*V
        self.equal(B*B.star()-H**2+Z.star()*Z,
                   W.star()*W+V.star()*G*V-F*V-V.star()*F.star())
        self.assertNotEqual((Z.star()*Z-Z*Z.star()).d, {})

    def test_gap_and_absorption(self):
        # O=sqrt(10)*A removes every radical in the word calculation.
        A, Y, D = map(letter, "AYD")
        a = Poly([(1, "", 1)])
        t = Q(1, 10)*a**2
        k, u = (t+3)*Q(1, 2), Q(2, 9)*a
        v, gamma = k*u, 1-k*u**2
        self.equal(gamma, Q(10, 81)*(t**2-1))
        self.equal(v, Q(1, 90)*a*(a**2+30))
        H = Q(1, 11)*(Y+10*A)
        diag = Q(1, 121)*(Y**2+100*D)
        L = 121*sq(diag)-11*sq(H**2)
        Z = sq(10*D-Y**2)
        U = sq(10*A**2-10*D-Q(9, 2)*(Y*A+A*Y))
        J = 10*sq(Y*A-A*Y)
        delta = 910*sq(D)-100*sq(A**2)
        self.equal(11*sq(H**2-H*Y), Q(100, 1331)*(Z+U+Q(121, 40)*J))
        self.equal(sq(11*diag-Y**2), Q(100, 121)*Z)
        self.equal(1331*L, Q(1100, 9)*delta+10*Z+Q(200, 9)*U+55*J)
        before = 100*tr((A-Q(1, 10)*a*Y)**4)
        after = 100*tr((A+Q(1, 10)*a*Y)**4)
        self.equal(Q(1, 2)*((1+v)*before+(1-v)*after),
                   t**2*Z+(k-1)*t*J+k*u**2*U-gamma*delta)
        self.assertTrue((tr(A*Y*A*Y)-tr(A*A*Y*Y)).d)
        self.assertTrue((1331*L-Q(1100, 9)*delta-10*Z-Q(200, 9)*U-54*J).d)

    def test_singular_noncommuting_contraction(self):
        # Four target coordinates, three source coordinates. The last
        # source coordinate is in the joint kernel. K and G do not commute.
        from itertools import combinations

        def adj(A):
            return tuple(zip(*A))

        def mul(A, B):
            self.assertEqual(len(A[0]), len(B))
            return tuple(tuple(sum(Q(a)*b for a, b in zip(row, col))
                               for col in adj(B)) for row in A)

        def add(*terms):
            return tuple(tuple(sum(col) for col in zip(*rows)) for rows in zip(*terms))

        def scale(c, A):
            return tuple(tuple(c*x for x in row) for row in A)

        def sub(A, B):
            return add(A, scale(-1, B))

        def diag(*d):
            return tuple(tuple(x*int(i == j) for j in range(len(d))) for i, x in enumerate(d))

        def gram(A):
            return mul(adj(A), A)

        def normsq(A):
            return sum(x*x for row in A for x in row)

        def det(A):
            if not A:
                return Q(1)
            return sum((-1)**j*x*det(tuple(r[:j]+r[j+1:] for r in A[1:]))
                       for j, x in enumerate(A[0]))

        def positive(A):
            self.assertEqual(A, adj(A))
            for k in range(1, len(A)+1):
                for indices in combinations(range(len(A)), k):
                    minor = tuple(tuple(A[i][j] for i in indices) for j in indices)
                    self.assertGreaterEqual(det(minor), 0)

        B = ((2, 1, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0))
        K = diag(3, 0, 0)
        G = sub(gram(B), gram(K))
        self.assertNotEqual(mul(K, G), mul(G, K))
        Gp = scale(Q(2, 5), ((1, 2, 0), (2, 4, 0), (0, 0, 0)))
        Gn = sub(Gp, G)
        positive(Gp)
        positive(Gn)
        self.assertEqual(mul(Gp, Gn), diag(0, 0, 0))
        # Rational factor C with CC*=G_+ in place of its symmetric square root.
        C = scale(Q(1, 5), ((1, 3, 0), (2, 6, 0), (0, 0, 0)))
        self.assertEqual(mul(C, adj(C)), Gp)
        M = add(gram(K), Gp)
        self.assertEqual(det(M), 0)
        D = scale(Q(5, 72), ((Q(8, 5), Q(-4, 5), 0),
                             (Q(-4, 5), Q(47, 5), 0), (0, 0, 0)))
        self.assertEqual(mul(M, D), diag(1, 1, 0))
        V = mul(K, mul(D, adj(B)))
        W = mul(adj(C), mul(D, adj(B)))
        self.assertEqual(add(mul(K, V), mul(C, W)), adj(B))
        I = diag(1, 1, 1, 1)
        positive(sub(I, add(gram(V), gram(W))))
        self.assertEqual(normsq(gram(C)), normsq(Gp))
        for H in (diag(0, 0, 0, 0), diag(3, 1, -1, 2),
                  ((0, 1, 0, 0), (1, 2, 0, 0), (0, 0, 2, -1), (0, 0, -1, 1))):
            S = sub(mul(B, adj(B)), gram(H))
            F = sub(mul(H, B), mul(B, K))
            upper = sub(add(mul(adj(V), mul(G, V)), gram(mul(C, W))),
                        add(mul(F, V), adj(mul(F, V))))
            self.assertEqual(sub(upper, S), gram(sub(H, mul(B, V))))
            positive(sub(upper, S))
            # Test the trace bound on two positive matrices without rounding.
            for Y in (I, gram(((1, 2, 3, 0), (0, -1, 2, 3)))):
                lhs = sum(x*y for a, b in zip(S, Y) for x, y in zip(a, b))
                a = normsq(Y)*2*normsq(G)
                b = normsq(Y)*4*normsq(F)
                self.assertTrue(lhs <= 0 or lhs**2 <= a+b or
                                (lhs**2-a-b)**2 <= 4*a*b)

    def test_rational_margins(self):
        lo, hi = Q(10083, 10000), Q(10084, 10000)
        q = lambda t: 30*t*t+60*t-91
        self.assertLess(q(lo), 0)
        self.assertGreater(q(hi), 0)
        self.assertLess(Q(10, 81)*(hi**2-1), Q(21, 10000))
        self.assertGreater(1-446*Q(21, 10000), 0)
        f = Q(1200, 1331)
        self.assertLess(max(Q(300, 121)+f, f, f*Q(121, 40)), Q(17, 5))
        self.assertLess(Q(9*1331, 1100)*12*Q(17, 5), 445)


if __name__ == "__main__":
    unittest.main(verbosity=2)
