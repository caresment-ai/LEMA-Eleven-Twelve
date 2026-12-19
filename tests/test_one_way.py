"""Exact real examples for the two complex fourth-moment estimates."""

from fractions import Fraction as Q
import unittest


def adj(x):
    return list(map(list, zip(*x)))


def mul(x, y):
    return [[sum(a*b for a, b in zip(row, col, strict=True))
             for col in zip(*y)] for row in x]


def sq(x):
    return sum(a*a for row in x for a in row)


def moment(x):
    return sq(mul(adj(x), x))


def flip(x):
    return [[-a if i == j else a for j, a in enumerate(row)]
            for i, row in enumerate(x)]


def center(x):
    twice = Q(2, len(x))*sum(x[i][i] for i in range(len(x)))
    return [[a-twice if i == j else a for j, a in enumerate(row)]
            for i, row in enumerate(x)]


def triangular(a, z, b):
    return [r+s for r, s in zip(a, z, strict=True)] + [[0]*len(a)+r for r in b]


def charge(a, c):
    cross = mul(c, mul(adj(a), a))
    return moment(a)+2*sum(row[i] for i, row in enumerate(cross))+Q(1, 4)*sq(c)


def split(a, z, b):
    return charge(adj(a), mul(z, adj(z)))+charge(b, mul(adj(z), z))+Q(1, 2)*moment(z)


class Coupling(unittest.TestCase):
    def test_rectangular(self):
        # The positive root a is below t. The ratio decreases on this interval
        # of interest (a > 3, so a*(a*a+30) > 90).
        t = Q(16, 5)
        self.assertTrue(3*3**4+60*3**2 < 910 < 3*t**4+60*t**2)
        d = t*(t*t+30)
        lower = (d+90)/(d-90)
        z = [[2, 0, -3], [1, 5, 6]]
        for k in (-1, 0, 3):
            a = [[1, -2], [4, k]]
            b = [[1, 0, -2], [0, -1, 5], [2, 1, k]]
            x = triangular(a, z, b)
            y = triangular(center(a), z, center(b))
            self.assertEqual(moment(x), split(a, z, b))
            self.assertEqual(moment(y), split(center(a), z, center(b)))
            self.assertGreater(moment(x), Q(1, 2)*moment(z))
            self.assertLess(moment(y)+(lower-1)*moment(z)/2, lower*moment(x))

    def test_genuine_mixing(self):
        a = [[1 if i == j else i-j for j in range(6)] for i in range(6)]
        b = [[-2 if i == j else j+1 for j in range(6)] for i in range(6)]
        z = [[i+j-3 for j in range(6)] for i in range(6)]
        x = triangular(a, z, b)
        self.assertEqual(flip(x), triangular(center(a), z, center(b)))
        self.assertNotEqual(x[0][0]**2*x[0][6], x[0][6]*x[6][6]**2)
        self.assertEqual(moment(x), split(a, z, b))
        self.assertLess(2*moment(flip(x))+4*moment(z), 10*moment(x))
        # The reverse corner contributes additional terms.
        self.assertNotEqual(moment([[1, 3], [4, 2]]), split([[1]], [[3]], [[2]]))

    def test_kernel_and_signs(self):
        d = [0, 1, -2, 3, 0, -1, 2, -3, 0, 1, -2, 3]
        x = [[di if i == j else (i-2*j if di**2 == dj**2 else 0)
              for j, dj in enumerate(d)] for i, di in enumerate(d)]
        groups = [[i for i, di in enumerate(d) if di**2 == t] for t in (0, 1, 4, 9)]
        for y in (x, flip(x)):
            parts = [[[row[i] for i in g] for row in y] for g in groups]
            self.assertEqual(moment(y), sum(map(moment, parts)))
            self.assertGreater(moment(parts[0]), 0)
        self.assertLess(moment(flip(x)), 5*moment(x))

    def test_cross_term_can_grow(self):
        a = [[1, -1], [-1, 1]]
        z = [[1], [1]]
        self.assertEqual(sq(mul(adj(a), z)), 0)
        self.assertEqual(sq(mul(adj(center(a)), z)), 8)

    def test_two_directions(self):
        def half(a, w):
            gram = mul(adj(w), w)
            return charge(a, [[2*x for x in row] for row in gram])/2

        def check(a, z, w, b):
            x = [r+s for r, s in zip(a, z, strict=True)] + [
                r+s for r, s in zip(w, b, strict=True)]
            t = mul(mul(adj(z), a), mul(adj(w), b))
            cycle = sum(row[i] for i, row in enumerate(t))
            even = half(a, w)+half(adj(a), adj(z))+half(b, z)+half(adj(b), adj(w))
            self.assertEqual(moment(x)-4*cycle, even)
            return moment(x), cycle, even

        a, b = [[2, -3], [5, 1]], [[0, 2, 1], [1, 1, 7], [5, -2, 3]]
        z = [[2, 3, 5], [-2, 1, 4]]
        values = []
        for sign in (-1, 1):
            w = [[sign, 0], [sign, -sign], [0, 2*sign]]
            before = check(a, z, w, b)
            after = check(center(a), z, w, center(b))
            self.assertLess(after[2], 5*before[2])
            values.append((before, after))
        for x, y in zip(*values, strict=True):
            self.assertEqual(x[1], -y[1])
            self.assertNotEqual(x[1], 0)
            self.assertEqual(x[2], y[2])
            self.assertEqual(x[0]+y[0], 2*x[2])
