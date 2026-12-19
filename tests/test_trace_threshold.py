"""Independent exact controls for the trace threshold and its scope."""
from fractions import Fraction as Q
import unittest


def prod(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)]
            for row in a]


def gram(x):
    return prod(list(zip(*x)), x)


def norm2(x):
    return sum(v*v for row in x for v in row)


def shift(x, t):
    return [[v+(t if i == j else 0) for j, v in enumerate(row)]
            for i, row in enumerate(x)]


class TraceThreshold(unittest.TestCase):
    def test_integer_cutoff(self):
        exceptions = [(n, k) for n in range(1, 55) for k in range(n+1)
                      if 11*k > n and n > 43*(11*k-n)]
        self.assertEqual(exceptions, [(54, 5)])
        self.assertGreater(Q(9, 2)-Q(23, 10), 43*Q(81, 1600))
        self.assertEqual((Q(9, 40))**2, Q(81, 1600))
        self.assertEqual(4*12, 48)

    def test_margins_and_witness(self):
        lo, hi = Q(10083, 1000), Q(10084, 1000)
        self.assertLess(3*lo**2+60*lo, 910)
        self.assertGreater(3*hi**2+60*hi, 910)
        wl, wh = Q(449, 100), Q(4491, 1000)
        self.assertLess(wl, (lo+Q(91, 3))/9)
        self.assertGreater(wh, (hi+Q(91, 3))/9)
        self.assertGreater(Q(910, 3)-26*hi-8*wh-3, 0)
        self.assertLess(Q(910, 3)-26*lo-8*wl-3, Q(23, 10))
        self.assertGreater(4+12*wl+12*lo+4*wl*lo, 350)
        self.assertGreater(4*(lo-wh**2), -41)
        self.assertGreater(300-80*wh+6*lo, 1)
        vec = [-86]*5+[53]*49
        mean = Q(sum(vec), len(vec))
        self.assertEqual(mean, Q(2167, 54))
        val = sum((x-2*mean)**4 for x in vec)/sum(x**4 for x in vec)
        self.assertEqual(val, Q(75730247446207, 12993489345267))
        self.assertGreater(val, Q(5828322, 1000000))

    def test_nonnormal_input(self):
        # The Hermitian part is diagonal already. The original matrix
        # and its transpose have different Gram matrices.
        x = [[-3, 1, 4], [-1, 5, 2], [-4, -2, -2]]
        g = gram(x)
        self.assertNotEqual(g, gram(list(zip(*x))))
        self.assertEqual(sum(row[i] for i, row in enumerate(x)), 0)
        a, v = Q(127, 40), Q(14143, 10000)
        plus, minus = gram(shift(x, a)), gram(shift(x, -a))
        off = sum(g[i][j]**2 for i in range(3) for j in range(3) if i != j)
        rhs = off
        for i in range(3):
            for j in range(3):
                if i != j:
                    self.assertEqual(plus[i][j], minus[i][j])
            u, h = g[i][i], x[i][i]
            self.assertGreaterEqual(u, h*h)
            rhs += (u+a*a)**2 + 4*a*a*h*h - 4*a*v*h*(u+a*a)
        self.assertEqual(((1+v)*norm2(minus)+(1-v)*norm2(plus))/2, rhs)

    def test_block_support_and_boundary(self):
        # Two different support spaces with two active coordinates in
        # block one, one in block two. The input need not be Hermitian.
        rows, cols = (0, 1, 3), (1, 2, 5)
        y = [[3, 0, 5], [0, 3, 1], [-4, 2, 3]]
        def embed(data):
            x = [[0]*6 for _ in range(6)]
            for i, r in enumerate(rows):
                for j, c in enumerate(cols):
                    x[r][c] = data[i][j]
            return x

        def reflect(x):
            return [[-t if i//3 == j//3 else t for j, t in enumerate(r)]
                    for i, r in enumerate(x)]

        x = embed(y)
        self.assertEqual(reflect(x), embed(shift(y, -6)))
        self.assertEqual(norm2(gram(x)), norm2(gram(y)))
        self.assertEqual(norm2(gram(reflect(x))), norm2(gram(shift(y, -6))))
        # Keep the same trace but break the common scale.
        y[0][0] += 1
        y[1][1] -= 1
        self.assertNotEqual(reflect(embed(y)), embed(shift(y, -6)))


if __name__ == "__main__":
    unittest.main()
