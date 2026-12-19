"""Independent exact controls for the two private reflection manuscripts."""
from fractions import Fraction as Q
from math import isqrt
import unittest


def product(a, b):
    cols = list(zip(*b))
    return [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in a]


def gram_square(a):
    assert a == [list(row) for row in zip(*a)]
    return sum(x*x for row in product(a, a) for x in row)


def law(p, x, y):
    return p*x**4+(1-p)*y**4


def lifted():
    # Integral representation of E_i at the second step, scaled by 132.
    z = [[12*int(i == j)-1 for j in range(12)] for i in range(12)]
    return [[[11*z[a][b]-z[a][i]*z[i][b] for b in range(12)]
             for a in range(12)] for i in range(12)]


def root_bounds(n):
    k = 10**120
    l = isqrt(n*k*k)
    return Q(l, k), Q(l+1, k)


class TestReflectionPapers(unittest.TestCase):
    def test_eleven_norm_interval(self):
        # The quartic is strictly increasing on the positive half-line.
        def poly(a):
            return 3*a**4 + 60*a**2 - 910

        lo, hi = Q(3), Q(4)
        for _ in range(90):
            mid = (lo + hi)/2
            if poly(mid) < 0:
                lo = mid
            else:
                hi = mid
        self.assertLess(poly(lo), 0)
        self.assertGreater(poly(hi), 0)
        # R = 1 + 180/(a*(a*a+30)-90) decreases on this interval.
        def ratio(a):
            t = a*(a*a+30)
            self.assertGreater(t, 90)
            return (t+90)/(t-90)

        self.assertLess(Q("1.5537669193")**4, ratio(hi))
        self.assertLess(ratio(lo), Q("1.5537669194")**4)
        # Independently enclose the quotient using both spectral multiplicities.
        qlo = ((10+lo)**4+10*(lo-1)**4)/((10-lo)**4+10*(hi+1)**4)
        qhi = ((10+hi)**4+10*(hi-1)**4)/((10-hi)**4+10*(lo+1)**4)
        self.assertLess(qlo, ratio(lo))
        self.assertGreater(qhi, ratio(hi))

    def test_level_five_separation(self):
        # On the sum-zero space in R^6 take the basis e_a - e_6 (a=1,...,5).
        # The metric in this basis is G=I+J. Work with 5 E_i throughout.
        ix = range(5)
        ids = range(12)
        G = [[1+int(a == b) for b in ix] for a in ix]
        E = [[[5*int(a == b) - (6*int(a == i)-1)*(int(i == b)-int(i == 5))
               for b in ix] for a in ix] for i in ids]
        for i, e in enumerate(E):
            ge = product(G, e)
            self.assertEqual(ge, [list(r) for r in zip(*ge)])
            self.assertEqual(product(e, e), [[5*x for x in row] for row in e])
            self.assertEqual(sum(e[a][a] for a in ix), 20 if i < 6 else 25)
        self.assertEqual([[sum(e[a][b] for e in E) for b in ix] for a in ix],
                         [[54*int(a == b) for b in ix] for a in ix])

        # The blocks of 270 P are products of the scaled projections.
        pq = [[product(e, f) for f in E] for e in E]
        X = [[(53*54*E[i][a][b] if i == j else 0) - 139*pq[i][j][a][b]
              for j in ids for b in ix] for i in ids for a in ix]
        self.assertEqual((len(X), len(X[0])), (60, 60))
        Y = [[-x if i//5 == j//5 else x for j, x in enumerate(row)]
             for i, row in enumerate(X)]

        def fourth(z):
            # Self-adjoint in the G metric. Use trace(z^4), invariant
            # under change of basis, instead of an ordinary transpose.
            square = product(z, z)
            return sum(x*y for row, col in zip(square, zip(*square))
                       for x, y in zip(row, col))

        self.assertEqual(fourth(X), 270**4*(5*86**4+49*53**4))
        value = Q(fourth(Y), fourth(X))
        self.assertEqual(value, Q(75730247446207, 12993489345267))
        # Last-block cut. The common corner scale t enters only via s=t^2.
        # The metric is block diagonal, so both scaled inputs stay self-adjoint.
        def curve(mat):
            def at(t):
                return fourth([[x if (i<55) == (j<55) else t*x
                                for j, x in enumerate(row)] for i, row in enumerate(mat)])
            d, initial, large = at(0), at(1), at(2)
            c = Q(large-4*initial+3*d, 12)
            h = initial-d-c
            self.assertEqual(d+9*h+81*c, at(3))
            return d, h, c

        d, h, c = curve(X)
        dy, hy, cy = curve(Y)
        self.assertEqual(c, cy)
        self.assertGreater(c, 0)
        s = (hy-value*h)/(2*(value-1)*c)
        self.assertGreater(s, 0)
        self.assertNotEqual(s, 1)
        improved = (dy+hy*s+cy*s*s)/(d+h*s+c*s*s)
        self.assertGreater(improved, value)
        self.assertEqual(s, Q(22421046151087, 22407394986025))
        self.assertEqual(improved, Q(678881892386467255588224853, 116479805951137342008328533))
        # Compare with changing both coefficients at fixed rank.
        x, y = -8851, 5454
        mu = Q(5*x+49*y, 54)
        trial = (5*(x-2*mu)**4+49*(y-2*mu)**4)/(5*x**4+49*y**4)
        self.assertEqual(trial, Q(8494092445275876178867, 1457381970072236756367))
        self.assertGreater(trial, improved)
        self.assertGreater(trial, Q("5.828322718206"))
        # The upper endpoint uses an enclosure of sqrt(sqrt(238140)-245).
        lo, hi = Q(15), Q(16)
        for _ in range(90):
            t = (lo+hi)/2
            if (t*t+245)**2 < 238140:
                lo = t
            else:
                hi = t
        self.assertLess((lo*lo+245)**2, 238140)
        self.assertGreater((hi*hi+245)**2, 238140)
        upper = (5*(hi+49)**4+49*(hi-5)**4)/(5*(49-hi)**4+49*(lo+5)**4)
        self.assertLess(upper, Q("5.828322718207"))
        cut = Q(5828322, 1000000)
        self.assertGreater(value, cut)
        a = Q("3.1753992")
        self.assertLess(3*a**4+60*a*a, 910)
        h = a*(a*a+30)
        self.assertGreater(h, 90)
        self.assertLess((h+90)/(h-90), cut)

    def test_eleven_band(self):
        lo, hi, z = Q("1.00831604418"), Q("1.00831604420"), Q("0.99165")
        self.assertLess(30*(lo+1)**2, 121)
        self.assertGreater(30*(hi+1)**2, 121)
        self.assertGreater(20*lo*(lo+3)**2, 81*(z+3))
        self.assertGreater(1-z*z+(1-20*hi*(hi+3)**2/(81*(z+3)))*Q("7.9"),
                           Q("0.0000028"))

    def test_complement(self):
        e = lifted()
        for a in e:
            self.assertEqual(product(a, a), [[132*x for x in row] for row in a])
            self.assertEqual(sum(a[i][i] for i in range(12)), 132*10)
        for i in range(12):
            for j in range(12):
                self.assertEqual(sum(a[i][j] for a in e), 120*(12*int(i == j)-1))

    def test_full_144_by_144(self):
        # Direct, uncompressed 12 by 12 array of 12 by 12 blocks.
        e = lifted()
        x, y = -5, 3
        scale = 120*132**2
        a = [[0]*144 for _ in range(144)]
        for i in range(12):
            for j in range(12):
                gram = product(e[i], e[j])
                for s in range(12):
                    for t in range(12):
                        d = 120*132*e[i][s][t] if i == j else 0
                        a[12*i+s][12*j+t] = y*d+(x-y)*11*gram[s][t]
        b = [[-v if i//12 == j//12 else v for j, v in enumerate(row)]
             for i, row in enumerate(a)]
        p = Q(11, 120)
        mu = p*x+(1-p)*y
        self.assertEqual(gram_square(a), scale**4*120*law(p, x, y))
        self.assertEqual(gram_square(b), scale**4*120*law(p, x-2*mu, y-2*mu))
        self.assertNotEqual(b[1][2], a[1][2])

    def test_rank_arithmetic(self):
        r, d = 1, 1
        for _ in range(100):
            self.assertEqual((12*r)**2-12*(12*r)*d+12*d*d, 12)
            self.assertTrue(9*r < 11*r-d <= 10*r)
            self.assertTrue(Q(1, 12) <= Q(d, 12*r) < Q(1, 10))
            r, d = 11*r-d, 12*r-d

    def test_rate_by_rational_enclosures(self):
        sl, sh = root_bounds(2)
        ul, uh = root_bounds(3)
        xl, xh, yl, yh = 1-sh-uh, 1-sl-ul, 1-sh+ul, 1-sl+uh
        r, d = 1, 1
        for _ in range(21):
            p = Q(d, 12*r)
            ml, mh = p*xl+(1-p)*yl, p*xh+(1-p)*yh
            self.assertTrue(xh < 0 < yl < yh < 2*ml)
            # When both reflected values are negative the fourth power decreases.
            low = law(p, xh-2*ml, yh-2*ml)/law(p, xl, yh)
            high = law(p, xl-2*mh, yl-2*mh)/law(p, xh, yl)
            self.assertTrue(low <= high < 3+2*sl)
            self.assertLess(3+2*sh-low, Q(1, 40*r**4))
            # The last padded level gives the smallest upper bound on this interval.
            self.assertLess(3+2*sh-low, Q(250, (11*r-d-1)**4))
            r, d = 11*r-d, 12*r-d


    def test_constants_in_rank_estimate(self):
        sl, sh, uh = Q(707, 500), Q(283, 200), Q(87, 50)
        self.assertTrue(sl*sl < 2 < sh*sh and 3 < uh*uh)
        z = Q(26, 25)
        self.assertLess(1-sl+5*uh/6, z)
        self.assertLess(40-32*sl, 0)
        self.assertGreater(24*(sl-1)+(40-32*sh)*z, Q(22, 5))
        self.assertLess(z*z+(3*sh-1)*z+3, Q(15, 2))
        self.assertEqual(Q(1, 144)/Q(4, 5)*100, Q(125, 144))
        self.assertLess(192*Q(15, 2)*Q(125, 144)**2/Q(22, 5), 250)

    def test_eleven_complex_orbit(self):
        # Realification of a Gaussian integer matrix. Each imaginary unit
        # acts by a quarter turn on its own two real coordinates.
        def realify(a):
            rot = [((1, 0), (0, 1)), ((0, -1), (1, 0)),
                   ((-1, 0), (0, -1)), ((0, 1), (-1, 0))]
            return [[a[i//2][j//2]*rot[(i//2 + (j//2)**2) % 4][i%2][j%2]
                     for j in range(22)] for i in range(22)]

        def moment(a):
            return sum(v*v for row in product(list(zip(*a)), a) for v in row)

        # A rational approximation in the two-value family, scaled by 1000.
        w = [[-3175 if i == j else 1000 for j in range(11)] for i in range(11)]
        tw = [[-x if i == j else x for j, x in enumerate(row)] for i, row in enumerate(w)]
        a = realify(w)
        b = [[-x if i//2 == j//2 else x for j, x in enumerate(row)]
             for i, row in enumerate(a)]
        self.assertNotEqual(a, [list(row) for row in zip(*a)])
        self.assertEqual(b, realify(tw))
        self.assertEqual(moment(a), 2*((10000-3175)**4 + 10*(1000+3175)**4))
        self.assertEqual(moment(b), 2*((10000+3175)**4 + 10*(3175-1000)**4))

    def test_uniform_gap_constants(self):
        sl, sh = root_bounds(2)
        ul, uh = root_bounds(3)
        vl, vh = root_bounds(6)
        self.assertTrue(Q(1, 10) < 5-2*vh < 5-2*vl < Q(11, 100))
        self.assertTrue(6+2*vh < 11 < Q(10, 3)**2)
        self.assertLess(Q(10, 3)+11, 15)
        self.assertLess(2*Q(10, 3), 7)
        self.assertLess(2*(Q(10, 3)+1), 10)
        self.assertEqual(Q(1, 10)-Q(7, 125), Q(44, 1000))
        self.assertEqual((Q(11, 100)+Q(10, 125))**2, Q(361, 10000))
        self.assertGreater(Q(44, 1000), Q(361, 10000))
        self.assertLess(1+uh-sl, Q(4, 3))
        self.assertLess(2*uh, Q(7, 2))
        self.assertLess(Q(4, 3)*Q(10, 3)+Q(7, 2), 8)
        self.assertGreater(2/(sh-1), Q(9, 2))
        self.assertGreater(Q(162, 4096*1876**2), Q(1, 10**8))

    def test_rectangular_gap_lemma(self):
        # Singular 3 by 2 matrix, with unequal singular vectors and
        # noncommuting spectral bases. No floating point eigensolver.
        def adj(a):
            return [list(row) for row in zip(*a)]

        def sub(a, b):
            self.assertEqual((len(a), len(a[0])), (len(b), len(b[0])))
            return [[x-y for x, y in zip(l, r)] for l, r in zip(a, b)]

        def sq(a):
            return sum(x*x for row in a for x in row)

        def rot(a, b, d):
            self.assertEqual(a*a+b*b, d*d)
            return [[Q(a, d), -Q(b, d)], [Q(b, d), Q(a, d)]]

        def diag(*v):
            return [[x*int(i == j) for j in range(len(v))] for i, x in enumerate(v)]

        def conjugate(u, d):
            return product(product(u, d), adj(u))

        u = [r+[0] for r in rot(3, 4, 5)] + [[0, 0, 1]]
        v = rot(5, 12, 13)
        h, ah = diag(-3, 2, 1), diag(3, 2, 1)
        k, ak = diag(-1, 4), diag(1, 4)
        for t in (0, 1, 5):
            b = product(product(u, [[3, 0], [0, t], [0, 0]]), adj(v))
            c = conjugate(u, diag(3, t, 0))
            ab = conjugate(v, diag(3, t))
            self.assertEqual(product(c, c), product(b, adj(b)))
            self.assertEqual(product(ab, ab), product(adj(b), b))
            self.assertEqual(product(c, b), product(b, ab))
            self.assertNotEqual(product(c, ah), product(ah, c))
            self.assertNotEqual(product(ab, ak), product(ak, ab))
            left = sq(sub(product(ah, c), product(c, c)))
            self.assertEqual(left, sq(sub(product(ah, b), product(b, ab))))
            x = sq(sub(product(h, b), product(b, k)))
            y = sq(sub(product(adj(b), b), product(k, k)))
            self.assertLessEqual(sq(sub(product(ah, b), product(b, ak))), x)
            self.assertLessEqual(sq(product(b, sub(ab, ak))), y)
            self.assertTrue(left <= x+y or (left-x-y)**2 <= 4*x*y)

    def test_explicit_separation_at_level_99(self):
        r, d = 1, 1
        for _ in range(2):
            r, d = 11*r-d, 12*r-d
        self.assertEqual((r, d), (99, 109))
        p, x, y = Q(d, 12*r), -614, 377
        mu = p*x + (1-p)*y
        ratio = law(p, x-2*mu, y-2*mu)/law(p, x, y)
        self.assertEqual(ratio, Q(234790661588103143573, 40283708896980668988))
        cut = Q(582842712, 10**8)
        sl, sh = root_bounds(2)
        self.assertTrue(3+2*sh-Q(1, 10**8) < cut < ratio < 3+2*sl)
