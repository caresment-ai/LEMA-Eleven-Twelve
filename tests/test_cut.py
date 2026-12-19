"""Rational controls for the eleven-plus-one criterion."""

import unittest
from fractions import Fraction as Q
from test_one_way import adj, mul, sq, moment, flip


def scale(a, k):
    return [[x*k for x in row] for row in a]


def blocks(a, z, w, b):
    return [r+s for r, s in zip(a, z, strict=True)] + [
        r+s for r, s in zip(w, b, strict=True)]


def energy(a, z, w):
    return sq(mul(adj(a), z))+sq(mul(w, adj(a)))


def passes(d, h, c):
    return h > 0 and h*h > 4*c*d


class Cut(unittest.TestCase):
    def test_strict_boundary(self):
        for d in range(6):
            for h in range(-9, 10):
                for c in range(6):
                    if c == 0:
                        s = Q(d+1, h) if h > 0 else 0
                    else:
                        s = max(Q(0), Q(h, 2*c))
                    self.assertEqual(passes(d, h, c), -d+h*s-c*s*s > 0)
        self.assertFalse(passes(1, 2, 1))
        self.assertFalse(passes(1, -3, 1))

    def test_phase_and_two_corners(self):
        # A nonreal return corner w=(3+4i)/5. For u=(a+ib),
        # Re(conj(u*w)) = (3a-4b)/5. All calculations are rational.
        for r, i in ((1, 0), (0, 1), (-1, 0), (Q(3, 5), Q(-4, 5))):
            self.assertEqual(r*r+i*i, 1)
            real, imag = (3*r-4*i)*Q(1, 5), (4*r+3*i)*Q(1, 5)
            self.assertLessEqual(real, 1)
            self.assertEqual(real == 1, (r, i) == (Q(3, 5), Q(-4, 5)))
            for t in (0, 1, Q(-3, 2)):
                # Direct Gram calculation for [[2,t],[t*u*w,3]].
                m = (4+t*t)**2+(9+t*t)**2+2*t*t*((2+3*real)**2+9*imag**2)
                self.assertEqual(m, 97+(52+24*real)*t*t+2*t**4)

    def test_full_cut(self):
        a = [[(i*7+j*11+3*i*j) % 13-6 for j in range(11)] for i in range(11)]
        z, w = [[i-4] for i in range(11)], [[(3*i)%7-3 for i in range(11)]]
        b, ar = [[-3]], flip(a)
        r = Q(5828322, 1000000)
        d = r*(moment(a)+moment(b))-moment(ar)-moment(b)
        c = (r-1)*(moment(z)+moment(w))
        x, xr = energy(a, z, w), energy(ar, z, w)
        y = energy(b, w, z)
        def loop(v, u):
            return mul(mul(adj(z), v), mul(adj(w), u))[0][0]
        tau = loop(ar, scale(b, -1))-r*loop(a, b)
        self.assertNotEqual(tau, 0)
        for u in (-1, 1):
            h = 2*(xr-r*x-(r-1)*y)+4*u*tau
            for t in (-1, 0, Q(3, 4), 2):
                v = blocks(a, scale(z, t), scale(w, t*u), b)
                diff = moment(flip(v))-r*moment(v)
                self.assertEqual(diff, -d+h*t*t-c*t**4)
                bound = (moment(ar)-r*moment(a)+(Q(9, 4)*xr-Q(3, 2)*r*x)*t*t
                         -(r-5)*moment(b)-(r-Q(11, 2))*(moment(z)+moment(w))*t**4)
                self.assertLessEqual(diff, bound)

    def test_favorable_trace_not_sufficient(self):
        # Scalar diagonal sectors interchange by signs on the two sides.
        r = Q(5828322, 1000000)
        self.assertGreater((1-r)*(-2), 0)
        for t in (1, -2, Q(1, 3)):
            x = [[1, t], [t, -2]]
            self.assertEqual(moment(x), moment(flip(x)))
            self.assertLess(moment(flip(x))-r*moment(x), 0)
