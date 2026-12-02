"""Exact four-mirror example with no direct escape, an eight-bounce periodic
orbit aimed at the apex, and a one-bounce escaping ray from the same source.

Run with python3 CapPeriodicExample.py (without -O, to enable assertions).
All coordinates and intersection parameters are in Q(sqrt(3)). Adjacent
mirrors never touch, even if their endpoints are included. Reflection takes
place only at a transverse positive-time hit on an open segment.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import total_ordering
from itertools import combinations


@total_ordering
@dataclass(frozen=True)
class Q3:
    """a + b*sqrt(3), with rational a,b."""
    a: F = F(0)
    b: F = F(0)

    def __post_init__(self):
        object.__setattr__(self, 'a', F(self.a))
        object.__setattr__(self, 'b', F(self.b))

    def __add__(self, y):
        y = q(y)
        return Q3(self.a + y.a, self.b + y.b)

    __radd__ = __add__

    def __neg__(self):
        return Q3(-self.a, -self.b)

    def __sub__(self, y):
        return self + (-q(y))

    def __rsub__(self, x):
        return q(x) + (-self)

    def __mul__(self, y):
        y = q(y)
        return Q3(self.a*y.a + 3*self.b*y.b, self.a*y.b + self.b*y.a)

    __rmul__ = __mul__

    def __truediv__(self, y):
        y = q(y)
        norm = y.a*y.a - 3*y.b*y.b
        return self * Q3(y.a/norm, -y.b/norm)

    def __rtruediv__(self, x):
        return q(x) / self

    def __eq__(self, y):
        y = q(y)
        return self.a == y.a and self.b == y.b

    def __lt__(self, y):
        d = self - y
        if d.a*d.a > 3*d.b*d.b:
            return d.a < 0
        return d.b < 0

    def __str__(self):
        return str(self.a) if not self.b else f'({self.a}+({self.b})sqrt(3))'


def q(x):
    return x if isinstance(x, Q3) else Q3(F(x))


def pt(x, y): return q(x), q(y)
def add(p, v): return p[0]+v[0], p[1]+v[1]
def sub(p, z): return p[0]-z[0], p[1]-z[1]
def scale(a, v): return a*v[0], a*v[1]
def cross(u, v): return u[0]*v[1] - u[1]*v[0]
def dot(u, v): return u[0]*v[0] + u[1]*v[1]


def line_intersection(p, u, a, w):
    """(t,s) solving p+t*u = a+s*w, or None for parallel directions."""
    d = cross(u, w)
    if d == 0:
        return None
    gap = sub(a, p)
    return cross(gap, w)/d, cross(gap, u)/d


def disjoint(seg1, seg2):
    a, b = seg1
    c, d = seg2
    u, v = sub(b, a), sub(d, c)
    pair = line_intersection(a, u, c, v)
    if pair is None:
        if cross(sub(c, a), u) != 0:
            return True
        i = 0 if u[0] != 0 else 1
        return max(a[i], b[i]) < min(c[i], d[i]) or max(c[i], d[i]) < min(a[i], b[i])
    t, s = pair
    return not (0 <= t <= 1 and 0 <= s <= 1)


def contact_time(source, direction, mirror):
    a, b = mirror
    pair = line_intersection(source, direction, a, sub(b, a))
    if pair is None:
        return None
    t, s = pair
    return t if t > 0 and 0 < s < 1 else None


def first_hit(p, velocity, mirrors):
    hits = []
    for name, mirror in mirrors.items():
        t = contact_time(p, velocity, mirror)
        if t is not None:
            hits.append((t, name, sub(mirror[1], mirror[0])))
    if not hits:
        return None
    t, name, w = min(hits)
    assert sum(other[0] == t for other in hits) == 1
    hit = add(p, scale(t, velocity))
    reflected = sub(scale(2*dot(velocity, w)/dot(w, w), w), velocity)
    return name, hit, reflected, t


def verify_complete_angular_cover(source, mirrors):
    """Three closed cones cover all directed rays. On the two boundary rays
    of each cone a *single* mirror is hit in its interior. Joining their two
    contact points stays in that open mirror; each intermediate ray meets
    this joining segment. In algebraic terms, if u and v hit at times t and
    s, then the ray with direction a*u+b*v (a,b nonnegative, not both zero)
    hits at time 1/(a/t+b/s). Its contact point is a convex combination.
    """
    right, upper, left = pt(11, -1), pt(1, 10), pt(-11, -1)
    sectors = [(right, upper, 'R'), (upper, left, 'L'), (left, right, 'H1')]
    for u, v, label in sectors:
        # Positive consecutive determinants place these three directions in
        # cyclic order, with each gap strictly less than a half-turn.
        assert cross(u, v) > 0
        assert contact_time(source, u, mirrors[label]) is not None
        assert contact_time(source, v, mirrors[label]) is not None
    # Explicit endpoint check in addition to the all-directions certificate.
    for label, segment in mirrors.items():
        for endpoint in segment:
            ray = sub(endpoint, source)
            assert any(contact_time(source, ray, other) is not None
                       for name, other in mirrors.items() if name != label)
    print('Three closed angular sectors cover all launch directions; all eight endpoint rays are blocked.')


def main():
    root3 = Q3(0, 1)
    slope = 2-root3
    tenth = q('1/10')
    mirrors = {
        'L': (pt(-3, 1-3*slope), pt(tenth, 1+slope*tenth)),
        'R': (pt('1/100', 1-slope/100), pt(3, 1-3*slope)),
        'H1': (pt(-6, 0), pt(6, 0)),
        'H0': (pt(-tenth, -1), pt(1+tenth, -1)),
    }
    for (k, a), (l, b) in combinations(mirrors.items(), 2):
        assert disjoint(a, b), (k, l)
    source, initial = pt(0, '1/2'), pt(0, 1)
    for a, b in mirrors.values():
        assert cross(sub(source, a), sub(b, a)) != 0
    verify_complete_angular_cover(source, mirrors)
    O, B, D, E, F0 = pt(0, 1), pt(1/root3, 0), pt(1, root3-1), pt(1, 0), pt(0, 0)
    expected = [('L', O), ('H1', B), ('R', D), ('H1', E),
                ('R', D), ('H1', B), ('L', O), ('H1', F0)]
    p, velocity = source, initial
    for index, (label, point) in enumerate(expected, 1):
        name, p, velocity, dt = first_hit(p, velocity, mirrors)
        assert (name, p) == (label, point)
        assert dot(velocity, velocity) == 1
        print(index, name, 'point', *map(str, p), 'outgoing', *map(str, velocity), 'dt', dt)
    assert velocity == initial and add(p, scale(q('1/2'), velocity)) == source
    assert first_hit(p, velocity, mirrors)[3] > q('1/2')
    print('Returned to the same source and heading after eight reflections; no other earlier contacts.')
    name, p, velocity, t = first_hit(source, pt(-6, -1), mirrors)
    assert name == 'H1' and t == q('1/2') and p == pt(-3, 0)
    assert velocity == pt(-6, 1) and first_hit(p, velocity, mirrors) is None
    print('A one-bounce ray launches with direction (-6,-1), reflects at (-3,0), and escapes.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('This verification requires assertions; run Python without -O.')
    main()
