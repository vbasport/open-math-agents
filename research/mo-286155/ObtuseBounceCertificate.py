"""Check shortest escaping paths for two obtuse four-mirror arrangements.

Run with Python 3.10 or later. All calculations use exact rational arithmetic.
Each of four charts parametrizes launch directions by u in [-1, 1]. After
unfolding a sequence of reflections the ray is a straight line from the source.
For a copied segment, the ray time is N/D, where N is constant and D is
linear in u. The ray meets the open segment transversely precisely when its
two endpoint determinants have opposite signs and D is nonzero. To choose
the next hit we also compare times with zero, the previous hit and each
other. After clearing denominators these comparisons have linear numerators.
Partition at every root of these linear functions. All decisions are constant
on each open subinterval. Check each cut separately for transparent endpoints
and grazing directions, then recurse until the requested bound is reached.
"""

from fractions import Fraction as F
from itertools import combinations

TWO = (
    (-5, 7),
    [((-2, 1), (-22, 11)), ((-22, -22), (22, 22)),
     ((-17, 9), (8, 9)), ((-34, 12), (11, 12))],
    (1, -2),
    [(1, (-1, -1)), (3, (-27, 12))],
)
THREE = (
    (-6, 2),
    [((-4, 1), (-84, 21)), ((-63, -21), (63, 21)),
     ((-15, 4), (11, 4)), ((-39, 10), (29, 10))],
    (-9, 2),
    [(0, (-24, 6)), (3, (F(-806, 21), 10)), (0, (F(-12488, 319), F(3122, 319)))],
)


def sub(a, b):
    return a[0] - b[0], a[1] - b[1]


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def scale(k, a):
    return k*a[0], k*a[1]


def cross(a, b):
    return a[0]*b[1] - a[1]*b[0]


def dot(a, b):
    return a[0]*b[0] + a[1]*b[1]


def reflect(v, tangent):
    return sub(scale(F(2*dot(v, tangent), dot(tangent, tangent)), tangent), v)


def unfold(scene, index):
    a, b = scene[index]
    tangent = sub(b, a)

    def across(p):
        return add(a, reflect(sub(p, a), tangent))

    return [(across(c), across(d)) for c, d in scene]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def validate(source, scene):
    for a, b in scene:
        require(a != b, 'degenerate mirror')
        # For these fixtures, the source even avoids every supporting line.
        require(cross(sub(a, source), sub(b, source)) != 0, 'source on a support')
    for (a, b), (c, d) in combinations(scene, 2):
        e, f, offset = sub(b, a), sub(d, c), sub(c, a)
        denominator = cross(e, f)
        if denominator:
            t = F(cross(offset, f), denominator)
            u = F(cross(offset, e), denominator)
            require(not (0 <= t <= 1 and 0 <= u <= 1), 'closed mirrors intersect')
        elif cross(offset, e) == 0:
            axis = 0 if e[0] else 1
            i, j = sorted([a[axis], b[axis]])
            k, l = sorted([c[axis], d[axis]])
            require(j < k or l < i, 'collinear closed mirrors intersect')


def physical_witness(source, scene, direction, expected):
    """Compute physical first hits independently of the unfolding calculation."""
    origin = source
    for wanted in [*expected, None]:
        hits = []
        for index, (a, b) in enumerate(scene):
            tangent, offset = sub(b, a), sub(a, origin)
            denominator = cross(direction, tangent)
            if denominator:
                t = F(cross(offset, tangent), denominator)
                u = F(cross(offset, direction), denominator)
                if t > 0 and 0 < u < 1:
                    hits.append((t, index))
        if wanted is None:
            require(not hits, 'extra hit on the final ray')
            return
        require(bool(hits), 'expected another hit')
        t, index = min(hits)
        require(sum(h[0] == t for h in hits) == 1, 'ambiguous nearest hit')
        origin = add(origin, scale(t, direction))
        require((index, origin) == wanted, 'incorrect witness itinerary')
        a, b = scene[index]
        direction = reflect(direction, sub(b, a))


def all_directions(source, scene, depth):
    def chart(direction):
        # In this chart represent a linear function by its values at u=0 and 1.
        def forms(edge):
            a, b = (sub(p, source) for p in edge)
            tangent = sub(b, a)
            return (cross(a, b),
                    tuple(cross(direction(x), tangent) for x in (0, 1)),
                    tuple(cross(direction(x), a) for x in (0, 1)),
                    tuple(cross(direction(x), b) for x in (0, 1)))

        def at(line, x):
            return line[0] + x*(line[1] - line[0])

        def nearest(rows, previous, x):
            prior = F(previous[0], at(previous[1], x))
            hits = []
            for i, (n, denominator, left, right) in enumerate(rows):
                den = at(denominator, x)
                if den and at(left, x)*at(right, x) < 0:
                    t = F(n, den)
                    if t > prior:
                        hits.append((t, i))
            require(bool(hits), f'escape before {depth} reflections, parameter {x}')
            t, i = min(hits)
            require(sum(h[0] == t for h in hits) == 1, 'ambiguous unfolded contact')
            return i

        def check(current, previous, remaining, lo, hi):
            # A nondegenerate interval is open. Its endpoints are separate calls.
            rows = [forms(w) for w in current]
            if lo == hi:
                index = nearest(rows, previous, lo)
                if remaining > 1:
                    check(unfold(current, index), rows[index][:2], remaining-1, lo, hi)
                return
            cuts = {lo, hi}

            def cut(line):
                a, b = line
                if a != b:
                    root = F(a, a-b)
                    if lo < root < hi:
                        cuts.add(root)

            for _, denominator, left, right in rows:
                for line in (denominator, left, right):
                    cut(line)
            times = [previous] + [r[:2] for r in rows]
            for (n, den), (m, other) in combinations(times, 2):
                cut(tuple(n*other[j] - m*den[j] for j in (0, 1)))
            cuts = sorted(cuts)

            def part(a, b):
                index = nearest(rows, previous, (a+b)/2)
                if remaining > 1:
                    check(unfold(current, index), rows[index][:2], remaining-1, a, b)

            for a, b in zip(cuts, cuts[1:]):
                part(a, b)
            for u in cuts[1:-1]:
                part(u, u)

        start = (0, (1, 1))
        for lo, hi in [(-1, -1), (-1, 1), (1, 1)]:
            check(scene, start, depth, F(lo), F(hi))

    for direction in (lambda u: (1, u), lambda u: (-u, 1),
                      lambda u: (-1, -u), lambda u: (u, -1)):
        chart(direction)


if __name__ == '__main__':
    for source, mirrors, direction, itinerary in (TWO, THREE):
        validate(source, mirrors)
        physical_witness(source, mirrors, direction, itinerary)
        all_directions(source, mirrors, len(itinerary))
        print(f'Source {source}: every ray has at least {len(itinerary)} reflections; '
              f'{direction} escapes after exactly {len(itinerary)}.')
