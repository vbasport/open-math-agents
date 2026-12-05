from fractions import Fraction as F
"""Exact replay of a long escaping ray in the widened mirror family."""

def add(a, b):
    return a[0] + b[0], a[1] + b[1]

def sub(a, b):
    return a[0] - b[0], a[1] - b[1]

def scale(k, a):
    return k*a[0], k*a[1]

def cross(a, b):
    return a[0]*b[1] - a[1]*b[0]

def dot(a, b):
    return a[0]*b[0] + a[1]*b[1]

def reflect(v, tangent):
    return sub(scale(F(2*dot(v, tangent), dot(tangent, tangent)), tangent), v)


def bounded_step(origin, velocity, scene):
    contacts = []
    for i, (a, b) in enumerate(scene):
        tangent, offset = sub(b, a), sub(a, origin)
        den = cross(velocity, tangent)
        if den:
            t = F(cross(offset,tangent),den)
            u = F(cross(offset,velocity),den)
            if t > 0 and 0 <= u <= 1:
                contacts.append((t, i))
    if not contacts:
        return None
    t,i = min(contacts)
    assert sum(1 for t2,_ in contacts if t2==t)==1
    a,b = scene[i]
    return i,add(origin,scale(t,velocity)),reflect(velocity,sub(b,a))

s=F(54871,165)
k,q=9*s,8*s
origin=(F(686,125)*s,F(49,50))
slope=-F(5181,10974200)
velocity=(-1,slope)
scene=[((k,-1),(-k*8,8)),((s/5,F(1,40)),(q*8,8)),
       ((-k+F(1,100),1),(q-F(1,100),1)),((-k*7+F(1,100),7),(q*7-F(1,100),7))]
moment=(origin[1]-1)*velocity[0]-(origin[0]+k)*velocity[1]
assert moment>0

# Reflections on the left and lower supports preserve this moment
# in absolute value. A complete pair updates a common denominator
# for the velocity using integer products only.
a,b=k.numerator,k.denominator
A,B,D=a*a-b*b,2*a*b,a*a+b*b
x,y,d=-slope.denominator,slope.numerator,slope.denominator
m,n=moment.numerator,moment.denominator
# The first left hit must also be visible from the source at x>0.
i,first,first_velocity=bounded_step(origin,velocity,scene)
assert i==0 and 0<first[1]<1
cap = bounded_step(first, first_velocity, scene)
assert cap and cap[0] == 2
for pair in range(4699):
    # Intersection height is 1 + M/(v_x+k v_y).
    incoming=b*x+a*y
    assert n*(-incoming)> m*b*d
    # The next upward leg ends at x=-k+M/v'_y.
    x,y,d=A*x-B*y,B*x+A*y,D*d
    assert y<0
    assert 100*m*d>=-n*y
    assert b*m*d<=-a*n*y
    if pair == 0:
        assert cap[1] == (-k-moment/F(y,d), F(1))
        assert cap[2] == (F(x,d),F(y,d))

# Reconstruct the cap state just before the final two contacts.
origin=(-k-moment/F(y,d), F(1))
velocity=(F(x,d),F(y,d))
first=bounded_step(origin,velocity,scene)
assert first and first[0]==0 and -1<=first[1][1]<0
second=bounded_step(first[1],first[2],scene)
assert second and second[0]==1
assert bounded_step(second[1],second[2],scene) is None
print('Exact integer arithmetic:',s,'width,',2*4699+2,'reflections, final clear flight.')
