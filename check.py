"""Exact arithmetic checks for finite instances of the formulas in paper.tex."""
from fractions import Fraction as F
from itertools import product
from math import floor

def require(b):
    if not b:
        raise ArithmeticError("identity failed")

def m(t):
    return floor(t + F(1, 2))

def r(t):
    return t - m(t)

def k(x,y):
    return m(x+y) - m(x) - m(y)

def main():
    points = [F(j,8) for j in range(-16,17)]
    counts = [0,0,0]
    for x,y in product(points,repeat=2):
        v = k(x,y)
        require(-1 <= v <= 1 and v == r(x)+r(y)-r(x+y))
        require(-F(1,2) <= r(x) < F(1,2) and v == k(y,x))
        require(k(x,x)+k(y,y)+k(2*x,2*y) == 2*v+k(x+y,x+y))
        counts[v+1] += 1
        for z in points:
            require(v+k(x+y,z) == k(y,z)+k(x,y+z))
    require(min(counts) > 0)
    print("Scalar pairs:",len(points)**2,"counts for -1, 0, 1:",*counts)
    print("Cocycle triples:",len(points)**3)

    # A section of the trivial extension with nonlinear vertical coordinate.
    def s(t):
        x,y=t
        return x*x-y*x+y**3+2*x-3*y
    def add(t,u):
        return tuple(x+y for x,y in zip(t,u))
    N = 0
    for h in (F(1,2),F(2,3),F(5,4)):
        def n(t):
            return tuple(m(x/h) for x in t)
        def u(t):
            return tuple(h*r(x/h) for x in t)
        def L(a):
            return a[0]*s((h,0))+a[1]*s((0,h))
        def b(t):
            return s(t)-L(n(t))-s(u(t))
        pts=list(product((F(-9,4),-h/2,F(0),h/2,F(7,3)),repeat=2))
        for t,v in product(pts,repeat=2):
            z=add(t,v)
            a=tuple(k(x/h,y/h) for x,y in zip(t,v))
            require(s(t)+s(v)-s(z)-(b(t)+b(v)-b(z)) ==
                    s(u(t))+s(u(v))-s(u(z))-L(a))
            N+=1
    print("Two-dimensional grid pairs:",N)

    # Both primitive formulas, weighted in X and integral in the kernel.
    pts=list(product((F(-1),F(-1,2),F(0),F(1,3),F(1,2)),repeat=2))
    N=0
    for j in range(1,9):
        w=F(1,2**j)
        row=(F(j-4,7),F(3-j,5)) if j!=2 else (0,0)
        def slope(t):
            return sum(x*a for x,a in zip(t,row))/w
        def f(t):
            return w*r(slope(t))
        def g(t):
            return -m(slope(t))
        for t,v in product(pts,repeat=2):
            z=add(t,v)
            c=k(slope(t),slope(v))
            require(w*c == f(t)+f(v)-f(z))
            require(c == g(t)+g(v)-g(z))
            require(f(t)-w*g(t)==w*slope(t))
            N+=1
    print("Weighted coordinate tests:",N)

if __name__ == "__main__":
    main()
