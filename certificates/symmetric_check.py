"""Independent algebra checks for SYMMETRIC.md.

These finite exercises are sanity checks, not needed in the proof.
"""
from fractions import Fraction as F
from itertools import product
from math import comb, prod


def difference(seq, length):
    return sum((-1)**(length-k)*comb(length,k)*seq[k] for k in range(length+1))


def small():
    for n in (5,6,7):
        for k in range(3,n-1):
            for tail in product((0,1), repeat=n-k):
                seq=[0]+[1]*(k-1)+[0]+list(tail)
                assert difference(seq,5 if n==5 else n-1)


def split_cases():
    count=0
    for n in range(6,101):
        for d in range(n-1 if n<8 else (n+3)//2,n):
            q=n-d
            for h in range(d):
                p,m=d-h,n-h
                assert p+q==m and q<=d-2
                for j in range(3,(n+1)//2+1):
                    if h<=2:
                        assert j<=m
                        assert j*(m-j+1)*p>=m*m
                    elif h-2>=p:
                        assert max(1,j-1-m)<=min(h-2,j-1)
                    else:
                        assert max(1,j-1-(m-2))<=min(h-2,j-2)
                        assert (h-2)*m*m+2*(m-1)*p*p>=p*m*m
                    count+=1
    return count


def reciprocal():
    for m in range(2,9):
        a=[F(i+2,i+1) for i in range(m)]
        for j in range(2,m+1):
            v={b:prod(1/a[i] for i in range(m) if b>>i&1)
               for b in range(1<<m) if b.bit_count()==j-1}
            output=[sum(a[i]*v[b^(1<<i)] for i in range(m) if b>>i&1)
                    for b in range(1<<m) if b.bit_count()==j]
            gram=sum(t*t for t in output)
            den=sum(t*t for t in v.values())
            e=[F(1)]+[F(0)]*(j-2)
            for x in a:
                for i in reversed(range(1,j-1)):
                    e[i]+=e[i-1]/x**2
            assert gram==sum(x*x for x in a)*den+(m-j)*(m-j+2)*e[-1]


if __name__=="__main__":
    small()
    reciprocal()
    print("Split cases checked",split_cases())
