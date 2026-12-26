"""Exact refutation of a sufficient condition on the Gram dual at zero."""
from fractions import Fraction as F
import json
from pathlib import Path


def positive(matrix):
    # Bareiss elimination with positive leading minors.
    a=[row[:] for row in matrix]
    n=len(a)
    previous=1
    for k in range(n):
        pivot=a[k][k]
        assert pivot>0
        for i in range(k+1,n):
            for j in range(k+1,n):
                a[i][j],r=divmod(pivot*a[i][j]-a[i][k]*a[k][j],previous)
                assert not r
        previous=pivot


def check():
    data=json.loads(Path(__file__).with_name("anchor_example.json").read_text())
    costs=data["costs"]
    matrices=data["gram"]
    scale=data["scale"]
    tt=data["tt"]
    n=len(costs)
    size=2**n
    assert len(tt)==size and len(matrices)==n
    assert tt[0]==0 and all(tt[1<<i] for i in range(n))
    coeff=tt[:]
    for i in range(n):
        for mask in range(size):
            if mask>>i&1:
                coeff[mask]-=coeff[mask^(1<<i)]
    assert max(mask.bit_count() for mask,c in enumerate(coeff) if c)==3
    for matrix in matrices:
        assert len(matrix)==size
        assert all(len(row)==size for row in matrix)
        assert all(matrix[i][j]==matrix[j][i] for i in range(size) for j in range(size))
        positive(matrix)
    for x in range(size):
        for y in range(size):
            if tt[x]!=tt[y]:
                assert sum(M[x][y] for k,M in enumerate(matrices) if (x^y)>>k&1)==scale
    t=max(sum(F(c*M[x][x],scale) for c,M in zip(costs,matrices)) for x in range(size))
    candidate=sum(F(c*scale,3*M[0][0]) for c,M in zip(costs,matrices))
    assert candidate>t
    print("cost upper",t/1000,"anchor expression",candidate/1000)
    print("ratio certified greater than",F(102,100))
    assert candidate>F(102,100)*t
    # The selected monomial distribution bounds the actual target.
    cover={13:189,14:407,19:404}
    assert all(coeff[k] for k in cover) and sum(cover.values())==1000
    incidence=[sum(c for s,c in cover.items() if s>>i&1) for i in range(n)]
    bound=sum(F(c*c,1000*p) for c,p in zip(costs,incidence))
    assert bound<F(603,100)**2
    # Exact weighted primal. The block matrices certify the mask
    # operator-norm bounds after diagonal rescaling by the square roots.
    rows=[i for i,f in enumerate(tt) if not f]
    cols=[i for i,f in enumerate(tt) if f]
    weights=data["weights"]
    witness=data["witness"]
    assert min(weights)>0
    for index,c in enumerate(costs):
        matrix=[[0]*size for _ in range(size)]
        for i,p in enumerate(weights):
            matrix[i][i]=p*c
        for i,x in enumerate(rows):
            for j,y in enumerate(cols):
                if (x^y)>>index & 1:
                    matrix[i][len(rows)+j]=matrix[len(rows)+j][i]=-1000*witness[i][j]
        positive(matrix)
    lower=F(2*sum(sum(row) for row in witness),sum(weights))
    assert lower>F(612,100)
    print("L < 6.03, weighted Adv in [6.12, 6.13]")
    assert t/1000<F(613,100)


if __name__=="__main__":
    check()
