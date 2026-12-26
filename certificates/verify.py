"""Pure integer check of signed adversary witnesses for A_(2d-1).

No optimizer or floating-point calculation enters the inequalities.
The arc predicate here uses containment rather than the gap formula.
"""
import json
import sys
from itertools import combinations
from math import isqrt
from pathlib import Path


def expand(data):
    d = data["d"]
    n = 2*d-1
    arcs = [{(i+j)%n for j in range(d)} for i in range(n)]
    def valid(s):
        return bool(s) and any(set(s)<=arc for arc in arcs)
    rows = [()]
    cols = []
    for size in (1,2,3):
        for s in combinations(range(n),size):
            if valid(s):
                cols.append(s)
            else:
                rows.append(s)
    assert len(rows)==1+n*d*(d-1)//6
    labels = {}
    matrix = []
    for x in rows:
        row = []
        for y in cols:
            word = tuple((i in x)+2*(i in y) for i in range(n))
            key = min(w[i:]+w[:i] for w in (word,word[::-1]) for i in range(n))
            index = labels.setdefault(key,len(labels))
            row.append(data["coeff"][index])
        matrix.append(row)
    assert len(labels)==len(data["coeff"])
    return rows,cols,matrix


def dot(left, right):
    return sum(x*y for x,y in zip(left,right,strict=True))


def block_check(matrix, scale, limit):
    # The Gram matrix is integer. Obtain a triangular factor row by
    # row and bound the absolute row sum of its residual. This gives
    # a certified upper bound by the spectral norm of the residual.
    count = len(matrix)
    factors = []
    errors = [0]*count
    for i,row in enumerate(matrix):
        factor = []
        for j in range(i):
            value = -dot(row,matrix[j])-dot(factor,factors[j][:j])
            entry = value//factors[j][j]
            error = value-entry*factors[j][j]
            errors[i] += error
            errors[j] += error
            factor.append(entry)
        value = scale**2-dot(row,row)-dot(factor,factor)
        assert value>0
        root = isqrt(value)
        errors[i] += value-root*root
        factors.append(factor+[root])
    err = max(errors,default=0)
    assert scale**2+err<=limit**2
    return err


def verify(d):
    data = json.loads(Path(__file__).with_name(f"arc_{d}.json").read_text())
    assert data["d"]==d
    rows,cols,matrix = expand(data)
    n = 2*d-1
    v = data["trial"]
    scale = data["scale"]
    assert scale>0 and len(cols)==len(v)
    assert all(isinstance(z,int) for z in v+data["coeff"])
    # The matrix and its query filters are cyclically equivariant.
    # Check the two rectangular blocks for bit 0 after one permutation.
    limit = scale+scale//100_000
    residuals = []
    for bit in (0,1):
        columns = [j for j,y in enumerate(cols) if (0 in y)!=bit]
        block = [[row[j] for j in columns] for x,row in zip(rows,matrix) if (0 in x)==bit]
        residuals.append(block_check(block,scale+scale//200_000,limit))
    result = [dot(row,v) for row in matrix]
    top = dot(result,result)
    bottom = dot(v,v)*limit**2
    assert d*top>n*n*bottom
    # Report a lower enclosure rounded down, using integer square root.
    lower = isqrt((top*10**16)//bottom)
    print("d",d,"rows",len(rows),"cols",len(cols),"mask residual",max(residuals),
          "Adv lower",str(lower//10**8)+"."+str(lower%10**8).zfill(8),
          "margin numerator",d*top-n*n*bottom,flush=True)


if __name__=="__main__":
    for d in map(int,sys.argv[1:]):
        verify(d)
