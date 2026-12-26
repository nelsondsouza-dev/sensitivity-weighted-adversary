"""Exact Gram certificates for parity with a single marked exception."""
from fractions import Fraction as F
from pathlib import Path
import json
from anchor_verify import positive


def verify(data):
    m=data["m"]
    scale=data["scale"]
    tt=data["tt"]
    gram=data["gram"]
    size=1<<(m+1)
    assert tt==[int((x&((1<<m)-1)).bit_count()%2 or x==1<<m) for x in range(size)]
    assert len(gram)==m+1
    for matrix in gram:
        assert len(matrix)==size and all(len(row)==size for row in matrix)
        assert all(isinstance(a,int) for row in matrix for a in row)
        assert all(matrix[x][y]==matrix[y][x] for x in range(size) for y in range(size))
        positive(matrix)
    for x in range(size):
        for y in range(size):
            if tt[x]!=tt[y]:
                assert sum(g[x][y] for i,g in enumerate(gram) if (x^y)>>i&1)==scale
    bound=max(F(sum(M[x][x] for M in gram),scale) for x in range(size))
    assert bound*bound-m*m<1
    print("m",m,"A upper",str(bound),"A²−m² upper",str(bound*bound-m*m))


if __name__=="__main__":
    for record in json.loads(Path(__file__).with_name("parity_certificate.json").read_text()):
        verify(record)
