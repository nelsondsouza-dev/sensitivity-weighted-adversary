"""Exhaustive certificate for full sensitivity and degree at most three."""
from itertools import combinations
from math import comb, isqrt
from pathlib import Path
import json
from degree_three import representatives, layers, canonical
from verify import block_check, dot


def check(data):
    tt=tuple(map(int,data["tt"]))
    n=len(tt).bit_length()-1
    assert len(tt)==1<<n
    rows=[x for x,value in enumerate(tt) if not value]
    cols=[x for x,value in enumerate(tt) if value]
    matrix=data["rows"]
    trial=data["trial"]
    assert len(matrix)==len(rows) and len(trial)==len(cols)
    assert all(len(row)==len(cols) for row in matrix)
    assert all(isinstance(v,int) for row in matrix for v in row)
    assert all(isinstance(v,int) for v in trial)
    for bit in range(n):
        for label in (0,1):
            indices=[i for i,z in enumerate(cols) if (z>>bit)&1!=label]
            block=[[row[i] for i in indices] for x,row in zip(rows,matrix) if (x>>bit)&1==label]
            block_check(block,1_000_005_000,1_000_010_000)
    image=[dot(row,trial) for row in matrix]
    top=dot(image,image)
    bottom=dot(trial,trial)*1_000_010_000**2
    assert 3*top>n*n*bottom
    return tt,isqrt(top*10**16//bottom)


def independent_tables(n):
    # Check the completeness of the reduction using the original
    # Boolean truth table directly. For n=6 the symmetry argument
    # forces all pairs positive and exactly ten positive triples.
    if n==6:
        pair_cases=[()]
        triple_sizes=[10]
    else:
        pair_cases=[group for k in range(comb(n,2)+1) for group in combinations(layers(n)[2],k)]
        triple_sizes=range(comb(n,3)+1)
    # Use independent Boolean reconstruction on the top one or two layers.
    universe=(1<<n)-1
    subset_sums={x:[(y,(-1)**(x.bit_count()-y.bit_count())) for y in range(x) if y&x==y]
                 for k in range(4,n+1) for x in layers(n)[k]}
    raw=0
    targets=set()
    for bad in pair_cases:
        for size in triple_sizes:
            # At the all-ones input the restricted degree must give 0 or 1.
            value=n-comb(n,2)+(n-3)*len(bad)+size
            if value not in (0,1):
                continue
            for triples in combinations(layers(n)[3],size):
                tt=[0]*(1<<n)
                for k in (1,2):
                    for x in layers(n)[k]:
                        tt[x]=int(x not in bad)
                for x in triples:
                    tt[x]=1
                for x,terms in subset_sums.items():
                    tt[x]=-sum(tt[y]*sign for y,sign in terms)
                    if tt[x] not in (0,1):
                        break
                else:
                    assert tt[universe]==value
                    raw+=1
                    targets.add(canonical(tt,n))
    return raw,targets


def main():
    path=Path(__file__).with_name("degree_witnesses.json")
    verified=dict(check(data) for data in json.loads(path.read_text()))
    assert len(verified)==27
    for n in (4,5,6):
        count,orbits=representatives(n)
        assert (count,set(orbits))==independent_tables(n)
        assert set(orbits)=={tt for tt in verified if len(tt)==1<<n}
        minimum=min(verified[tt] for tt in orbits)
        print("n",n,"tables",count,"orbits",len(orbits),"minimum lower",minimum//10**8,
              str(minimum%10**8).zfill(8),flush=True)


if __name__=="__main__":
    main()
