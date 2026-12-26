"""Exact list of full-sensitivity degree at most three truth tables.

Only the two lowest nontrivial Hamming layers have to be enumerated.
The first zeros and triples determine every higher layer by Möbius
inversion. Degree-three restrictions to six variables are forced.
"""
from itertools import permutations, combinations
from functools import cache
from math import comb


@cache
def layers(n):
    return [[sum(1<<i for i in group) for group in combinations(range(n),m)]
            for m in range(n+1)]


@cache
def bit_permutations(n):
    return [[sum(1<<perm[i] for i in range(n) if x>>i&1)
             for x in range(1<<n)] for perm in permutations(range(n))]


def canonical(tt, n):
    return min(tuple(tt[x] for x in perm) for perm in bit_permutations(n))


def extend(n, bad, triples):
    table = [0]*(1<<n)
    for i in range(n):
        table[1<<i]=1
    for x in layers(n)[2]:
        table[x]=int(x not in bad)
    for x in triples:
        table[x]=1
    for size in range(4,n+1):
        for x in layers(n)[size]:
            # Contributions of the degree 1,2,3 coefficients.
            count_bad = sum(y & x == y for y in bad)
            count_triple = sum(y & x == y for y in triples)
            value = size-comb(size,2)+(size-3)*count_bad+count_triple
            if value not in (0,1):
                return None
            table[x]=value
    return tuple(table)


def representatives(n):
    assert 4<=n<=6
    # The symmetrized polynomial fixes constraints on the total
    # numbers of positive triples and of zero pairs.
    pair_layer = layers(n)[2]
    triple_layer = layers(n)[3]
    records = set()
    raw = 0
    for p in range(len(pair_layer)+1):
        if n==6 and p:
            continue
        for t in range(len(triple_layer)+1):
            valid = True
            for k in range(4,n+1):
                # Use an integer numerator for the symmetrized value.
                den = comb(n,2)*comb(n,3)
                num = (k-comb(k,2))*den+(k-3)*p*comb(k,2)*comb(n,3)+t*comb(k,3)*comb(n,2)
                if not 0<=num<=den or (k==n and num not in (0,den)):
                    valid=False
                    break
            if not valid:
                continue
            for bad in combinations(pair_layer,p):
                for triples in combinations(triple_layer,t):
                    record=extend(n,bad,triples)
                    if record:
                        raw+=1
                        records.add(canonical(record,n))
    return raw,sorted(records)


if __name__=="__main__":
    for n in (4,5,6):
        raw,orbits=representatives(n)
        print(n,raw,len(orbits))
        for tt in orbits:
            print("".join(map(str,tt)))
