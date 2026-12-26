"""Integer Walsh mass certificates for full sensitivity at low degree."""
from fractions import Fraction as F
from math import comb

# Nonconstant weights on the average of f at each Hamming layer.
# At k=0 the coefficient is minus the sum of the other coefficients.
CASES=[
    (4,10,{1:200,2:-135}),
    (5,15,{1:343359,2:-238636,5:2133,13:29457,15:-12313}),
    (6,21,{1:1000125,2:-797596,6:130442,19:-10096,21:971}),
    (7,27,{1:2168775,2:-1717591,6:304442,21:-85045,25:72047,27:-26314}),
    (8,35,{1:5574707,2:-4577719,6:1020217,13:-256964,29:42601,33:-27638,35:8617}),
    (9,43,{1:12153582,2:-9907122,6:2176116,13:-589700,30:217598,37:-253912,41:192795,43:-69366}),
    (10,53,{1:28530378,2:-23318793,6:5214802,13:-1586659,26:486494,40:-334415,47:336519,52:-384343,53:237871}),
]


def kernel(n,k,j):
    # Average of a fixed j-character over all inputs of weight k.
    return F(sum((-1)**i*comb(j,i)*comb(n-j,k-i)
                 for i in range(min(j,k)+1)),comb(n,k))


def check(d,n,weights):
    multiplier=[sum(c*(kernel(n,k,j)-1) for k,c in weights.items())
                for j in range(d+1)]
    assert not multiplier[0]
    m=max(map(abs,multiplier))
    # Scale by 2^d. Weight one is known to give 1.
    lower=2**d*(weights[1]+sum(min(0,c) for k,c in weights.items() if k!=1))
    budget=2**(2*d-2)
    assert lower>budget*m
    print("degree",d,"excluded sensitivity",n,"bound",n-1,
          "lower/budget",F(lower,budget)/m)


if __name__=="__main__":
    for args in CASES:
        check(*args)
