"""Verify nine explicit disjoint 37-point blocking sets in PG(2,27).
Arithmetic in GF(3)[X]/(X^3-X-1), independently from the search.
"""
from itertools import product
from collections import Counter

q=27

def digits(a): return [a%3,(a//3)%3,a//9]
def pack(a): return sum((v%3)*3**i for i,v in enumerate(a))
def add(a,b): return pack([x+y for x,y in zip(digits(a),digits(b))])
def mul(a,b):
    aa,bb=digits(a),digits(b)
    c=[0]*5
    for i,j in product(range(3),repeat=2): c[i+j]+=aa[i]*bb[j]
    for i in [4,3]: c[i-3]+=c[i]; c[i-2]+=c[i]
    return pack(c[:3])
def inv(a): return next(b for b in range(1,q) if mul(a,b)==1)
A=[[add(a,b) for b in range(q)] for a in range(q)]
M=[[mul(a,b) for b in range(q)] for a in range(q)]
I=[0]+[inv(a) for a in range(1,q)]
def sumf(values):
    z=0
    for v in values:z=A[z][v]
    return z

def normalize(p):
    z=next(v for v in p if v)
    return tuple(M[I[z]][v] for v in p)
def dot(p,w):return sumf(M[a][b] for a,b in zip(p,w))
points=sorted({normalize(p) for p in product(range(q),repeat=3) if any(p)})
assert len(points)==757
base=list(product(range(3),range(9),range(3)))
matrices=[
[1,0,0,0,1,0,0,0,1],
[2,12,5,24,15,5,17,17,1],
[22,16,8,7,2,13,9,11,6],
[13,19,18,19,14,1,0,17,4],
[18,23,3,6,25,5,10,3,23],
[9,24,5,20,2,2,9,10,21],
[19,13,25,24,1,13,5,16,25],
[16,13,21,21,13,17,6,10,7],
[13,19,20,14,1,10,23,10,21],
]
covered=set()
for j,m in enumerate(matrices):
    def transform(p):return tuple(dot(m[3*i:3*i+3],p) for i in range(3))
    assert len({transform(p) for p in product(range(q),repeat=3)}) == q**3
    raw={transform(p) for p in base}
    assert len(raw)==81
    fibers=Counter(normalize(p) for p in raw if any(p))
    B=set(fibers)
    assert len(B)==37 and Counter(fibers.values())=={2:36,8:1}
    assert covered.isdisjoint(B)
    covered|=B
    sizes=Counter(sum(dot(h,p)==0 for p in B) for h in points)
    assert sizes=={1:672,4:81,10:4},sizes
    print(j+1,'points',len(B),'line intersections',dict(sorted(sizes.items())),'weights',dict(sorted(Counter(fibers.values()).items())))
assert len(covered)==333
print('All nine blocking sets are pairwise disjoint, covering 333 of 757 projective points.')
