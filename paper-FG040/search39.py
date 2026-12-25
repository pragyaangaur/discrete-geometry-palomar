"""Reconstruct the 39-point witness using centered quartic profiles."""
from itertools import product
from collections import defaultdict
from verify import check,values,W39

P=13
directions=(0,1,2,3,4,5)
groups=defaultdict(list)
for e in range(1,13):
    for a,b,c in product(range(13),repeat=3):
        v=values(a,b,c,0,e)
        if sum(v)==39:
            groups[e].append((a,b,c,sum(x*x for x in v),v))

def prodmod(xs):
    r=1
    for x in xs:r=r*x%P
    return r

weights=[pow(prodmod(d-e for e in directions if e!=d),-1,P)
         for d in directions]

def key(profile,d):
    a,b,c,squares,_=profile
    return (a,b,b*d%P,c,c*d%P,c*d*d%P,squares)

def combine(keys):
    sums=tuple(sum(x[i] for x in keys) for i in range(7))
    return tuple(x%P for x in sums[:6])+(sums[6],)

target=(2,0,0,0,0,0,1092)
for scale in range(1,13):
    pools=[groups[scale*w%P] for w in weights]
    left=defaultdict(list)
    for p in product(*pools[:3]):
        left[combine([key(a,d) for a,d in zip(p,directions[:3])])].append(p)
    for p in product(*pools[3:]):
        k=combine([key(a,d) for a,d in zip(p,directions[3:])])
        needed=tuple((u-v)%P for u,v in zip(target[:6],k[:6]))+(target[6]-k[6],)
        for q in left.get(needed,[]):
            cfg=q+p
            S=[]
            for x,y in product(range(13),repeat=2):
                n=sum(prof[-1][(y-d*x)%P] for prof,d in zip(cfg,directions))
                if n==28:S.append(P*x+y)
                elif n!=15:break
            else:
                check(S,3,6)
                assert S==W39
                print("reconstructed",S)
                raise SystemExit(0)
raise SystemExit("no witness reconstructed")
