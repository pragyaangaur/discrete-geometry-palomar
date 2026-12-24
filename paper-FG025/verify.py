from itertools import product
from collections import Counter
q=3
n=q+2
m=q+1
# index 0..q-1 finite, q infinity, m extra
R=[]; S=[]
for i in range(m):
    u=([1]*m+[(-i)%q]) if i<q else ([0]*m+[1])
    a=[[0]*n for _ in range(n)]
    a[i]=u
    R.append(a)
    S.append([list(r) for r in zip(*a)])

def rref(M):
    M=[row[:] for row in M]; p=0
    for j in range(n):
        u=next((i for i in range(p,n) if M[i][j]%q),None)
        if u is None:continue
        M[p],M[u]=M[u],M[p]
        a=pow(M[p][j],-1,q);M[p]=[a*x%q for x in M[p]]
        for i in range(n):
            if i!=p:
                a=M[i][j];M[i]=[(x-a*y)%q for x,y in zip(M[i],M[p])]
        p+=1
    return tuple(tuple(r) for r in M[:p])

def combine(a,b):
    return [[sum(a[k]*R[k][i][j]+b[k]*S[k][i][j] for k in range(m))%q for j in range(n)] for i in range(n)]

codes=set(); hist=Counter()
for params in product(range(q), repeat=2*m):
    a,b=params[:m],params[m:]
    M=combine(a,b);T=combine(a,tuple(2*x%q for x in b))
    codes.add(tuple(tuple(r) for r in M))
    mrow,trow=rref(M),rref(T)
    mcol,tcol=rref(list(map(list,zip(*M)))),rref(list(map(list,zip(*T))))
    assert mrow==trow and mcol==tcol,(params,M,T)
    hist[len(mrow)]+=1
assert len(codes)==q**(2*m)
print('q=3; 5x5; independent code dimensions',2*m,'codewords',len(codes),'row and column spaces checked for every codeword; rank histogram',dict(sorted(hist.items())))
