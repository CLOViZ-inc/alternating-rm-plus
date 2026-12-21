"""Verify symmetric subspace identities with an explicit full matrix and exact rationals."""
from fractions import Fraction as F
from itertools import product
def dot(a,b):return sum(i*j for i,j in zip(a,b))
def read(p):return [i/sum(p) if sum(p) else F(1,len(p)) for i in p]
def update(p,x,w):
    mean=dot(x,w)
    return [max(F(0),i+j-mean) for i,j in zip(p,w)]
def norm2(p):return dot(p,p)
checks=steps=0
for n in [3,4,5,8,13]:
    M=n-1
    for frac in [F(1,4),F(1,10),F(1,100)]:
        a=F(1,n);b=(1-frac)/n
        A=[[(int(i==0)-a)*(int(j==0)-b)+(int(i==j)-F(1,M) if i and j else 0) for j in range(n)] for i in range(n)]
        B=list(zip(*A))
        def pi(t):return [t]+[(1-t)/M]*M
        def f(t):return t*t+(1-t)**2/M
        assert all(dot(row,pi(b))==0 for row in A)
        assert all(dot(col,pi(a))==0 for col in B)
        p=q=[F(0)]*n
        for it in range(6):
            x,y=read(p),read(q)
            v=y[0]-b
            P=update(p,x,[dot(row,y) for row in A])
            assert P==[max(F(0),p[i]+(int(i==0)-x[0])*v) for i in range(n)]
            X=read(P);u=X[0]-a
            Q=update(q,y,[-dot(col,X) for col in B])
            assert Q==[max(F(0),q[i]-(int(i==0)-y[0])*u) for i in range(n)]
            assert len(set(P[1:]))==len(set(Q[1:]))==1
            if it==1:assert M**4*f(a)**3*f(b)**3<9*norm2(P)*norm2(Q)
            for prev,new,z,prob in [(p,P,v,x[0]),(q,Q,-u,y[0])]:
                if min(new)>0:
                    assert norm2(new)-norm2(prev)==M*f(prob)*z*z
                    assert (read(new)[0]-prob)*sum(new)==M*f(prob)*z
                    checks+=1
            p,q=P,Q
            steps+=1
print('symmetric full matrix runs: 15; exact steps:',steps,'interior one-player identities:',checks)
