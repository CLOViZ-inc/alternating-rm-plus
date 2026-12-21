"""Exact tests with no normalization of the entries of the payoff matrices."""
from fractions import Fraction as F
from itertools import product
def read(p):
    return [r/sum(p) for r in p] if sum(p) else [F(1,len(p))]*len(p)
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def run(A,steps):
    B=list(zip(*A))
    p,q=[F(0)]*len(A),[F(0)]*len(B)
    states=[]
    for _ in range(steps):
        x,y=read(p),read(q)
        u=[dot(row,y) for row in A]
        v=dot(x,u)
        p=[max(F(0),r+(w-v)) for r,w in zip(p,u)]
        X=read(p)
        g=dot(X,u)
        assert g>=v
        z=[dot(col,X) for col in B]
        q=[max(F(0),r+g-w) for r,w in zip(q,z)]
        states.append((u,z,p,q))
    checks=0
    for weights in [(1,)*steps,range(1,steps+1),range(steps),[max(i-2,0) for i in range(steps)],[1+i*i for i in range(steps)]]:
        U,V=[F(0)]*len(A),[F(0)]*len(B)
        for w,(u,z,p,q) in zip(weights,states):
            U=[a+w*b for a,b in zip(U,u)]
            V=[a+w*b for a,b in zip(V,z)]
            if w>0:
                assert max(U)-min(V)<=w*(max(p)+max(q))
                checks+=1
    return checks
if __name__=='__main__':
    n=0
    for m in product(range(-2,3),repeat=4):
        n+=run([m[:2],m[2:]],6)
    print('2x2: 625 integer matrices, exact inequalities:',n)
    n=0
    for cols in [2,3]:
        for m in product((0,1),repeat=3*cols):
            n+=run([m[i:i+cols] for i in range(0,len(m),cols)],5)
    print('3x2 and 3x3: 576 binary matrices, exact inequalities:',n)
