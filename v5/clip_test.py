"""Actual normalization and the inadmissible extension in §6, using exact rationals."""
from fractions import Fraction as F
from decimal import Decimal as D,getcontext
getcontext().prec=75
p=q=r=s=F(0)
def read(i,j): return i/(i+j) if i+j else F(1,2)
def dec(x): return D(x.numerator)/D(x.denominator)
for t in range(1,4):
    x,y=read(p,q),read(r,s)
    a=b=F(1,4)
    v=y-b
    P,Q=p+(1-x)*v,q-x*v
    p,q=max(P,0),max(Q,0)
    delta=read(p,q)-a
    r,s=max(0,r-(1-y)*delta),max(0,s+y*delta)
assert (P,Q,p,q,r,s)==(-F(1,24),F(1,3),0,F(1,3),F(1,4),F(3,8))
diff=dec(a*a+(1-a)**2).sqrt()*(dec(p*p+q*q).sqrt()-dec(P*P+Q*Q).sqrt())-dec(v*(read(p,q)-read(P,Q))/2)
assert abs(diff-(D('0.625').sqrt()*(8-D(65).sqrt())/24+D(1)/56))<D('1e-71') and diff>0
print('round 3, raw/actual x',read(P,Q),read(p,q),'true increment minus invalid extension',diff)
