"""Rational inclusion from the integer enclosures, for both real crossings."""
if not __debug__:
    raise SystemExit("proof checks require Python without optimization")
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
base=Path(__file__).resolve().parent
def read(name,ids,n):
    q=[list(map(int,l.split())) for l in (base/name).read_text().splitlines()]
    assert all(len(v)==n+1 for v in q)
    assert [v[0] for v in q]==list(ids)
    return {v[0]:v[1:] for v in q}
def sqrtr(a):
    t=isqrt(a.numerator*10**44//a.denominator)
    return (F(t,10**22),F(t+1,10**22))
def interval(v):
    a=[(F(l,2**144),F(u,2**144)) for l,u in zip(v[::2],v[1::2])]
    assert all(l<=u for l,u in a)
    return a
data=read('cubic.dat',(12,22,999153,999614),12)
r=read('raw.dat',(999151,999152,999153,999154,999612,999613,999614,999615),6)
for n in [999153,999614]:
    j,c,u,v,h,tau=interval(data[n])
    assert 0<j[0] and F('.50089')<c[0]<=c[1]<F('.50241')
    assert F('.01348')<h[0]<=h[1]<F('.0135')
    assert 0<tau[0]<=tau[1]<1
    x=(sqrtr(2*j[0])[0],sqrtr(2*j[1])[1])
    assert F('.05326')<x[0] and x[1]<F('.05824')
    delta=[(a-F(.05575))/F(.00255) for a in x]
    assert max(map(abs,delta))<1 and max(abs(a-F(.50165)) for a in c)<F(.00078)
    e1=max(abs(p-F(-.031998186495)+F(.001452260085)*a) for p in u for a in delta)
    e2=max(abs(p+F(.0114)*a) for p in v for a in h)
    assert e1<F('.000036') and e2<F('.000040')
    for j0 in j:
        for c0 in c:
            for h0 in h:
                for v0 in v:
                    assert F('.05326')**2/2<j0-F(.03965)*h0*v0<F('.05824')**2/2
                    assert F('.50089')<c0+F(.013)*h0*v0<F('.50241')
    # Each adjacent physical increment divided by the section norm.
    P=[r[i] for i in range(n-2,n+2)]
    maxstep=F(0)
    for k in (0,3):
        assert all(min(s[k:k+3])>2**380 for s in P)
        lower=sum((a-2**380)**2 for a in P[2][k:k+3])
        for A,B in zip(P,P[1:]):
            size=sum((abs(A[i]-B[i])+2**381)**2 for i in range(k,k+3))
            maxstep=max(maxstep,sqrtr(F(size,lower))[1])
    assert maxstep<F('.002')
    for k in (1,2):
        d=2*P[k][3]-P[k][4]-P[k][5]
        assert (-1)**(k+1)*d>4*2**380
    # Independent entry checks on dyadic integer centers including the error radius.
    def raw(i):return (F(P[2][i]-2**380,2**640),F(P[2][i]+2**380,2**640))
    def norm(k):return tuple(sqrtr(sum(raw(i)[j]**2 for i in range(k,k+3)))[j] for j in (0,1))
    R=norm(0);S=norm(3)
    sa=tuple(x/7 for x in sqrtr(F(27)));sb=sqrtr(F(1,3))
    L=tuple(sa[i]*R[i]+sb[i]*S[i] for i in (0,1))
    C=[sa[i]*R[i]/L[1-i] for i in (0,1)]
    assert F('.5')<C[0] and C[1]<F('.503')
    def dot(coeff,j):return sum(a*raw(i)[j if a>=0 else 1-j] for i,a in enumerate(coeff))
    J=[1-dot([F(1,7)]*2+[F(5,7)]+[F(1,3)]*3,1-i)/L[i] for i in (0,1)]
    assert F('.00132')<J[0] and J[1]<F('.0018')
    X=dot([1,-1],0);U=dot([5,5,-2],1)
    assert X>0 and U<0 and X**2*C[0]/(2*R[1]**2)>F('.039')**2 and U**2*C[0]/(54*R[1]**2)>F('.029')**2
    y=-dot([0,0,0,2,-1,-1],0)
    assert y>0 and 625*y*y*(1-C[0])/(6*S[0]**2)<X**2*C[0]/(2*R[1]**2)
    h4=[F(108**2*9,49)/(R[i]*S[i])**2 for i in (1,0)]
    assert h4[1]<F('.0135')**4 and h[0]**4>F('.999975')**4*h4[1] and h[1]**4<F('1.000025')**4*h4[0]
    print(n,'abs du, dv, maxstep <',*(str(-((-a*10**12)//1))+'e-12' for a in (e1,e2,maxstep)))
print('PASS two actual sections inside predictor domain')
