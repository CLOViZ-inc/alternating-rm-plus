if not __debug__:
    raise SystemExit("proof checks require Python without optimization")
from fractions import Fraction as F
from math import isqrt
def q(v):return F(str(v))
def up(x):
    return F(isqrt(x.numerator*10**36//x.denominator)+1,10**18)
H=q(.01352);rho=F(.00015);c0=F(.50165);cw=F(.00078);r0=F(.05575);rw=F(.00255);b=F(.006756)
assert q(.01351)<2*b<H and b/4<q(.00169)
assert q(.5008)<c0-cw and c0+cw<q(.5025)
assert q(.053199)<r0-rw and r0+rw<q(.058301)
# column and row normalizations
assert 4+4+16*H<9 and 1+4*H<q(1.06)
assert min(c0-cw,1-c0-cw)*q(.9)*q(.98)>q(.43)
assert q(.98)/up(F(27))>q(.075)*(1+5/F(5))
assert q(.98)/up(F(3))>3*q(.075)
assert 1-q(1.3)*9*H/(1-2*9*H)>q(.79) and q(1.3)/(1-2*9*H)<q(1.8)
assert 2*H<q(.028) and F(9,16)<q(.563) and 1+F(4,12)<q(1.335)
assert q(3.3)*q(.0032)/q(.999)+2*H*q(.15)+q(.000000001)<q(.016)
assert 6*H<q(.1)
assert q(.071)-H>q(.057) and q(.097)+H<q(.113) and q(.097)+2*H<q(.125)
assert q(.071)-2*H>0
assert (q(.094)+q(6.125)+q(.000001))+H<q(6.24)
assert q(.084)+q(6.125)-q(.000001)-H>q(6.18)
assert q(6.25)/q(.999975)+2*H<q(7.1)
assert q(1.14)*(q(6.25)/q(.999975)+2*H)<4*q(3.14)-q(.04)
# Metric including its cubic part on |X|<0.0003, |Y|<0.0004.
ex=q(.0423)/2
a=q(16.3)*q(.0003)+q(.21)*q(.0004)
d=q(16.6)*q(.0003)+q(.263)*q(.0004)
assert q(1.594)-ex-a>q(1.56) and q(.5408)-ex-d>q(.51)
assert q(1.75)+ex+a<q(1.78) and q(.595)+ex+d<q(.63)
assert up(rho**2/q(1.56))+q(.0000261)<F(.00015)
assert up(rho**2/q(.51))+q(.0000093)<F(.00022)
E=q(1.78)*(q(.000036)+q(.0000261))**2+q(.63)*(q(.000040)+q(.0000093))**2
assert E<rho**2
assert F(.098)-F(.007)>0 and (F(.098)+F(.007))*H<1
# Transport with fixed coefficients, including the edge strips.
rmin=q(.05326);rmax=q(.05824);cmin=q(.50089);cmax=q(.50241);s=F(245,256)
dj=F(.03965)*H*q(.00045);dc=F(.013)*H*q(.00045)
assert min(rmin**2-(r0-rw)**2,(r0+rw)**2-rmax**2)>2*dj
assert min(cmin-c0+cw,c0+cw-cmax)>dc
assert min((r0-s*rw)**2-rmin**2,rmax**2-(r0+s*rw)**2)>2*(dj+q(6e-8))
assert min(c0-s*cw-cmin,cmax-c0-s*cw)>dc+q(3.5e-7)
# From one turn to the iteration count and the gap on the finite interval.
L=q(.00478);U=q(.0078);D=3800;start=999614
assert F(.015)*2>q(.02999) and 2*F(.024)/(1-F(.024)*H)**2<q(.0481)
assert q(.02999)/q(6.24)>L and q(.0481)/q(6.18)<U
assert q(6.24)/q(.00169)<D
T0=25000000;T1=45000000
m=(1/q(.00169)**2-1/q(.01348)**2)/U
assert m>T1+1-start and 1/q(.01348)**2<5510
assert q(.5)-q(.001215)>q(.498) and q(.503)+q(.001215)<q(.505)
assert 4*q(.995)/up(F(27))-7*q(.067)*up(1/(54*q(.498)))>q(.67)
assert 4*up(F(1,27))+7*q(.067)*up(1/(54*q(.498)))<q(.87)
assert q(1.225)**2>F(3,2)
assert q(.999975)**2>q(.99994) and q(1.000025)**2<q(1.00006)
assert q(1.016)**2>q(.505)*q(.502)*q(1.00006)/(q(.495)*q(.498)*q(.99994))
assert 36*q(.498)/q(.502)*q(.99994)*L*(1-F(start+D,T0))>q(.404)**2
s=0;N=512
for i in range(1,N+1):
    t=F(i,N)
    u=F(5510,T0)+U*(t+F(D,T0))
    d=L*max(0,1-max(t,F(1000000,T0))-F(2*D,T0))
    s+=(q(1.225) if F(i-1,N)<F(1000000,T0) else q(.87))*up(u/(u+d))
s*=q(1.016)*(F(1,N)+F(1,T0))
assert s<q(.665)
assert F(2,7)*q(.67)*q(.404)>q(.077)
assert F(4,7)*q(.005)*q(.404)*F(T0,T0+1)>q(.00115)
print('entry energy <=',E,'radius squared > 2.24e-8')
print('guaranteed additional steps >=',int(m))
print('sum V_t / (T R_{T+1}) <',str(-((-s*10**10)//1))+'e-10')
print('PASS finite interval only: 25000000 <= T <= 45000000; sqrt(T) gap > .077 uniform and .00115 linear')
