"""Rational comparisons for all T>=25,000,000. No coefficient or log input."""
if not __debug__:
    raise SystemExit("optimization disables checks")
from fractions import Fraction as F
from math import isqrt

def root_bounds(v):
    v=F(v)
    z=isqrt((v.numerator*10**44)//v.denominator)
    lo,hi=F(z,10**22),F(z+1,10**22)
    assert lo*lo<=v<hi*hi
    return lo,hi

def up(v):return root_bounds(v)[1]
def out(tag,v):
    x=(10**12*v).__floor__()
    print(tag,x,x+1,'units 1e-12')
n=999614
T=25000000
D=F(3800,T)
L,U=F('.00478'),F('.0078')
assert F('.02999')>L*F('6.24') and F('.0481')<U*F('6.18')
assert 1/F('.01348')**2<5510
assert F('6.24')**2*(5510+U*(T+1))<3800**2
# R3=28/3, S3^2=976/9. No c bound on the prefix.
lo,hi=root_bounds(61)
assert F('.53538764584')<9/(9+hi)<9/(9+lo)<F('.53538764585')
out('c3',9/(9+lo))
assert F('1.225')**2>F(3,2)
# The following constants apply only at t>=n.
a,b=F('.498'),F('.505')
assert F('.500')-F('.001215')>a and F('.503')+F('.001215')<b
assert 4*F('.995')/up(27)-7*F('.067')*up(1/(54*a))>F('.67')
assert 4*up(F(1,27))+7*F('.067')*up(1/(54*a))<F('.87')
k=F('1.016')
assert k**2>b*(1-a)*F('1.000025')**2/((1-b)*a*F('.999975')**2)
R2=36*a/(1-a)*F('.999975')**2*L*(1-F(n,T)-D)
assert R2>F('.404')**2
out('R lower factor squared',R2)
# Use the right endpoint for the increasing factor and the larger multiplier
# for every bin overlapping the prefix. No dependence on c_1,...,c_(n-1).
for N in [512,2048]:
    total=0
    for i in range(N):
        z=F(i+1,N)
        x=F(5510,T)+U*(z+D)
        y=L*max(0,1-max(z,F(1,25))-2*D)
        peak=F('1.225') if F(i,N)<F(1,25) else F('.87')
        total+=peak*k*up(x/(x+y))*(F(1,N)+F(1,T))
    out('mean V upper, N='+str(N),total)
    assert total<F('.664395')
g0=F(2,7)*F('.67')*F('.404')
g1=F(4,7)*F('.005')*F('.404')*F(T,T+1)
out('uniform lower',g0);out('linear lower',g1)
assert g0>F('.077') and g1>F('.00115')
print('PASS lower bounds for both pre-update averages for every integer T>=25000000')
