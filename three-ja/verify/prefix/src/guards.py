if not __debug__:
    raise SystemExit("proof checks require Python without optimization")
"""A priori single-revolution estimates. All scalar thresholds are rational."""
from fractions import Fraction as F
from math import isqrt
def q(s):return F(str(s))
def upper(x):
 u=isqrt(x.numerator*10**40//x.denominator)
 return F(u+1,10**20)
def out(x):return str(((x*10**12).__ceil__()))+'e-12'
J=q(.0022);c=q(.49);w=q(.48);h=q(.0135);r=q(.067);a=q(.995);d=q(1.16)
assert r*r>2*J and 1-2*J/w>a*a and 32/(49*c)<d*d
assert (q(.09)+upper(2*J/c))**2<a*a/27 and (q(.47)+upper(2*J/w))**2<a*a/3
assert q(.09)**2*36*c/q(.51)>(26*h)**2 and q(.47)**2*108*F(27,49)*w/q(.52)>(26*h)**2
D=q(.917); dp=q(.914);H=q(.0049)
assert a-d*r>D and 1+d*r<q(1.078) and 2*J/(D*a)<H
f=q(.141);delta=q(.174);C=q(.025)
assert 2*r/a+d*H<f and H/c+d*f<delta and f*f+H*H/c<C
assert D-h*delta>dp and q(1.078)+h*delta<q(1.081)
x=r+h*f;H1=2*x*r/(dp*a)
assert x<q(.069) and (2*x/dp)**2+H1**2/w<C
assert a-h*H1/w>q(.994) and 1+h*H1/w<q(1.001)
assert 1/dp-1<q(.095) and 1-1/q(1.081)<q(.095)
assert 1/q(.994)-1<q(.0061)
growth=C/(2*w)
assert growth<q(.027)
loss=(1/dp-1+1/q(.994)-1+2*(J+h*H/2+growth*h*h))*C/2
assert loss<q(.0015)
total=q(7.2)
assert F('7.1')+3*h<total
assert total*growth*h<q(.003)
Jchange=total*q(.0015)*h+h*H
Cchange=total*C*h/2
assert q(.00132)-Jchange>q(.0009) and q(.0018)+Jchange<J
assert q(.5)-Cchange>c and q(.503)+Cchange<q(.52)
# A,B here are shear parameters. Scaling by a positive diagonal at the end.
A=q(1.006);B=q(1.095);mn=q(.925);diff=q(.096)
assert 1/a<A and 1/dp<B and 1/q(1.081)>mn
assert max(A-mn,B-1)<diff
lb=(mn-h*A*B/2)/(1+h*diff/2)
ub=(B+h*A*B/2)/(1-h*diff/2-h*h*A*B)
assert lb-(ub**3)*h*h/3-growth*h>q(.90) and ub+growth*h<q(1.14)
assert q(.90)*q(.997)*q(7.1)>2*F(22,7)
U=2/(D*a);V=2/dp
diff2=2*(1-a)/(D*a)+2*h*delta/(D*dp)
def sv(d,a,b):return upper(d*d+(a*b*h)**2)/2
high=sv(diff2,U,V)+growth*h
low=sv(diff,A,B)+growth*h
assert high<q(.037) and low<q(.051)
force=upper(1+(V*h)**2)*d*J/(D*a)
assert force<q(.0029)
hmin=q(.029)*(1-q(.037)*total)-q(.0029)*total
assert hmin>q(.00039)
assert q(.039)*(1-q(.051)*total)>q(.024)
# End guard transfer from the cubic section. Work in physical coordinates.
step=q(.0032)
assert upper(C/w)*h*(1+growth*h*h)<step
curv=(q(1.3)**2+q(1.5))*step**2/(2*(1-q(1.3)*step))
drift=q(1.3)*growth*h*h*(1+growth*h*h)
assert curv+drift<q(.000024)
bDelta=(q(.000024)+q(1.3)*C*h*h*(1+growth*h*h)/dp)/(1-q(.000024))
assert bDelta<q(.000032)
assert F('.053199')**2/2-bDelta>q(.00132) and F('.058301')**2/2+bDelta<q(.0018)
assert 2*q(.000024)/(1-q(.000024))<q(.00005)
assert q(.50086)-q(.00005)>q(.5) and q(.50244)+q(.00005)<q(.503)
assert (1+growth*h*h)*h*2*x/dp<q(.0021)
assert q(.0015)*q(1.001)+q(3.3)*q(.0021)<q(.0085)
assert (1+growth*h*h)*h*(2*q(.0086)/a+d*H)<q(.00032)
assert q(.030)*q(.999)-q(1.3)*q(.00032)>q(.029)
# Use a guard on the corrected low component, transferred to raw before recurrence.
assert (2*(F('.053199')**2/2)-(F('.058301')**2/2)**2/c-q(.035)**2-q(.0015)**2)>q(.0395)**2
assert q(.0395)*q(.999)-q(1.3)*(1+growth*h*h)*h*q(.004)/a>q(.039)
assert q(3)*q(1.14)*h*r<q(.004)
assert q(.0135)/(1-q(.000024))<q(.01351)
print('loss/h^2 <=',out(loss),'whole turn J,c variation <=',out(Jchange),out(Cchange))
print('low,high attenuation/h <=',out(low),out(high),'high forcing/h <=',out(force))
print('high amplitude floor',hmin,'cubic endpoint normalized length variation <=',out(curv+drift))

# At the first exit bound H at the new state directly in the old frame.
nextH=2*x*(r+2*h*x/dp)/(dp*q(.994))
assert nextH<q(.011)
assert total*q(.0015)*h+h*(H+q(.011))/2<q(.00026)
# Physical y slopes across the interpolated crossing.
assert q(.024)**2-q(.004)**2>q(.023)**2
assert q(.023)-h*q(.004)/a>q(.0228)
assert h*q(.004)/a/q(.0228)<q(.0025)
rx=(1+growth*h*h)/(1-q(.0025))
rd=(1+growth*h*h)/(1-h*delta/dp)
rc=1+q(.0125)*h*h/c
assert (rx*rd*rc)**2<q(1.03)

# Transport and one-step conditional sufficient constants.
Hmax=q(.01351)
assert F('.05326')**2/2-Hmax*q(.043)*q(.0015)>F('.053201')**2/2
assert F('.05824')**2/2+Hmax*q(.043)*q(.0015)<F('.058299')**2/2
assert F('.50089')-Hmax*q(.016)*q(.0015)>F('.50088')
assert F('.50241')+Hmax*q(.016)*q(.0015)<F('.50242')
assert q(.00013)*Hmax + q(.024)*q(.0000036)<F('.00000191')
assert q(.00054)*Hmax + q(.022)*q(.000021)<F('.000008')
# Magnitude relative to h^2 at h=.0135 using only guard estimates.
for name,a,b,k,m,limit in [('J',Jchange,q(.000032),q(.043),q(.000004),q(.00013)),('c',Cchange,q(.00005),q(.016),q(.000024),q(.00054))]:
    v=a+2*b+2*Hmax*k*q(.0015)+Hmax*m
    bound=v/(h*(1-q(.000025)))**2
    print(name,'coarse/h^2 <=',out(bound),'needed',limit,'ratio <=',out(bound/limit))
print('validated guards, slope, first exit and transport')
