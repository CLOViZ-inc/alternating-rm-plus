"""Exact rational comparisons used by note.md. No simulator output is read here."""
if not __debug__:
    raise SystemExit("optimization disables checks")
from fractions import Fraction as Q
from math import isqrt

def f(x):return Q(str(x))
def sq(x):return (Q(isqrt((x*10**40).numerator//(x*10**40).denominator)+1,10**20))
def exp(x):return (1-x/256)**-256
def upper(name,x,n=14):print(name,'<',x.numerator*10**n//x.denominator+1,'e-'+str(n))
H=Q(.00170)
Hc=f(.00361)
d=f(5.1e-12)
assert Q(.0036)<Hc and H<f(.001701)
assert min(f(.5006),f(.4973))*f(.9)*f(.98)>f(.43)
assert 1+4*Hc<f(1.02)
# Auxiliary ODE. Subtract the constant skew part of DF in the time derivative.
assert 1+Hc/2*(1/f(.059)+4)<f(1.10)/f(1.02)
assert Hc/2*(f(.5)/f(.059)+16)<f(.07)
g=4+Hc/2*(f(.5)/f(.019)+16)
b=f(1.02)*d*(1+Hc/2*(1/f(.019)+4))
assert g<f(4.5) and b<f(1.14)*d
E=exp(f(.04)*g)*(f(1.55e-10)+f(.04)*b)
upper("complex continuation",E)
assert E<f(2e-10)
E=f(2e-10)
W=f(1.02)*d+4*E
U=(f(1.02)*d+f(.5)*E)/f(.019)+4*W
Ep=W+Hc*U/2
assert U<f(1.42e-8) and Ep<f(8.4e-10)
t=f(.036)
local=(4*U+U/t)/4+Ep/(3*t*t)
upper("local defect / h^2",local)
assert local<f(3.2e-7)
# Across a joint, compare z and its left continuation using the right-hand ODE.
# On the left domain extend the comparison in z only to 4e-6 from the predictor.
lip=4+H/2*(4/f(.000005)*f(.5)+16)
jump=(f(1)/6+f(1)/4)*f(3e-12)+f(1e-12)
assert exp(H*lip)*jump<f(1e-11)
assert f(.4)+W<f(.5) and E+f(1e-11)*H**3<f(4e-6)
assert local+f(1e-11)<f(3.3e-7)
B4=f(.045)+E/f(.034)**4
assert B4<f(.046)
assert f(.004)+f(.034)<f(.04)
assert f(.0032)*f(3.3)/f(.999)+2*H*f(.101)<f(.015)
assert 1-f(1.3)*9*H/(1-18*H)>f(.97) and f(1.3)/(1-18*H)<f(1.4)
force=f(3.3e-7)*H**2
interp=f(.563)*H**4*f(.046)
m0=(interp+f(1.4)*H*force)/f(.97)
err=f(3.5)*(m0+50*f(.12671)*force)
end=f(1.335)*err+interp
upper("interpolated error / tau^4",end,16)
assert err<f(1e-9) and end<f(3.5e-11)
# y derivative and the terminal section. Bound the Jacobians by Euclidean norms.
assert f(.006)+f(.000001)+3*H<f(.016)
assert f(6.125)+f(.073)-H>f(6.18) and f(6.125)+f(.105)+H<f(6.24)
velocity=sq(sum(f(i)**2 for i in [.00141,.00571,.00071,.07301,.00071]))
out=f(3.5e-11)*(1+velocity/f(.0439))
assert out<f(1e-10)
# Flattened state at y=0 with x,u,alpha,v,E.
x,u,A,v,Ec=map(f,[.0491,.0351,.0041,.0027,.0011])
assert (1+A)**2+(x*x+u*u)/f(.497)<f(1.01)**2 and (1+Ec)**2+v*v/f(.497)<f(1.01)**2
assert (1-A)>f(.99)
Rn=Sn=f(1.05)
assert ((1+A)**2+(x*x+u*u)/f(.497)**2)<(Rn*f(.99))**2
Ln=Rn
# J=(U/(R+A)+V/(S+E))/L
num=(x*x+u*u+v*v)/f(1.98)
jn=((2*sq(x*x+u*u)+2*v)/f(1.98)+num*(Rn+1)/f(1.98))/f(.99)+num*Ln/f(.99)**2
assert jn<f(.08)
assert Q(.05575)-Q(.0027)-Q(.0027)*f(.0003)>f(.052)
da=jn*out/(f(.051)*Q(.0027))
db=(2*Rn+f(.02)*Ln/f(.99))*out/(4*f(.99)*Q(.00098))
hr=Rn*out/f(.99)**2
dz0=(1+u*Rn/f(.99))*out/f(.99)+Q(.00153769)*da
dz1=(1+v*Rn/f(.99))*out/f(.99)+Q(.0114)*H*hr
for name,z,cap in zip(['da','db','hr','z0','z1'],[da,db,hr,dz0,dz1],[1.3e-7,1.3e-7,4e-10,4e-10,2e-10]):
    upper(name+' / tau^4',z,16)
    assert z<f(cap)
# Cauchy bounds. The p Taylor center has modulus below .008.
assert 1/f(.991)**2<f(1.03)
assert f(3e-9)/f(.044)<f(8e-8) and f(3e-9)/f(.17)<f(2e-8)
S=Q(.00053)
X=Q(.000135)
Y=Q(.00023)
xi=X/(S*f(.991))
eta=Y/S
mu=Q(.136)*H**2/(S*f(.991))
nu=f(.00072)*H/S
l=H/Q(.0036)
p=xi+mu
q=eta+nu
assert max(p,q,l)<f(.48)
assert l*l < f(.54)**2*(1-l*l)
# Sum of squares of weights after dropping terms of tau-degree 0,1,2.
s=1/((1-p*p)*(1-q*q)*(1-l*l))-1-p*p-q*q-l*l-p**4-q**4-p*p*q*q
s+=mu*mu+(p*p-xi*xi)**2+(q*q-eta*eta)**2+(p*q-xi*eta)**2
upper("Hardy tail factor",sq(s))
assert 0<s<f(.6)**2
ra,rb,rh=map(f,[.000071,.000049,.000037])
assert rh/H<f(.024) and f(.000029)/H>f(.015)
assert Q(.098)>Q(.007) and (Q(.098)+Q(.007))*H+rh<1
# Shift the center to the output. All slopes and increments include remainders.
gap=ra/f(.05)+rb/f(.20)
errU=f(1.59e-6)*(f(.000024)+f(.6)*f(1.8e-7)+f(1.3e-7))+f(5.1e-7)*(f(.0000015)+f(.6)*f(3e-7)+f(1.3e-7))
errU+=f(1.23e-6)*gap**2/(1-gap)
errC=ra*(f(.00057)+f(1.7e-6)/f(.005))+rb*(f(2e-8)+f(1.7e-6)/f(.02))
err0=sq(s)*f(6.2e-10)+f(4e-10)+errU+Q(.136)*H**2*(2+rh)*rh
err1=sq(s)*f(6.9e-10)+f(2e-10)+H*(errC+f(.00072)*rh)
upper("D0 error",err0,16);upper("D1 error",err1,16)
assert err0<f(9.5e-10) and err1<f(9e-10)
# Movement of quadratic and cubic coefficients.
L=f(.000161);N=f(.000274)
dg=f(.0781)*ra+f(.0018)*rb+f(7e-6)*gap
dj=f(.0271)*ra+f(.00055)*rb+f(6.1e-6)*gap
cost=dg*L**2+dj*N**2+H*L*N*(f(.149)*ra+f(3.14)*rh)
cost+=gap*sum(f(k)*L**(3-i)*N**i for i,k in enumerate([.26,.038,.16,.027]))
upper("moving energy / tau^4",cost,18)
assert cost<f(4e-13)
# Lower bound for the new energy including the image and the switching region.
rad=Q(.000165)
assert L/sq(1-rh)<f(.00017) and N/sq(1-rh)<f(.00028)
assert L<(1-rh)*f(.00017) and N<(1-rh)*f(.00028)
mix=f(3.14)*H/2
assert f(1.590)-mix-f(16.4)*f(.00017)-f(.04)*f(.00028)>f(1.58)
assert f(.540)-mix-f(16.7)*f(.00017)-f(.03)*f(.00028)>f(.533)
assert rad**2<min(f(1.58)*X**2,f(.533)*Y**2)
switch=f(.00169)
assert switch*(1-f(.024)*switch)>f(.0016899)
assert Q(.00168995)-Q(.00000006)<f(.0016899)<switch<Q(.00168995)+Q(.00000006)
assert Q(.006756)/4<switch
# Coefficients before switch are evaluated at the same slow point and step.
x0=sq(Q(.00015)**2/f(1.56))
y0=sq(Q(.00015)**2/f(.51))
assert x0<f(.000121) and y0<f(.000211)
x1=x0+f(7e-9);y1=y0+f(4e-9)
assert x1<f(.00013) and y1<f(.00022)
# Bound componentwise change of coefficients first, then translate the center.
c0=f(.00017)*x0**2+f(.00008)*y0**2+f(.000014)*x0*y0+f(.15)*(x0+y0)**3
assert 2*f(1.76)*x1+f(.006)*y1+3*17*(x1+y1)**2<f(.001)
assert 2*f(.60)*y1+f(.006)*x1+3*17*(x1+y1)**2<f(.001)
init=Q(.00015)**2+c0+f(.001)*f(11e-9)
assert f(.0016899)/H>f(.994)
assert init<rad**2*f(.994)
upper("entry energy",init/f(.994))
assert x1*1000<996*X and y1*1000<996*Y and f(.996)**2<f(.994)
# Uniform real boxes and slow edges including all uncorrected endpoints.
am,bm=f(.93),f(.78)
assert am+ra<f(.95) and bm+rb<f(.80)
m0,m1=Q(.05575),Q(.50165)
s0,s1=Q(.0027),Q(.00098)
assert Q(.925)-Q(.026)<f(.90) and Q(.925)+Q(.026)>am
assert Q(.775)-Q(.026)<f(.75) and Q(.775)+Q(.026)>bm
rmin,rmax,cmin,cmax=map(f,[.05326,.05824,.50089,.50241])
dj=Q(.03965)*H*f(.00045);dc=Q(.013)*H*f(.00045)
assert min(rmin**2-(m0-s0*am)**2,(m0+s0*am)**2-rmax**2)>2*dj
assert min(cmin-m1+s1*bm,m1+s1*bm-cmax)>dc
assert min((m0-s0*f(.9))**2-rmin**2,rmax**2-(m0+s0*f(.9))**2)>2*(dj+f(8e-9))
assert min(cmin*-1+m1-s1*f(.75),cmax-m1-s1*f(.75))>dc+f(5e-8)
assert 2*dj<min(rmin**2-(m0-Q(.00255))**2,(m0+Q(.00255))**2-rmax**2)
assert dc<min(cmax*-1+m1+Q(.00078),cmin-m1+Q(.00078))
assert Q(.031998186495)-Q(.00153769)-f(1.23e-6)-X>f(.030)
assert Q(.031998186495)+Q(.00153769)+f(1.23e-6)+X+Q(.136)*H**2<f(.035)
assert (f(.00072)+Q(.0114))*H+N<f(.00045)
# Transition from turn count to integer time. Same constants as transport.
T0=25000000
assert f(6.24)**2*(5510+f(.0078)*(T0+1))<3800**2
assert f(.999975)**2>f(.99994) and f(1.000025)**2<f(1.00006)
assert f(.02999)/f(6.24)>f(.00478) and f(.0481)/f(6.18)<f(.0078)
assert 2*f(.024)/(1-f(.024)*f(.01352))**2<f(.0481)
print("Checked scalar inequalities through the switching section, all edges and variable turn lengths.")
