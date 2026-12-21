if not __debug__:raise SystemExit('optimization disabled')
from pathlib import Path
import subprocess,itertools
from fractions import Fraction as Q
def bin64(x):return Q(float.fromhex(x))
def chart():
    pool=set((i,j,k) for i,j,k in itertools.product(range(6),repeat=3) if i+j+k<=5)
    a=[Q(0)]*9
    for row in Path('chart.txt').read_text().splitlines():
        i,j,k,*b=row.split();i,j,k=map(int,(i,j,k))
        pool.remove((i,j,k));assert len(b)==9
        if i==j==0:
            for z,x in enumerate(b):a[z]+=(-1)**k*bin64(x)
    assert not pool
    return a
f,g,A,B,C,D,E,F,G=chart()
p=Q(-.031998186495)+f
c=Q(.50165);R=Q(.05575)
u=Q('-.03206535088054881');v=Q('-.00016214916886057745')
def energy(x,y):
    x-=p;y-=g
    return x*x*(A+D*x+E*y)+x*y*B+y*y*(C+F*x+G*y)-Q(.00015)**2
y=energy(u,v)
assert abs(u-Q(-.031998186495))<Q(.00015) and abs(v)<Q(.00022)
assert Q('-2e-16')<y<Q('-5e-17')
S=1<<144
def row(a):return f'{a*S//1} {-((-a*S)//1)}\n'
s=''.join(row(a) for a in (c,R,u,v))
t=subprocess.run(['./exit'],input=s,text=True,capture_output=True,check=True)
n,*z=map(int,t.stdout.split());assert len(z)==6 and 390<n<410
time,X,Y=[(Q(a,S),Q(b,S)) for a,b in zip(z[::2],z[1::2])]
assert 0<time[0]<=time[1]<Q(1,64)
for a,b in [X,Y]:assert a<=b and b-a<Q('1e-20') and abs(a)<Q('.04')
nu=energy(X[0],Y[0])
# Both partial derivatives of energy have absolute value < 2 in this box.
for a in [A,B,C]:assert abs(a)<2
for a in [D,E,F,G]:assert abs(a)<17
assert abs(p)<Q('.033') and abs(g)<Q('.001')
assert nu-4*Q('1e-20')>Q('1.6e-15')
print('tau',float(n/64+float(time[0])),'u,v',float(X[0]),float(Y[0]))
print('E - rho^2 initial',float(y),'returned',float(nu),'absolute interpolation of endpoint <=4e-20')
print('PASS limit map escapes interior point')
