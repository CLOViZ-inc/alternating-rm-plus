"""Global drift check without assuming absence of clipping. No third-party modules."""
from decimal import Decimal as D, getcontext
from itertools import product
getcontext().prec=85
def root(x):
    return (x*x+(1-x)**2).sqrt()
def integral(i,x):
    # Integrate (x-i)^2 / (x^2+(1-x)^2)^(3/2) from i to x.
    j=2*i-1
    def primitive(t):
        d=(1+t*t).sqrt()
        return ((t+d).ln()+((j*j-1)*t+2*j)/d)/(2*D(2).sqrt())
    return primitive(2*x-1)-primitive(j)
def half(i,x,R):
    return R*(root(i)-(i*x+(1-i)*(1-x))/root(x))
def energy(a,b,x,y,R,S):
    main=half(a,x,R)+half(b,y,S)+(x-a)*(y-b)/2
    corr=(root(b)*(2*b-1)*R/S*integral(a,x)-root(a)*(2*a-1)*S/R*integral(b,y))/2
    return main,main+corr
def step(x,R,v):
    p=x*R/root(x)+(1-x)*v
    q=(1-x)*R/root(x)-x*v
    e1=max(D(0),-p)
    e2=max(D(0),-q)
    p+=e1
    q+=e2
    return p/(p+q),(p*p+q*q).sqrt(),e1,e2
def check(a,b,x,y,R,S):
    u,v=x-a,y-b
    X,r,e1,e2=step(x,R,v)
    Y,s,e3,e4=step(y,S,a-X)
    m=min(a,b,1-a,1-b)
    E=e1+e2+e3+e4
    cost=a*e1+(1-a)*e2+b*e3+(1-b)*e4
    H,F=energy(a,b,x,y,R,S)
    K,G=energy(a,b,X,Y,r,s)
    err=abs((K-H)-(root(a)*(r-R)+root(b)*(s-S)-(v*(X-x)+(X-a)*(y-Y))/2-cost))
    assert cost>=m*E-D('1e-65') and err<D('1e-56')
    L=root(a)*R+root(b)*S
    rem=(G-F+m*E)/((u*u+v*v)/L**2+E/L)
    return int(E>0),err,rem
for d in [2,5,9]:
    n=active=0
    mx=err=D(0)
    scale=D(10)**d
    for a,b in [('.25','.25'),('.5','.499'),('.02','.83')]:
        a,b=D(a),D(b)
        def values(t):
            return [D(0),D(1),1/scale**2,1-1/scale**2,t,t+D('1e-17'),D('.35'),D('.7')]
        for x,y,ratio in product(values(a),values(b),[D('.1'),D(1),D(10)]):
            if x==a and y==b:continue
            c,e,h=check(a,b,x,y,scale,scale*ratio)
            n+=1;active+=c;mx=max(mx,h);err=max(err,e)
    print('base length',scale,'checks',n,'clipped',active,'max absolute energy error',f'{err:.3E}','max positive rescaled upper residual',f'{mx:.6g}')
