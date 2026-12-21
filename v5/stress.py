"""One-step adversarial checks. Decimal only; does not prove Taylor bounds."""
from decimal import Decimal as D, getcontext
from itertools import product
getcontext().prec=100
def f(x): return x*x+(1-x)*(1-x)
def h(x): return f(x)*f(x).sqrt()
def m(x): return (2*x-1)/f(x)
def norm(p,q): return (p*p+q*q).sqrt()
def coeff(a): return 1/f(a)+3*m(a)*m(a)/2
def upd(x,R,z):
    p,q=x*R/f(x).sqrt(),(1-x)*R/f(x).sqrt()
    r,s=p+(1-x)*z,q-x*z
    P,Q=max(r,0),max(s,0)
    d=P*P+Q*Q-p*p-q*q
    w=z*(P-x*(P+Q))
    tol=D('1e-82')*(1+R*R)
    if min(w,d-w,2*w-d)<-tol: raise AssertionError((w,d))
    return P/(P+Q), norm(P,Q),r<0 or s<0
def H(a,x,R):
    return R*(f(a).sqrt()-(a*x+(1-a)*(1-x))/f(x).sqrt())
def F(a,x,t):
    j=(1-2*x)*f(x).sqrt()
    return (f(a).sqrt()*f(x)/(1+(1+f(x)*t*t).sqrt())-h(x)/(2*(1+j*t)))/h(a)
def vals(a,b,x,y,R,S):
    p,q=(h(a)/R).sqrt(),(h(b)/S).sqrt()
    U,V=(x-a)/p,(y-b)/q
    k=p*q
    M,N=m(a)*p,m(b)*q
    A=(k*M+N)/(2*(3-k*k))
    G=(k*N-M)/(2*(3-k*k))
    E=(M/2+3*k*A+3*G)/2
    J=(3*A+3*k*G-N/2)/2
    cubic=k*(A*U**3+E*U**2*V+J*U*V**2+G*V**3)
    energy=H(a,x,R)+H(b,y,S)+(x-a)*(y-b)/2
    r2=U*U+V*V
    da,db=coeff(a)*p*p,coeff(b)*q*q
    psi=k*((da*U*V**3-db*U**3*V)/4+3*M*N*U*U*r2/2)/r2
    quart=k*k*(-(da+db)*U*U*V*V+3*M*N*U*V*r2)/2
    return energy,energy+cubic,psi,quart
def test(a,b,R,S,i,j,scale):
    x,y=a+i*scale,b+j*scale
    X,r,c=upd(x,R,y-b)
    Y,s,d=upd(y,S,a-X)
    assert not (c or d)
    H0,J0,P0,Q0=vals(a,b,x,y,R,S)
    H1,J1,P1,_=vals(a,b,X,Y,r,s)
    p,q=(h(a)/R).sqrt(),(h(b)/S).sqrt()
    k=p*q
    V,W=(y-b)/q,(X-a)/p
    rhs=k*k*(V*V*F(a,x,(y-b)/R)+W*W*F(b,y,(a-X)/S))
    exact=abs(H1-H0-rhs)
    assert exact < D('1e-77')
    rr=((x-a)/p)**2+V*V
    om=k+(p+q)*rr.sqrt()
    dr,ds=(r/R).ln(),(s/S).ln()
    drift=(J1/J0).ln()+(2*f(a)-D('.75'))*dr+(2*f(b)-D('.75'))*ds-P1+P0
    return exact,abs(J1-J0-Q0)/(k*k*(p+q)**2*rr**2*om),abs(drift)/(k*k*(p+q)**2*rr*om)
cases=clips=0
for x,R,z in product([D(n)/100 for n in range(101)],map(D,['.0001','.5','1','1000000']),[D(n)/10 for n in range(-10,11)]):
    *_,c=upd(x,R,z)
    clips+=int(c)
    cases+=1
print('projection checks, active cuts:',cases,clips)
for name in ['near resonance','unbalanced','large','medium']:
    results=[]
    for (a,b),i,j,l in product([('.25','.25'),('.2','.3'),('.5','.25'),('.77','.23')],range(-2,3),range(-2,3),[5,8,11]):
        if not i and not j:continue
        a,b=D(a),D(b)
        R,S={'near resonance':(D('.5'),h(a)*h(b)/(D('.5')*D('2.99999'))),
             'unbalanced':(D(1),D('1e6')),'large':(D('1e5'),D('2e5')),
             'medium':(D(10),D(13))}[name]
        results.append(test(a,b,R,S,i,j,D(10)**-l))
    print(name,len(results),'max |exact residual|, scaled quartic and log residuals:',
          *(f'{max(z):.4E}' for z in zip(*results)))
