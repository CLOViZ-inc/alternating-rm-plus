"""Independent full-payoff updates in Decimal, plus cross-checks against CSV."""
from decimal import Decimal as D, getcontext
import csv,sys
from pathlib import Path
getcontext().prec = 60
def dot(x,y):
    return x[0]*y[0]+x[1]*y[1]
def apply(A,y):
    return tuple(dot(row,y) for row in A)
def normalize(q):
    return tuple(t/sum(q) for t in q) if sum(q) else (D('.5'),)*2
def update(q,x,w):
    avg=dot(x,w)
    return tuple(max(D(0),i+(j-avg)) for i,j in zip(q,w))
def check(A,baseline):
    B=tuple(tuple(-z for z in col) for col in zip(*A))
    p=q=(D(0),)*2
    sums=[D(0)]*8
    worst=D(0)
    for t in range(1,10001):
        x,y=normalize(p),normalize(q)
        for i,val in enumerate(x+y):
            sums[i]+=val
            sums[4+i]+=t*val
        if t in baseline:
            for i,key,w in [(0,'TG1',D(1)),(4,'TGt',D(2)/(t+1))]:
                gap=w*(max(apply(A,sums[i+2:i+4]))+max(apply(B,sums[i:i+2])))
                err=abs(gap-D(baseline[t][key]))
                worst=max(worst,err)
                if err>D('1e-7'): raise AssertionError((t,key,err))
        p=update(p,x,apply(A,y))
        q=update(q,y,apply(B,normalize(p)))
    assert set(baseline).issuperset({10,100,1000,10000})
    return worst
rows=list(csv.DictReader((Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("trajectories.csv")).open()))
assert len(rows)==35
for a,b in sorted(set((D(r['a']),D(r['b'])) for r in rows)):
    A=tuple(tuple((i-a)*(j-b) for j in (1,0)) for i in (1,0))
    base={int(r['T']):r for r in rows if D(r['a'])==a and D(r['b'])==b}
    print(a,b,'max_abs_TG_difference_vs_rounded_csv',f'{check(A,base):.4E}')
