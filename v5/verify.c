// cc -std=c11 -O2 -fno-fast-math verify.c -lm -o verify
// Run with ./verify [max_rounds] [a b]. All signs refer to the row payoff.
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <inttypes.h>
typedef long double F;
typedef struct { F x,y; } Pair;
static F norm(Pair q) { return sqrtl(q.x*q.x+q.y*q.y); }
static F strat(Pair q) { return q.x+q.y ? q.x/(q.x+q.y) : .5L; }
static Pair rm(Pair q,F x,F z,int *cut) {
    q.x += (1-x)*z; q.y -= x*z;
    if(q.x<0 || q.y<0) *cut=1;
    q.x=fmaxl(q.x,0); q.y=fmaxl(q.y,0);
    return q;
}
static F f(F a) { return a*a+(1-a)*(1-a); }
static F gap(F X,F Y,F a,F b){return fmaxl(-a*Y,(1-a)*Y)+fmaxl(b*X,(b-1)*X);}
static void run(F a,F b,int64_t N){
    Pair P={0,0},Q={0,0};
    F fa=f(a),fb=f(b),A=sqrtl(fa),B=sqrtl(fb);
    F al=2*fa-.75L,be=2*fb-.75L,e=1/(3+al+be);
    F X=0,Y=0,L=0,M=0;
    int64_t last=0;
    for(int64_t t=1,next=10;t<=N;t++){
        F x=strat(P),y=strat(Q),u=x-a,v=y-b;
        X+=u;Y+=v;L+=t*u;M+=t*v;
        if(t==next||t==N){
            F R=norm(P),S=norm(Q),H=A*R+B*S,Tp=powl(t,e);
            F J=(R*u*u/(fa*A)+S*v*v/(fb*B))/2;
            F K=J*powl(R,al)*powl(S,be);
            F D=powl((3+al+be)*4*fa*fa*fb*fb*K*powl(2*A,al)*powl(2*B,be),e);
            F C=gap(-(2*b-1)/(2*fb),(2*a-1)/(2*fa),a,b)*D;
            printf("%.5Lf,%.5Lf,%" PRId64 ",%.8Lf,%.9Lf,%.9Lf,%.9Lf,%.9Lf,%.9Lf,%.9Lf,%.9Lf,%.9Lf,%.9Lf,%" PRId64 "\n",a,b,t,e,gap(X,Y,a,b),2*gap(L,M,a,b)/(t+1),H/Tp,H?A*R/H:0,K,D,gap(X,Y,a,b)/Tp,2*gap(L,M,a,b)/((t+1)*Tp),C,last);
            if(next<=INT64_MAX/10) next*=10;
        }
        int cut=0;
        P=rm(P,x,v,&cut); Q=rm(Q,y,a-strat(P),&cut);
        if(cut) last=t;
    }
}
int main(int argc,char **argv){
    int64_t n=argc>1?atoll(argv[1]):1000000;
    if(n<=0||n>10000000000LL||(argc!=1&&argc!=2&&argc!=4))return 2;
    puts("a,b,T,delta,TG1,TGt,L_scaled,row_share,K_proxy,D_proxy,G1_scaled,Gt_scaled,C_proxy,last_cut_before_T");
    if(argc==4)run(strtold(argv[2],0),strtold(argv[3],0),n);
    else {run(.25L,.25L,n);run(.20L,.30L,n);run(.50L,.25L,n);run(.35L,.65L,n);run(.5L,.5L,n);}
}
