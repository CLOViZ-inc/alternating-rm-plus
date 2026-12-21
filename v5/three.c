// Deterministic three-action checks. All payoffs and regrets updated in full.
#include <stdio.h>
#include <math.h>
typedef long double R;
#define FOR(i) for(int i=0;i<3;i++)
static R norm(const R *p){return sqrtl(p[0]*p[0]+p[1]*p[1]+p[2]*p[2]);}
static void play(R *x,const R *p){
    R s=p[0]+p[1]+p[2];
    FOR(i) x[i]=(s>0?p[i]/s:1.L/3);
}
static R upd(R *p,R *x,R *u){
    R a=x[0]*u[0]+x[1]*u[1]+x[2]*u[2];
    FOR(i) p[i]=fmaxl(0,p[i]+(u[i]-a));
    play(x,p);
    return a;
}
static R gap(R A[3][3],const R *X,const R *Y){
    R hi=-1.e30L,lo=1.e30L;
    FOR(i){
        R u=0,v=0;
        FOR(j){u+=A[i][j]*Y[j];v+=X[j]*A[j][i];}
        hi=fmaxl(hi,u);lo=fminl(lo,v);
    }
    return hi-lo;
}
static void run(int id){
    R A[3][3],a[3]={1.L/3,1.L/3,1.L/3},b[3];
    R delta=0;
    if(id<2){
        b[0]=1.L/3-(id==0?1.L/12:1.L/100);
        b[1]=b[2]=(1-b[0])/2;
        FOR(i)FOR(j) A[i][j]=((i==0)-a[0])*((j==0)-b[0])+(i*j?((i==j)?.5L:-.5L):0);
        delta=1/(3.5L+4.5L*(b[0]-a[0])*(b[0]-a[0]));
    }else{
        // The independent first two directions span the simplex tangent space.
        a[0]=.27L;a[1]=.35L;a[2]=1-a[0]-a[1];
        b[0]=.32L;b[1]=.29L;b[2]=1-b[0]-b[1];
        R D[2][2]={{1,(id-3)*.37L},{.19L,(id-1)*.64L}};
        FOR(i)FOR(j){
            A[i][j]=0;
            for(int k=0;k<2;k++)for(int l=0;l<2;l++)
                A[i][j]+=((i==k)-a[k])*D[k][l]*((j==l)-b[l]);
        }
    }
    R P[3]={0},Q[3]={0},x[3],y[3],X[3]={0},Y[3]={0},U[3]={0},V[3]={0};
    play(x,P);play(y,Q);
    int last=0;
    R old=0;
    for(int t=1,stop=10000;t<=10000000;t++){
        FOR(i){X[i]+=x[i]-a[i];Y[i]+=y[i]-b[i];U[i]+=t*(x[i]-a[i]);V[i]+=t*(y[i]-b[i]);}
        if(t==stop){
            R len=norm(a)*norm(P)+norm(b)*norm(Q);
            printf("%d,%d,%.10Lf,%.10Lf,%.10Lf,%.10Lf,%.10Lf,%d\n",id,t,len,old?log10l(len/old):0,delta,
                gap(A,X,Y),2*gap(A,U,V)/(t+1),last);
            old=len;stop*=10;
        }
        R r[3]={0},s[3]={0};
        FOR(i) FOR(j) r[i]+=A[i][j]*y[j];
        upd(P,x,r);
        FOR(i) FOR(j) s[j]-=x[i]*A[i][j];
        upd(Q,y,s);
        FOR(i) if(!P[i]||!Q[i]) last=t;
    }
}
int main(void){
    puts("id,T,L,decade_slope,delta_if_proved,TG1,TGt,last_boundary");
    for(int i=0;i<5;i++)run(i);
}
