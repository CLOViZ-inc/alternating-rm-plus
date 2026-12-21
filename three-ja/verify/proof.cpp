#include "poly.hpp"
// Exact division by h by binomial expansion of the time shift.
using Poly=array<P,3*N+1>;
Poly mul(const Poly&x,const Poly&y,int a=N,int b=N){
 Poly z;for(int i=0;i<=a;i++)for(int j=0;j<=b;j++)z[i+j]=z[i+j]+x[i]*y[j];return z;
}
Poly padd(const Poly&x,const Poly&y,int n=N,double s=1){
 Poly z;for(int i=0;i<=n;i++)z[i]=x[i]+s*y[i];return z;
}
Poly scale(P f,const Poly&x,int n=N){
 Poly z;for(int i=0;i<=n;i++)z[i]=f*x[i];return z;
}
double bound(const Poly&x){
 double a=0;for(int i=3*N;i>=0;i--)a=up(a*.185+x[i].mag());return a;
}
double defect(const Path&z){
 Poly p[6],d[6],q[6];
 P w[N+1];w[0]=1;for(int i=1;i<=N;i++)w[i]=h*w[i-1];
 for(int k=0;k<6;k++)for(int i=0;i<=N;i++){
   p[k][i]=z[i][k];
   for(int j=i+1;j<=N;j++)d[k][i]=d[k][i]+double(bin(j,i))*z[j][k]*w[j-1-i];
   q[k][i]=p[k][i]+h*d[k][i];
 }
 auto D=padd(p[2],scale(par_d,p[1])),D1=padd(q[2],scale(par_d,q[1]));
 auto R=mul(D,p[5]),R1=mul(D1,p[5]);
 auto xy=mul(p[0],p[3]),uv=mul(p[1],p[4]);
 auto xy1=mul(q[0],p[3]),uv1=mul(q[1],p[4]);
 double a=bound(padd(mul(p[5],d[0]),p[3],2*N,-1))/.98;
 double b=bound(padd(padd(mul(R,d[1],2*N),mul(p[2],p[4]),3*N,-2),scale(par_d,xy,2*N),3*N))/.88;
 double c=bound(padd(scale(par_c,mul(R,d[2],2*N),3*N),padd(xy,uv,2*N,2),3*N))/.43;
 double f=bound(padd(mul(D1,d[3]),q[0],2*N))/.9;
 double g=bound(padd(mul(D1,d[4]),q[1],2*N,2))/.9;
 double k=bound(padd(scale(1-par_c,mul(R1,d[5],2*N),3*N),padd(xy1,uv1,2*N,2),3*N,-1))/.43;
 return up(sqrt(a*a+b*b+c*c+f*f+g*g+k*k));
}
double jump(const Path&z,const Path&t,int k){
 double r=0;
 for(int j=N;j>=k;j--)r=up((k==2?2:6)*bin(j,k)*size(sub(eval(z,dt,j),t[j]))+.004*r);
 return r;
}
#include "estimate.hpp"

double expo(double x){
 assert(x>0&&x<.5);
 double y=up(1/(1-x/256));
 for(int i=0;i<8;i++)y=up(y*y);
 return y;
}
#include "output.hpp"
double norm6(BB v){double r=0;for(auto &x:v)r+=x.mag()*x.mag();return up(sqrt(r));}
int main(){
 setbuf(stdout,nullptr);
 setup();params(); auto a=initial();printf("init %.10g\n",uncertainty(a));Path z=predict(a);
 double m=0,ex=1,dm=0,eps=uncertainty(a),j2=0,j3=0,m4=0,mm=0;
 int count=0;
 for(int i=0;i<50;i++){
  count++;
  auto t=predict(eval(z,dt));double d=defect(z);dm=max(dm,d);
  local(z,i,.00001,true);
  double L=local(z,i,.00001);
  double Ld=local(z,i,i==0?.015:.00001);
  ex=up(ex*expo(.12671*Ld));eps=up(expo(dt*(L+.07))*(eps+d*dt*1.10)+1.e-14);
  mm=max(mm,norm6(rangeT(z,B(0,dt))));
  assert(norm6(rangeT(z,B(0,.132),1))<.4);
  if(i<49){j2=max(j2,jump(z,t,2));j3=max(j3,jump(z,t,3));}
  if(i%10==0||i==49)printf("i %d d %.6g L %.6g\n",i,d,L);
  if(i==0||i==49){
    m4=max(m4,fourth(z));
    for(auto f:rangeT(z,i==0?B(0,.004):B(.089,.016),1))printf(" f %g",f.mag());
    puts("");
    if(i==0)assert(norm6(rangeT(z,B(0,.004),1))<.1);
  }
  if(i==49){
    for(auto f:rangeT(z,B(.089,.016)))printf(" end [%.9g,%.9g]",f.lo(),f.hi());
    puts("");
    assert(dm<5.1e-12&&ex<3.5&&eps<1.55e-10);
    assert(maxC<4&&maxJ<.5&&j2<1.e-12&&j3<3.e-12&&m4<.045&&mm<2);
    finish(z,2.6e-10);
  }
  m+=d*dt;z=t;
 }
 assert(count==50);
 printf("sum %.9g max %.9g exp %.9g eps %.9g\n",m,dm,ex,eps);
 printf("maxC %.8g maxJ %.8g j2 %.8g j3 %.8g m4 %.8g mm %.8g\n",maxC,maxJ,j2,j3,m4,mm);
 return fflush(stdout)!=0;
}
