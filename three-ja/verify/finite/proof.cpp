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
 double a=0;for(int i=3*N;i>=0;i--)a=up(a*dt+x[i].mag());return a;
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
double jump(const Path&z,const Path&t){
 double r=0;
 for(int j=N;j>=0;j--)r=up(size(sub(eval(z,dt,j),t[j]))+H*r);
 return r;
}
#include "estimate.hpp"
#include "end.hpp"
double expo(double x){
 assert(x>0&&x<.5);
 double y=up(1/(1-x/256));
 for(int i=0;i<8;i++)y=up(y*y);
 return y;
}
int main(){
 setup();params();
 auto a=initial();
 printf("init %.9g\n",uncertainty(a));
 Path z=predict(a);double maxD=0,maxJ=0,total=0,ex=0,cap=0,base=0;
 for(int i=0;i<50;i++){
   double d=defect(z);maxD=max(d,maxD);
   Path t=predict(eval(z,dt));double j=jump(z,t);maxJ=max(j,maxJ);
   assert(d<5.5e-11&&j<5.8e-12);
   double L=local(z,i,i==0?.016:.0003);
   if(!i){
     auto start=rangeT(z,B(0,.028),1);for(auto&x:start)assert(x.mag()<.15);
   }
   if(!i)total=up((uncertainty(a)+.563*fourth(z)*H*H*H*H+1.8*H*1.06*d)/(.79));
   if(!i)base=up((uncertainty(a)+1.8*H*1.06*d)/.79);
   double g=up((dt+H)*L);ex+=g;
   cap=max(cap,up(total+(dt+H)*1.06*d));
   base=up(expo(g)*(base+(dt+H)*1.06*d)+j);
   total=up(expo(g)*(total+(dt+H)*1.06*d)+j);
   assert(total<.0002);
   if(i%10==0||i==49)printf("slab %d d %.8g jump %.8g L %.7g err %.8g\n",i,d,j,L,total);
   if(i==49){
     double e=up(.563*fourth(z)*H*H*H*H+1.335*total);
     double e0=up(1.335*base);
     printf("errors %.10g %.10g\n",e0,e);
     assert(e<7.36e-9&&e0<1.33e-9);
     assert(eval(z,.071)[3].low()>.0006&&eval(z,.097)[3].high()<-.00014);
     assert(rangeT(z,B(.085,.028))[0].lo()>.04);
     for(int j=1;j<=8;j++){
       part=j-1;
       double a=j*.125;
       finish(z,up(e0*(1-a*a*a*a)+a*a*a*a*e));
     }
     auto f=rangeT(z,B(.085,.028),1);
     auto y=eval(z,.08984375);
     auto combo=y[4]+1.4*y[3];
     printf("interpolation %.9g, y0 %.9g, v+1.4y %.9g, u0 [%.9g %.9g]\n",e,y[3].mag(),combo.mag(),y[1].low(),y[1].high());
     printf("derivatives y [%.8g %.8g] u %.8g combo %.9g\n",f[3].lo(),f[3].hi(),f[1].mag(),(f[4]+B(1.4)*f[3]).mag());
     for(double T:{.071,.097}){auto v=eval(z,T);printf("y(%.6f) %.9g %.9g\n",6.125+T,v[3].low(),v[3].high());}
   }
   z=t;
 }
 printf("peak %.8g %.8g logamp %.8g cap %.9g\n",maxD,maxJ,ex,cap);
 assert(facesChecked==112&&energyChecked==28&&rateChecked==28);
 printf("PASS finite band 1..7, no certification for bin 0\n");
 return fflush(stdout)!=0;
}
