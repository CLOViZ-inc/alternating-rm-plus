// Polynomials in five parameters with a uniform remainder on the complex unit polydisc.
#include <array>
#include <cmath>
#include <cfenv>
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <limits>
#ifdef NDEBUG
#error assertions required
#endif
#ifdef __FAST_MATH__
#error fast math forbidden
#endif
using namespace std;
constexpr int Dim=5,Deg=6,Size=462;
constexpr double EPS=1.e-12;
inline double up(double x){assert(x>=0&&x<1e40);return x*(1+EPS)+1.e-230;}
int degree_end[7]={1,6,21,56,126,252,462},deg[Size],id[Size],idx[32768];
int prod[Size][Size];
void setup(){
 static_assert(numeric_limits<double>::is_iec559&&numeric_limits<double>::digits==53);
 assert(fegetround()==FE_TONEAREST);
 volatile double z=numeric_limits<double>::min();assert(z/2>0);
 int n=0;
 for(int i=0;i<=Deg;i++){
  for(int k=0;k<32768;k++){
   int s=0;for(int l=0;l<5;l++)s+=(k>>(3*l))&7;
   if(s==i){deg[n]=s;id[n]=k;idx[k]=n++;}
  }
  assert(n==degree_end[i]);
 }
 for(int i=0;i<n;i++)for(int j=0;j<degree_end[Deg-deg[i]];j++)prod[i][j]=idx[id[i]+id[j]];
}
struct P{
 double a[Size]={},r=0;
 P(double x=0){a[0]=x;}
 double mid()const{return a[0];}
 double dev()const{double q=r;for(int k=1;k<Size;k++)q+=abs(a[k]);return up(q);}
 double mag()const{return up(abs(mid())+dev());}
 double low()const{return mid()-up(dev()+EPS*mag());}
 double high()const{return mid()+up(dev()+EPS*mag());}
 P strip()const{P x=*this;x.r=0;return x;}
};
P err(double a){P b;b.r=up(a);return b;}
P add(const P&x,const P&y,double s){
 P z;double t=0;
 for(int i=0;i<Size;i++){z.a[i]=x.a[i]+s*y.a[i];t+=abs(x.a[i])+abs(y.a[i]);}
 z.r=up(x.r+y.r+t*EPS);return z;
}
P operator+(const P&x,const P&y){return add(x,y,1);}
P operator-(const P&x,const P&y){return add(x,y,-1);}
P operator-(P x){for(auto&q:x.a)q=-q;return x;}
P operator*(const P&x,const P&y){
 P z;double m[7]={},n[7]={};
 for(int i=0;i<Size;i++){
   m[deg[i]]+=abs(x.a[i]);n[deg[i]]+=abs(y.a[i]);
   for(int j=0;j<degree_end[Deg-deg[i]];j++)z.a[prod[i][j]]+=x.a[i]*y.a[j];
 }
 double u=x.r,v=y.r,t=0;
 for(int i=0;i<=Deg;i++){u+=m[i];v+=n[i];for(int j=7-i;j<=Deg;j++)t+=m[i]*n[j];}
 z.r=up(t+u*y.r+v*x.r+EPS*u*v);return z;
}
P operator*(double x,const P&y){
 P z;for(int i=0;i<Size;i++)z.a[i]=x*y.a[i];z.r=up(abs(x)*(y.r+EPS*y.mag()));return z;
}
P operator*(const P&x,double y){return y*x;}
P inv(P x){
 assert(x.low()>1.e-6);
 P y(1/x.mid());for(int i=0;i<3;i++)y=(y*(2-x*y)).strip();
 y.r=up((1-x*y).mag()/x.low());return y;
}
P root(P x){
 assert(x.low()>1.e-6);
 P y(sqrt(x.mid()));for(int i=0;i<3;i++)y=(.5*(y+x*inv(y))).strip();
 assert(y.low()>1.e-6);y.r=up((x-y*y).mag()/y.low());return y;
}
P var(int k,double x,double r){P y(x);y.a[k+1]=r;return y;}
constexpr int N=15;
constexpr double dt=.125;
long long bin(int n,int k){long long z=1;for(int j=0;j<k;j++)z=z*(n-j)/(j+1);return z;}
using Vec=array<P,6>;
using Path=array<Vec,N+1>;
P par_r,par_c,par_d,h,ic,jc;
void params(){
 par_r=var(0,.05575,.0027);par_c=var(1,.50165,.00098);h=var(2,0,.0036);
 ic=inv(par_c);jc=inv(1-par_c);par_d=root(32*ic*inv(P(49)));
}
Vec initial(){
 P J=.5*par_r*par_r,u=var(0,-.031998186495,-.00153769)+var(3,0,.00053);
 P v=-.0114*h+var(4,0,.00053);
 P E=root(1-v*v*jc),F=J-v*v*inv(1+E),A=1-F*ic;
 return {root(F*(1+A)-u*u),u,A,0,v,E};
}
Vec eval(const Path&z,double t,int k=0){
 Vec a{};
 for(int i=N;i>=k;i--)for(int l=0;l<6;l++)a[l]=t*a[l]+double(bin(i,k))*z[i][l];
 return a;
}
double size(const Vec&v){double s=0;for(auto&q:v)s+=q.mag()*q.mag();return up(sqrt(s));}
double uncertainty(const Vec&v){double s=0;for(auto&q:v)s+=q.r*q.r;return up(sqrt(s));}
Vec strip(Vec x){for(auto&a:x)a.r=0;return x;}
Vec sub(Vec x,const Vec&y){for(int k=0;k<6;k++)x[k]=x[k]-y[k];return x;}
// Predict only. The certificate below does not rely on convergence of this solver.
using Ser=array<P,N+1>;
Path predict(Vec start){
 Path z{};z[0]=strip(start);
 P hp[N+1];hp[0]=1;
 for(int j=1;j<=N;j++)hp[j]=(h*hp[j-1]).strip();
 for(int iter=0;iter<7;iter++){
   Ser D,E,X,U,Y,V,re,rd,gr,rx,ru,ra,X1,U1,A1,D1,rr,rc;
   for(int i=0;i<N;i++){
     auto mul=[&](const Ser&a,const Ser&b){P t;for(int j=0;j<=i;j++)t=t+a[j]*b[i-j];return t.strip();};
     auto rec=[&](const Ser&a,Ser&b){if(!i)return inv(a[0]).strip();P t;for(int j=1;j<=i;j++)t=t+a[j]*b[i-j];return (-t*b[0]).strip();};
     auto [x,u,A,y,v,e]=z[i];
     D[i]=(A+par_d*u).strip();E[i]=e;X[i]=x;U[i]=u;Y[i]=y;V[i]=v;
     re[i]=rec(E,re);rd[i]=rec(D,rd);
     gr[i]=(mul(X,Y)+2*mul(U,V)).strip();
     rc[i]=mul(gr,rd);ra[i]=mul(rc,re);
     rx[i]=mul(Y,re);ru[i]=(2*mul(V,re)-par_d*ra[i]).strip();
     X1[i]=(x+h*rx[i]).strip();U1[i]=(u+h*ru[i]).strip();A1[i]=(A-h*ra[i]*ic).strip();
     D1[i]=(A1[i]+par_d*U1[i]).strip();rr[i]=rec(D1,rr);
     static Ser gc,gc1;
     gc[i]=(mul(X1,Y)+2*mul(U1,V)).strip();gc1[i]=mul(gc,rr);
     Vec f{rx[i],ru[i],-ic*ra[i],-mul(X1,rr),-2*mul(U1,rr),jc*mul(gc1,re)};
     for(int k=0;k<6;k++){
       P a=f[k];
       for(int j=i+2;j<=N;j++)a=a-double(bin(j,i))*hp[j-i-1]*z[j][k];
       z[i+1][k]=((1./(i+1))*a).strip();
     }
   }
 }
 return z;
}
