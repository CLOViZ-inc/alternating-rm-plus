#include "input.hpp"
#include "poly.hpp"
constexpr double S=.00053,HH=.0036,H0=.00170,rad=.000165,rx=.000135,ry=.00023;

P data0[5][7][7][7],coeff[5][7][7][7];
double rem[5];
void readfile(){
 for(int i=0;i<Size;i++){
   Row row(cin);int n[5];
   for(int j=0;j<5;j++){n[j]=((id[i]>>(3*j))&7); row.key(n[j]);}
   for(int k=0;k<5;k++)
      data0[k][n[3]][n[4]][n[2]].a[idx[n[0]+8*n[1]]]=row.number();
   row.end();
 }
 Row row(cin);
 for(int k=0;k<5;k++){rem[k]=row.number();assert(rem[k]>0);}
 row.end();done(cin);
 double cap[]={1.8e-7,3.e-7,6.2e-10,6.9e-10,1.2e-9};
 for(int i=0;i<5;i++)assert(rem[i]<cap[i]);
}
void show(const char*label,P v){printf("%s [%.8g,%.8g] r=%.6g\n",label,v.low(),v.high(),v.r);}
P mon(int i){return var(i,0,1);}
P power(P x,int n){P r=1;while(n--)r=r*x;return r;}
P derv(P x,int k){
 P p;
 for(int i=1;i<Size;i++){
   int n=(id[i]>>(3*k))&7;
   if(n)p.a[idx[id[i]-(1<<(3*k))]]=x.a[i]*n;
 }
 p.r=up(6*x.mag()*EPS);return p;
}
P shift(int k,int i,int j,int m,P y){
 P r;
 for(int n=6-j-m;n>=i;n--)r=r*y+double(bin(n,i))*data0[k][n][j][m];
 return r;
}
P co(int k,int i,int j,int m){
 return coeff[k][i][j][m]+err(up(rem[k]*1.03));
}
P calcU(){
 P u;
 for(int i=0;i<10;i++)u=(u-3.0*shift(3,0,0,0,u*inv(P(S)))).strip();
 P ut=u+err(3.e-9);
 P z=ut*inv(P(S));assert(z.mag()<.008);
 P res=shift(3,0,0,0,u*inv(P(S)))+err(rem[3]);
 P lips=1-3*(shift(3,1,0,0,z)+err(rem[3]*1.02))*inv(P(S));
 show("v-root",u);show("res",res);show("lip",lips);
 P rev=shift(2,0,0,0,z)+err(rem[2]);
 P mono=shift(3,1,0,0,err(.02))+err(rem[3]*1.03);
 show("rev",rev);show("mono",mono);
 assert(rev.mag()<.02*S&&mono.low()>.00016);
 assert(lips.mag()<.05&&3*res.mag()+lips.mag()*3e-9<2.9e-9&&ut.mag()<1.23e-6);
 for(int k=0;k<5;k++)for(int i=0;i<=6;i++)for(int j=0;j<=6-i;j++)for(int m=0;m<=6-i-j;m++)
    coeff[k][i][j][m]=shift(k,i,j,m,z);
 return ut;
}
P mono(P x,P y,int i){return power(x,3-i)*power(y,i);}
P binary(P x,P y,P m,P n,P p){return x*x*m+x*y*n+y*y*p;}
using Four=array<P,4>;
Four cubic(P a,P b,P c,P d,P g,P j,P Q[2][3]){
 // Compute cubic coefficients by convolution in two homogeneous variables, preserving the parameters.
 P M[2][2]={{a,b},{c,d}};
 P B[4][5];
 for(int i=0;i<=3;i++){
   for(int mask=0;mask<8;mask++){
     P v=1;int k=0;
     for(int r=0;r<3;r++){
        int y=(mask>>r)&1;k+=y;v=v*M[r<i][y];
     }
     B[k][i]=B[k][i]+v;
   }
   B[i][i]=B[i][i]-1;
 }
 for(int k=0;k<2;k++)for(int s=0;s<2;s++)for(int i=0;i<3;i++)B[s+i][4]=B[s+i][4]-2*(k?j:g)*M[k][s]*Q[k][i];
 for(int i=0;i<4;i++){
   int r=i;for(int k=i+1;k<4;k++)if(abs(B[k][i].mid())>abs(B[r][i].mid()))r=k;
   if(i!=r)for(int j=0;j<=4;j++)swap(B[i][j],B[r][j]);
   P z=B[i][i];P mult=z.mid()>0?inv(z):-inv(-z);
   for(int k=i;k<5;k++)B[i][k]=B[i][k]*mult;
   for(int j=0;j<4;j++)if(i!=j){P t=B[j][i];for(int k=i;k<5;k++)B[j][k]=B[j][k]-t*B[i][k];}
 }
 return {B[0][4],B[1][4],B[2][4],B[3][4]};
}
// Coefficients in powers of the shrinking radius parameter.
struct Expansion{P t[26];};
Expansion expand(int k,P X,P Y,P cx,P cy,P h){
  Expansion E{};
  for(int i=0;i<=6;i++)for(int j=0;i+j<=6;j++)for(int m=(k==0||k==1||k==4)?1:0;i+j+m<=6;m++){
   for(int ix=0;ix<=i;ix++)for(int iy=0;iy<=j;iy++){
     int deg0=i+j+2*m+3*ix+iy;
     P term=double(bin(i,ix)*bin(j,iy))*coeff[k][i][j][m];
     for(int q=0;q<i-ix;q++)term=term*X;
     for(int q=0;q<ix;q++)term=term*cx;
     for(int q=0;q<j-iy;q++)term=term*Y;
     for(int q=0;q<iy;q++)term=term*cy;
     for(int q=0;q<m;q++)term=term*h;
     E.t[deg0]=E.t[deg0]+term;
   }
  }
  return E;
}
P discard(const Expansion&E,int k){
  P v;
  for(int i=24;i>=k;i--)v=v*mon(2)+E.t[i];
  return v;
}
P part(P x,int dim,double m,double width){
  assert(abs(m)+width<=1&&width>0);
  P t=err(x.r);
  for(int i=0;i<Size;i++){
    int n=(id[i]>>(3*dim))&7;
    for(int j=0;j<=n;j++){
      double s=x.a[i]*bin(n,j);
      for(int k=0;k<n;k++)s*=k<j?width:m;
      t.a[idx[id[i]-((n-j)<<(3*dim))]]+=s;
    }
  }
  t.r=up(t.r+EPS*x.mag());return t;
}
#include "bridge.hpp"
int main(){
 setup();readfile();auto U=calcU();
 P si=inv(P(S)),hi=inv(P(HH));
 P a=co(2,1,0,0)*si,b=co(2,0,1,0)*si,c=co(3,1,0,0)*si,d=co(3,0,1,0)*si;
 show("a",a);show("b",b);show("c",c);show("d",d);
 P Q[2][3];
 for(int i=0;i<2;i++)for(int j=0;j<3;j++){
    P z=co(i+2,2-j,j,0)*si*si;show("Q",z);Q[i][j]=z;
 }
 P g=5*c,j=-5*b;
 auto K=cubic(a,b,c,d,g,j,Q);
 for(auto v:K)show("K",v);
 P F[2]={co(0,0,0,1)*hi,co(1,0,0,1)*hi};
 P Da=derv(U,0)+err(8e-8),Db=derv(U,1)+err(2.e-8);
 show("Da",Da);show("Db",Db);
 P C1=(co(2,0,0,1)*hi-Da*F[0]-Db*F[1])*inv(-b);
 show("C1",C1);
 bridge(U,C1,g,j,K);
 assert(g.low()>1.590&&g.high()<1.76&&j.low()>.540&&j.high()<.60);
 assert(a.low()>.97&&a.high()<.99&&d.low()>.97&&d.high()<.99);
 assert(K[0].mag()<16.4&&K[1].mag()<.04&&K[2].mag()<16.7&&K[3].mag()<.03);
 assert(K[0].dev()<.26&&K[1].dev()<.038&&K[2].dev()<.16&&K[3].dev()<.027);
 assert(Da.mag()<1.59e-6&&Db.mag()<5.1e-7&&C1.mag()<.00072);
 assert(g.r<7e-6&&j.r<6.1e-6&&C1.r<1.7e-6);
 assert(derv(g,0).mag()<.0781&&derv(g,1).mag()<.0018);
 assert(derv(j,0).mag()<.0271&&derv(j,1).mag()<.00055);
 assert(derv(C1,0).mag()<.00057&&derv(C1,1).mag()<2e-8);
 for(auto v:F)show("F",v);
 P X=rx*mon(3),Y=ry*mon(4),t=mon(2);
 P cx=-.136*P(H0)*H0,cy=C1*H0;
 Expansion z[5];
 for(int i=0;i<5;i++)z[i]=expand(i,X*si,Y*si,cx*si,cy*si,H0*hi);
 P Ra=discard(z[0],2)+err(.54*rem[0]+1.3e-7),Rb=discard(z[1],2)+err(.54*rem[1]+1.3e-7),Rh=discard(z[4],2)+err(.54*rem[4]+4e-10);
 show("Ra",Ra);show("Rb",Rb);show("Rh",Rh);
 show("Ra1",discard(z[0],3));show("Rb1",discard(z[1],3));
 assert(Ra.mag()<.000071&&Rb.mag()<.000049&&Rh.low()>-.000037&&Rh.high()<-.000029);
 assert(discard(z[0],3).mag()<.000024&&discard(z[1],3).mag()<.0000015);
 P L=a*X+b*Y,N=c*X+d*Y,Q0=binary(X,Y,Q[0][0],Q[0][1],Q[0][2]),Q1=binary(X,Y,Q[1][0],Q[1][1],Q[1][2]);
 P D0=discard(z[2],3)-cx*t+err(9.5e-10);
 P D1=discard(z[3],3)+err(9.0e-10);
 show("D0",D0);show("D1",D1);
 P Z=Q0+t*D0,W=Q1+t*D1;
 P L1=L+t*Z,N1=N+t*W;
 P V=g*(2*L*D0+Z*Z)+j*(2*N*D1+W*W)+(P(2.985)+.148*mon(0))*H0*(L1*N1-X*Y);
 P Kterm;
 P u[2]={L,N},v[2]={Z,W};
 for(int k=0;k<4;k++){
  for(int mask=1;mask<8;mask++){
   P y=K[k];int degree=-1;
   for(int m=0;m<3;m++){
    if((mask>>m)&1){y=y*v[m<k];degree++;}
    else y=y*u[m<k];
   }
   Kterm=Kterm+y*power(t,degree);
  }
 }
 V=V+Kterm;show("V",V);
 P Ein=g*X*X+j*Y*Y+(P(2.985)+.148*mon(0))*H0*t*t*X*Y;
 for(int i=0;i<4;i++)Ein=Ein+t*K[i]*mono(X,Y,i);
 P decay=(.098+.007*mon(0))*H0;
 auto chk=V-P(rad)*rad*Rh+decay*(Ein-P(rad)*rad);
 show("crit",chk);
 assert(L1.mag()<.000161&&N1.mag()<.000274);
 P total=chk+err(4.e-13);show("with-motion",total);
 assert(total.high() < -4.e-13);
 show("L1",L1);show("N1",N1);
 P r=var(0,.05575,.0027);
 P vnew=discard(z[3],0)+err(rem[3]+3e-10)-.0114*P(H0)*t*t*(1+t*t*Rh);
 P vold=Y*t+(C1-.0114)*H0*t*t;
 P dv=(1+t*t*Rh)*vnew-vold;
 P JJ=.0027*Ra*(r+.5*.0027*t*t*Ra)-.03965*P(H0)*dv;
 P CC=.00098*Rb+.013*P(H0)*dv;
 show("dJ",JJ);show("dc",CC);
 assert(JJ.mag()<8.e-9&&CC.mag()<5.e-8);
 int checked=0,faceMask=0;
 for(int k:{-1,1}){ faceMask|=k<0?1:2;
  P eJ=-double(k)*part(JJ,0,k*.925,.026);
  show("Jedge",eJ);assert(eJ.low()>2.7e-9);checked++;
  P ec=-double(k)*part(CC,1,k*.775,.026);
  show("cedge",ec);assert(ec.low()>1.14e-8);checked++;
 }
 for(auto a:{g,j,C1})for(int n:{0,1})show("der",derv(a,n));
 assert(checked==4&&faceMask==3);
 printf("verified 4 sides and 1 transverse inequality including metric motion\n");
 return fflush(stdout)!=0;
}
