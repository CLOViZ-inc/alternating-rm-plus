// Rigorous limiting return from a specified interior point. No external solver.
#include "base.hpp"
constexpr int N=16;
using V=array<I,6>;
using S=array<V,N+1>;
I cc,dd;
S poly(V x,int k){
 S a{};a[0]=x;
 for(int i=0;i<k;i++){
    auto m=[&](int u,int v){I q(0);for(int j=0;j<=i;j++)q=q+a[j][u]*a[i-j][v];return q;};
    I r=m(0,1)+2*m(2,3);
    V t{m(4,1)+dd*m(2,1),-m(5,0),2*m(4,3)-dd*m(0,1),-2*m(5,2),-r/cc,r/(1-cc)};
    for(int j=0;j<6;j++)a[i+1][j]=t[j]/(i+1);
 }
 return a;
}
int main(){
 // Binary64 constants converted by the integer checker before input.
 I x[4];
 for(int i=0;i<4;i++){Z l,h;assert(cin>>l>>h);x[i]=I(l,h);assert(h-l<=1);}
 cin>>ws;assert(cin.eof());
 auto [c,R,u,v]=x;
 assert((1000*c-501).lo>0&&(502-1000*c).lo>0);
 assert((1000*R-55).lo>0&&(56-1000*R).lo>0);
 assert((1000*u+33).lo>0&&(-32-1000*u).lo>0);
 assert((10000*v+2).lo>0&&(-1-10000*v).lo>0);
 cc=c;dd=root(I(32)/(49*c));
 I E=root(1-square(v)/(1-c)),A=(1-square(R)/2-(1-c)*E)/c;
 V z{root(c*(1-square(A))-square(u)),0,u,v,A,E};
 I step=I(1)/64,seg(0,step.hi);
 for(int n=0;n<410;n++){
   V b=z;
   for(auto&t:b)t=t+sym(I(1)/200);
   for(int rep=0;rep<3;rep++){
     V f=poly(b,1)[1];
     for(int i=0;i<6;i++){
        I t=z[i]+seg*f[i];if(!rep)assert(inside(t,b[i]));b[i]=t;
     }
   }
   assert((b[4]+dd*b[2]).lo>0&&b[5].lo>0);
   for(int i=0;i<4;i++)assert((I(1)/16-square(b[i])*16).lo>0);
   assert((square(b[0])+square(b[1])).lo>0&&(square(b[2])+square(b[3])).lo>0);
   S q=poly(z,N-1);q[N]=poly(b,N)[N];
   auto at=[&](I t){
     V p=q[N];for(int i=N-1;i>=0;i--)for(int j=0;j<6;j++)p[j]=p[j]*t+q[i][j];
     return p;
   };
   V end=at(step);
   if(b[1].lo<=0&&b[1].hi>=0){
     assert(b[0].lo>0||b[0].hi<0);
     if(b[0].lo>0&&n>0){
       assert((end[1].lo>0||end[1].hi<0)&&(z[1].lo>0||z[1].hi<0));
       if(end[1].hi<0&&z[1].lo>0){
         I d=b[0]*b[5],t=seg;
         for(int i=0;i<24;i++){
            Z m=(t.lo+t.hi)>>1;I a(m,m);
            I v=a+at(a)[1]/d;t=I(max(t.lo,v.lo),min(t.hi,v.hi));
         }
         assert(n>390&&t.hi-t.lo<(unit>>80));
         auto p=at(t);assert(p[0].lo>0&&p[1].lo<=0&&p[1].hi>=0);
         cout<<n;
         for(I a:{t,p[2],p[3]})cout<<" "<<a.lo<<" "<<a.hi;
         cout<<endl;
         return cout.good()?0:4;
       }
     }
   }
   z=end;
 }
 return 2;
}
