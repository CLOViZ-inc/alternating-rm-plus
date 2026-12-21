// Point test from zero in the original action basis, not used in any interval proof.
#include "input.hpp"
#include <array>
#include <algorithm>
#include <iomanip>
#include <vector>
#ifdef NDEBUG
#error assertions required
#endif
#ifdef __FAST_MATH__
#error fast math forbidden
#endif
using namespace std;
using V=array<double,3>;
using Out=array<double,5>;
const V row[]={{6,7,-13},{-6,13,-7},{0,-4,4}};
double dot(V a,V b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
V strategy(V x){
 double z=x[0]+x[1]+x[2];if(z==0)return {1./3,1./3,1./3};
 for(auto&v:x)v/=z;
 return x;
}
V pay(V q){return {dot(row[0],q),dot(row[1],q),dot(row[2],q)};}
V cost(V p){
 V z{};for(int i=0;i<3;i++)for(int j=0;j<3;j++)z[j]+=row[i][j]*p[i];
 return z;
}
struct Acc{
 V sum{},d{};
 void add(const V&x,double w){
  for(int i=0;i<3;i++){
    double y=w*x[i]-d[i],t=sum[i]+y;
    d[i]=(t-sum[i])-y;sum[i]=t;
  }
 }
};
double gap(Acc p,Acc q,double weight){
 auto X=pay(q.sum),Y=cost(p.sum);
 return (*max_element(X.begin(),X.end())-*min_element(Y.begin(),Y.end()))/weight;
}
struct State{V P,Q;};
double y(State s){return 2*s.Q[0]-s.Q[1]-s.Q[2];}
State point(State z[],double r){
 State s{};
 for(int i=0;i<4;i++){
  double w=1;for(int j=0;j<4;j++)if(i!=j)w*=(r-j)/(i-j);
  for(int j=0;j<3;j++){s.P[j]+=w*z[i].P[j];s.Q[j]+=w*z[i].Q[j];}
 }
 return s;
}
Out section(State z[]){
 assert(y(z[1])>0&&y(z[2])<=0);
 double l=1,r=2;
 for(int i=0;i<60;i++){
   double s=(l+r)/2;
   if(y(point(z,s))>0)l=s;else r=s;
 }
 auto [P,Q]=point(z,(l+r)/2);
 double R=sqrt(dot(P,P)),S=sqrt(dot(Q,Q)),sa=sqrt(27.)/7,sb=1/sqrt(3.);
 double L=sa*R+sb*S,c=sa*R/L;
 double J=1-((P[0]+P[1]+5*P[2])/7+(Q[0]+Q[1]+Q[2])/3)/L;
 return {(sqrt(2*J)-.05575)/.0027,(c-.50165)/.00098,sqrt(108*sa*sb/(R*S)),
     (5*(P[0]+P[1])-2*P[2])*sqrt(c/54)/R,(Q[1]-Q[2])*sqrt((1-c)/2)/S};
}
struct Term{int n[5];Out c;};
int main(){
 vector<Term> data;
 for(int d=0;d<=6;d++)for(int k=0;k<32768;k++){
   Term t;int total=0;for(int j=0;j<5;j++){t.n[j]=(k>>(3*j))&7;total+=t.n[j];}
   if(total!=d)continue;
   Row line(cin);for(int a:t.n)line.key(a);
   for(auto&v:t.c)v=line.number();
   line.end();data.push_back(t);
 }
 assert(data.size()==462);
 Out rem;Row tail(cin);for(auto&x:rem){x=tail.number();assert(x>0&&x<1.e-6);}tail.end();done(cin);
 State s{},hist[4]{};Acc P[2],Q[2];Out prev{},worst{};
 int checked=0,first=0,last=0,started=0;double h0=0;
 cout<<setprecision(11);
 for(int n=1;n<=75050000;n++){
  if(n>=999612&&(n<=999615||n>=74999996)){
    hist[n%4]=s;
    if(n==999615||n>=75000000){
      State z[4];for(int i=0;i<4;i++)z[i]=hist[(n-3+i)%4];
      if(y(z[1])>0&&y(z[2])<=0&&z[2].P[0]>z[2].P[1]){
       auto out=section(z);
       if(n==999615){cout<<"section "<<n-1<<" h "<<out[2]<<"\n";assert(out[2]>.01348&&out[2]<.0135);started++;}
       else{
        if(first==0){first=n-1;h0=out[2];}
        else{
         Out p={prev[0],prev[1],prev[2]/.0036,(prev[3]+.031998186495+.00153769*prev[0])/.00053,(prev[4]+.0114*prev[2])/.00053};
         for(double v:p)assert(abs(v)<1);
         Out pred{},actual={out[0]-prev[0],out[1]-prev[1],out[3]+.031998186495+.00153769*out[0],out[4]+.0114*out[2],out[2]/prev[2]};
         for(auto&t:data){
           double v=1;for(int j=0;j<5;j++)for(int k=0;k<t.n[j];k++)v*=p[j];
           for(int j=0;j<5;j++)pred[j]+=t.c[j]*v;
         }
         double cap[]={1.3e-7,1.3e-7,4e-10,2e-10,4e-10};
         for(int j=0;j<5;j++){
           double ratio=abs(pred[j]-actual[j])/(rem[j]+cap[j]*pow(prev[2]/.0017,2));
           assert(ratio<1);worst[j]=max(worst[j],ratio);
         }
         checked++;
        }
        prev=out;last=n-1;
       }
      }
    }
  }
  auto p=strategy(s.P),q=strategy(s.Q);
  for(int k=0;k<2;k++){P[k].add(p,k?n:1);Q[k].add(q,k?n:1);}
  if(n!=1){ // at the uniform opening the row is tied exactly
    V a=pay(q);double b=dot(p,a);
    for(int j=0;j<3;j++){s.P[j]=max(0.,s.P[j]+a[j]-b);if(n>=3)assert(s.P[j]>0);}
  }
  V a=cost(strategy(s.P));double b=dot(q,a);
  for(int j=0;j<3;j++){s.Q[j]=max(0.,s.Q[j]+b-a[j]);if(n>=3)assert(s.Q[j]>0);}
  if(n==1000000||n==25000000||n==45000000||n==75000000){
    double g0=gap(P[0],Q[0],n)*sqrt(n),g1=gap(P[1],Q[1],.5*n*(n+1))*sqrt(n);
    cout<<"T "<<n<<" normalized gaps "<<g0<<" "<<g1<<"\n";
    if(n>=25000000)assert(g0>.077&&g1>.00115);
  }
 }
 assert(started==1&&first>0&&last>first&&checked>=4&&h0>0&&h0<.00169);
 cout<<"crossings "<<first<<".."<<last<<" first h "<<h0<<" returns "<<checked<<"\n";
 cout<<"largest fraction of each error budget:";for(double a:worst)cout<<" "<<a;
 cout<<"\nPOINT TEST ONLY, no interval guarantee\n";
}
