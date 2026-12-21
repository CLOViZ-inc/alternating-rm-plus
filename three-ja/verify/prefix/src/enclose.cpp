// GMP fixed point, no floating point in the proof checks. See note sections on error bounds.
#include <gmpxx.h>
#include <array>
#include <iostream>
#include <algorithm>
#include <cassert>
#include <string>
#ifdef NDEBUG
#error Assertions are part of this proof checker
#endif
using namespace std;
using Z=mpz_class;
constexpr int bits=640, mb=352, rad=260;
const Z scale=Z(1)<<bits, unit=Z(1)<<mb;
using State=array<Z,6>;
using Matrix=array<array<Z,6>,6>;
const int A[][3]={{6,7,-13},{-6,13,-7},{0,-4,4}};
Z ceilshift(const Z& x,int b){return -((-x)>>b);}
Z divfloor(const Z& x,const Z& y){Z q;assert(y>0);mpz_fdiv_q(q.get_mpz_t(),x.get_mpz_t(),y.get_mpz_t());return q;}
struct Block{
 Matrix M{}; Z err=0, bound=1, pre=1,end=1,peak=1;
 void close(){
   Z norm=0;
   for(auto& r:M){Z d=0;for(auto&v:r)d+=abs(v);norm=max(norm,d);}
   bound=ceilshift(norm+err,mb);
 }
};
Block join(const Block& a,const Block& b){
 Block o;
 // The exact reference matrix product is b*a.
 for(int i=0;i<6;i++)for(int j=0;j<6;j++){
   Z& x=o.M[i][j];
   for(int k=0;k<6;k++)if(b.M[i][k]!=0&&a.M[k][j]!=0)
     mpz_addmul(x.get_mpz_t(),b.M[i][k].get_mpz_t(),a.M[k][j].get_mpz_t());
   x>>=mb;
 }
 o.err=6+b.err*a.bound+b.bound*a.err+ceilshift(a.err*b.err,mb);
 o.close();
 o.pre=max(a.pre,Z(b.pre*a.bound));o.end=b.bound*a.end+b.end;
 o.peak=max(a.peak,Z(b.pre*a.end+b.peak));return o;
}
Block halfstep(State& z,bool col){
 const int p=col?3:0,q=3-p;
 Z P=z[p]+z[p+1]+z[p+2],Q=z[q]+z[q+1]+z[q+2];
 assert(P>=8*scale&&Q>=8*scale);
 Z den=P*Q, s=0;Z u[3]{},v[3]{},g[3]{};
 auto B=[&](int i,int j){return col?-A[j][i]:A[i][j];};
 for(int i=0;i<3;i++)for(int j=0;j<3;j++){u[i]+=B(i,j)*z[q+j];v[j]+=B(i,j)*z[p+i];}
 for(int i=0;i<3;i++)s+=u[i]*z[p+i];
 for(int i=0;i<3;i++)g[i]=P*u[i]-s;
 Block b;
 for(int i=0;i<6;i++)b.M[i][i]=unit;
 const Z dp=den*P,dq=den*Q;
 for(int i=0;i<3;i++){
  Z a=divfloor((-g[i])<<(mb+bits),dp);
  for(int j=0;j<3;j++){
   b.M[p+j][p+i]+=a;
   Z w=B(i,j)*den-v[j]*Q-g[i];
   b.M[p+i][q+j]=divfloor(w<<(mb+bits),dq);
  }
  z[p+i]+=divfloor(g[i]<<bits,den);
  assert(z[p+i]>(scale>>16));
 }
 b.close();b.pre=b.bound;return b;
}
State z;
int turn=3;
void record(int t,const State& z);
Block run(int count){
 if(count==1){
   Block a=halfstep(z,false),b=halfstep(z,true);
   record(++turn,z);
   return join(a,b);
 }
 Block a=run(count/2);Block b=run(count-count/2);
 return join(a,b);
}
#include <fstream>
ofstream datafile("raw.dat");
int rows=0;
void record(int t,const State& s){
 if((t>=999151&&t<=999154)||(t>=999612&&t<=999615)){
   datafile<<t;
   for(auto&x:s)datafile<<" "<<x;
   datafile<<"\n";
   ++rows;
 }
}
void finish(){datafile.close();assert(datafile.good()&&rows==8&&turn==1000001);}
int main(int argc,char **argv){
 int stop=argc==2?stoi(argv[1]):1000001;
 assert(stop>=5000 && stop<=1000001);
 z={0,0,28*scale/3,4*scale,8*scale,16*scale/3};
 record(turn,z);
 Block u=run(stop-3);
 Z K=u.peak+u.pre;
 cout<<"last_state "<<turn<<"\nGreen_bound "<<K<<"\nGreen_bits "<<mpz_sizeinbase(K.get_mpz_t(),2)<<"\n";
 // initial residual and per half step recursion errors, in units of 2^-bits
 Z total=K*(Z(1)+(Z(6)<<(bits-rad-mb))+(Z(1024)<<(bits-2*rad)));
 cout<<"bound_units "<<total<<"\nallowed_units "<<(scale>>rad)<<endl;
 assert(total<(scale>>rad));
 finish();
 cout<<"checked"<<endl;
}
