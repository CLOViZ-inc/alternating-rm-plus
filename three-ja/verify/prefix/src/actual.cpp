#include "base.hpp"
#include "cubic.hpp"
int main(){
 for(int t:{999153,999614}){
  Four p{},s{};
  for(int i=0;i<4;i++){
    int tag;cin>>tag;assert(tag==t-2+i);
    for(I &a:p[i]){
      Z x;cin>>x;assert(cin);
      const Z rad=Z(1)<<(640-260),den=Z(1)<<(640-bits);
      a=I(divfloor(x-rad,den),-divfloor(-x-rad,den));assert(a.lo>0);
    }
  }
  for(int i=0;i<4;i++) {const I r=2*p[i][3]-p[i][4]-p[i][5];assert(i<2?r.lo>0:r.hi<0);}
  auto [a,b,w,d,e,f]=p[2];
  I R=root(square(a)+square(b)+square(w)),S=root(square(d)+square(e)+square(f));
  I sa=root(27)/7,sb=1/root(3),L=sa*R+sb*S,c=sa*R/L,h=root(108*sa*sb/(R*S));
  for(int i=0;i<4;i++){
   auto [a,b,w,d,e,f]=p[i];
   s[i]={(a-b)*root(c/2)/R,(2*d-e-f)*root((1-c)/6)/S,(5*(a+b)-2*w)*root(c/54)/R,
         (e-f)*root((1-c)/2)/S,(a+b+5*w)/root(27)/R,(d+e+f)/root(3)/S};
  }
  I J=1-c*s[2][4]-(1-c)*s[2][5];
  I low=root(square(s[2][0])+square(s[2][1])),high=root(square(s[2][2])+square(s[2][3]));
  assert((100000*J-132).lo>0&&(18-10000*J).lo>0&&(2*c-1).lo>0&&(503-1000*c).lo>0);
  assert((1000*high-29).lo>0&&(1000*low-39).lo>0&&(135-10000*h).lo>0);
  assert(s[2][0].lo>0&&s[2][1].hi<0&&(s[2][0]+25*s[2][1]).lo>0);
  cerr<<t<<" raw_J "<<J<<" c "<<c<<" h0 "<<h<<" low "<<low<<" high "<<high<<"\n";
  cubic(s,c,h,t);
 }
 cin>>ws;assert(cin.eof()&&cout.good());
}
