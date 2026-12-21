int part=0;
#include "sides.hpp"
#include "energy.hpp"
Vec value(const Path&z,P t,int k=0){
 Vec a{};for(int i=N;i>=k;i--)for(int j=0;j<6;j++)a[j]=t*a[j]+double(bin(i,k))*z[i][j];
 return a;
}
void disp(const char*key,const P&x){
 if(part!=7)return;
 printf("%s [% .10g, % .10g] tail %.4g linear",key,x.low(),x.high(),x.r);
 for(int j=0;j<=5;j++)printf(" % .6g",x.a[j]);puts("");
}
void finish(const Path&z,double e){
 // Event time relative to t=6.125. Candidate only, then certify from y.
 P T(.089);
 for(int j=0;j<4;j++)
   T=(T+value(z,T)[3]*inv(-value(z,T,1)[3])).strip();
 auto a=value(z,T);disp("tau",T);disp("resY",a[3]);
 auto f=rangeT(z,B(.085,.028),1);
 assert(T.low()>.084&&T.high()<.094&&f[3].hi()<-.044);
 double d=up((a[3].mag()+e)/(-f[3].hi()));
 if(part==7)printf("time error %.9g\n",d);
 P x=a[0]+err(up(e+d*f[0].mag())),u=a[1]+err(up(e+d*f[1].mag())),A=a[2]+err(up(e+d*f[2].mag()));
 P v=a[4]+err(up(e+d*f[4].mag())),E=a[5]+err(up(e+d*f[5].mag()));
 P U=x*x+u*u,V=v*v;
 P R=root(A*A+ic*U),S=root(E*E+jc*V);
 P L=par_c*R+(1-par_c)*S;
 P J=(U*inv(R+A)+V*inv(S+E))*inv(L);
 P dc=par_c*(1-par_c)*(R-S)*inv(L);
 P uu=u*inv(root(R*L)),vv=v*inv(root(S*L)),hh=h*inv(root(R*S));
 auto first=initial();
 P dj=J-.5*par_r*par_r;
 disp("u'",uu);disp("v'",vv);disp("deltaJ",dj);disp("deltac",dc);
 assert(uu.low()>-.03368&&uu.high()<-.03036&&vv.mag()<.00045&&hh.mag()<.01352);
 P dv=hh*vv-h*first[4];
 checkTube(dj,dc,uu-first[1],vv-first[4],hh-h);
 sides(dj-.03965*dv,dc+.013*dv,inv(root(R*S)));

 disp("h'/h",inv(root(R*S)));
}
