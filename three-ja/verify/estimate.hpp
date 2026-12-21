// Scalar enclosures independent of the predictor's parameter correlations.
struct B{
 double m=0,r=0;
 B(double a=0,double b=0):m(a),r(b){}
 B(const P&x):m(x.mid()),r(x.dev()){}
 double mag()const{return up(abs(m)+r);}
 double lo()const{return m-up(r+EPS*mag());}
 double hi()const{return m+up(r+EPS*mag());}
};
B operator+(B x,B y){return {x.m+y.m,up(x.r+y.r+EPS*(x.mag()+y.mag()))};}
B operator-(B x){return {-x.m,x.r};}
B operator-(B x,B y){return x+(-y);}
B operator*(B x,B y){return {x.m*y.m,up(x.r*y.mag()+abs(x.m)*y.r+EPS*x.mag()*y.mag())};}
B invB(B x){assert(x.lo()>.1);return {1/x.m,up((x.r/x.lo()+EPS)/x.m)};}
using BB=array<B,6>;
using Mat=array<BB,6>;
double frob(const Mat&a){
 double s=0;for(auto&r:a)for(auto&v:r)s+=v.mag()*v.mag();return up(sqrt(s));
}
BB rangeT(const Path&z,B t,int order=0){
 BB v{};
 for(int i=N;i>=order;i--)for(int k=0;k<6;k++)
   v[k]=t*v[k]+B(double(bin(i,order)))*B(z[i][k]);
 return v;
}
double fourth(const Path&z){
 auto a=rangeT(z,B(0,dt),4);double s=0;for(auto&x:a)s+=x.mag()*x.mag();return up(sqrt(s));
}
void good(const BB&z){
 auto [x,u,A,y,v,E]=z;
 // Frozen orthogonal coordinates. All six unscaled entries positive.
 assert(A.lo()>.98&&E.lo()>.98&& (A+B(par_d)*u).lo()>.9);
 assert(x.mag()<.075&&u.mag()<.075&&y.mag()<.075&&v.mag()<.075);
}
BB Hgrad(const BB&z){
 auto [x,u,A,y,v,E]=z;
 B d(par_d),r=invB(A+d*u),s=invB(E);
 B t=(x*y+B(2)*u*v)*r*s;
 return {y*r*s,B(2)*v*r*s-t*d*r,-t*r,x*r*s,B(2)*u*r*s,-t*s};
}
double maxC=0, maxJ=0;
double local(const Path&z,int i,double eps,bool disk=false){
 // Neighborhood of every step source and corresponding intermediate point.
 B hbox(0,.00361);
 BB q=rangeT(z,disk?B(0,.185):i==0?B(.046875,.078125):B(.0625,.0625));
 for(auto&a:q)a.r=up(a.r+eps);
 good(q);
 Mat F{},G{},C{},T{};
 B d(par_d),s=invB(q[5]),r=invB(q[2]+d*q[1]);
 B t=(q[0]*q[3]+B(2)*q[1]*q[4])*r*s;
 auto grad=Hgrad(q);
 for(int j=0;j<6;j++){F[1][j]=-d*grad[j];F[2][j]=-B(ic)*grad[j];}
 F[0][3]=s;F[0][5]=-q[3]*s*s;
 F[1][4]=F[1][4]+B(2)*s;F[1][5]=F[1][5]-B(2)*q[4]*s*s;
 q[0]=q[0]+hbox*q[3]*s;
 q[1]=q[1]+hbox*(B(2)*q[4]*s-d*t);
 q[2]=q[2]-hbox*t*B(ic);
 // Also enclose predictor's shifted row when comparing forced steps.
 for(int k=0;k<3;k++)q[k].r=up(q[k].r+1.e-6);
 good(q);
 r=invB(q[2]+d*q[1]);grad=Hgrad(q);
 G[3][0]=-r;G[3][1]=q[0]*r*r*d;G[3][2]=q[0]*r*r;
 G[4][1]=-B(2)*r+B(2)*q[1]*r*r*d;G[4][2]=B(2)*q[1]*r*r;
 for(int j=0;j<6;j++)G[5][j]=grad[j]*B(jc);
 assert(frob(F)<4&&frob(G)<4);
 for(int a=0;a<6;a++)for(int b=0;b<6;b++){
  C[a][b]=F[a][b]+G[a][b];
  for(int k=0;k<3;k++)C[a][b]=C[a][b]+hbox*G[a][k]*F[k][b];
 }
 for(int a=0;a<6;a++)for(int b=0;b<6;b++){
  T[a][b]=C[a][b]+C[b][a];
  for(int k=0;k<6;k++)T[a][b]=T[a][b]+B(0,.00361)*C[k][a]*C[k][b];
 }
 if(disk){
  maxC=max(maxC,frob(C));
  C[0][3]=C[0][3]-1; C[1][4]=C[1][4]-2;
  C[3][0]=C[3][0]+1; C[4][1]=C[4][1]+2;
  maxJ=max(maxJ,frob(C));
 }
 return up(.5*frob(T));
}
