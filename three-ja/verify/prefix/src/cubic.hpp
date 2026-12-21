// Four samples in a fixed orthogonal frame. y at index 1.
using Point=array<I,6>;
using Four=array<Point,4>;
void cubic(Four z,I c,I h,int id){
 assert(z[1][1].lo>0&&z[2][1].hi<0);
 for(int j=1;j<=3;j++)for(int k=3;k>=j;k--)for(int i=0;i<6;i++)z[k][i]=z[k][i]-z[k-1][i];
 auto val=[&](int i,I r){
   return z[0][i]+r*(z[1][i]+(r-1)*(z[2][i]/2+(r-2)*z[3][i]/6));
 };
 I q(unit,unit*2);
 I der=z[1][1]+(2*q-1)*z[2][1]/2+(3*square(q)-6*q+2)*z[3][1]/6;
 assert(der.hi<0);
 for(int k=0;k<18;k++){
  Z m=(q.lo+q.hi)>>1;I a(m,m);
  I s=a+val(1,a)/(-der);q=I(max(q.lo,s.lo),min(q.hi,s.hi));
 }
 assert(q.hi-q.lo<(unit>>85));
 I x=val(0,q),u=val(2,q),v=val(3,q),A=val(4,q),E=val(5,q);
 assert(x.lo>0&&A.lo>0&&E.lo>0);
 I R=root(square(A)+(square(x)+square(u))/c),S=root(square(E)+square(v)/(1-c)),L=c*R+(1-c)*S;
 cout<<id;
 for(I a:{1-(c*A+(1-c)*E)/L,c*R/L,u/root(R*L),v/root(S*L),h/root(R*S),2-q})cout<<" "<<a.lo<<" "<<a.hi;
 cout<<endl;
}
