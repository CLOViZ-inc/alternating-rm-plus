// Outward dyadic intervals. All square roots use integer sqrt with a rounded upper endpoint.
#ifdef RETURN_SHOOT
constexpr int qb=bits;
#else
constexpr int qb=96;
static_assert(bits>=rad+mb && bits>=2*rad && rad>=qb);
#endif

const Z Q1=Z(1)<<qb;
struct I{
 Z lo=0,hi=0;
 I()=default;
 I(long n):lo(Q1*n),hi(lo){}
 I(Z a,Z b):lo(a),hi(b){assert(a<=b);}
};
I operator+(const I&a,const I&b){return {a.lo+b.lo,a.hi+b.hi};}
I operator-(const I&a,const I&b){return {a.lo-b.hi,a.hi-b.lo};}
I operator-(const I&a){return {-a.hi,-a.lo};}
I operator*(const I&a,const I&b){
 Z c=a.lo*b.lo,d=a.hi*b.lo,e=a.lo*b.hi,f=a.hi*b.hi;
 return {min(min(c,d),min(e,f))>>qb,ceilshift(max(max(c,d),max(e,f)),qb)};
}
I square(const I& a){
 Z x=a.lo*a.lo,y=a.hi*a.hi;
 return {a.lo<=0&&a.hi>=0?Z(0):Z(min(x,y)>>qb),ceilshift(max(x,y),qb)};
}
I operator/(const I&a,const I&b){
 assert(b.lo>0);
 return {divfloor(a.lo<<qb,a.lo>=0?b.hi:b.lo),-divfloor((-a.hi)<<qb,a.hi>=0?b.lo:b.hi)};
}
I root(const I&a){
 assert(a.lo>=0);
 return {sqrt(a.lo<<qb),sqrt(a.hi<<qb)+1};
}
I from(const Z&x){return {(x>> (bits-qb))-1,ceilshift(x,bits-qb)+1};}
I hull(const I&a,const I&b){return {min(a.lo,b.lo),max(a.hi,b.hi)};}
const Z outscale=1000000000000L;
ostream& operator<<(ostream& o,const I& x){return o<<divfloor(x.lo*outscale,Q1)<<" "<<-divfloor(-x.hi*outscale,Q1);}
