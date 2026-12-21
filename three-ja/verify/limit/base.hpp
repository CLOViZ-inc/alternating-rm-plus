#include <array>
#include <iostream>
#include <sstream>
#include <fstream>
#include <cassert>
#include <algorithm>
#include <gmpxx.h>
#ifdef NDEBUG
#error assertions required
#endif
using namespace std;
using Z=mpz_class;
constexpr int bits=144;
const Z unit=Z(1)<<bits;
Z ceilshift(const Z& x,int b){return -((-x)>>b);}
Z divfloor(const Z& x,const Z& y){Z q;assert(y>0);mpz_fdiv_q(q.get_mpz_t(),x.get_mpz_t(),y.get_mpz_t());return q;}
#define RETURN_SHOOT
#include "interval.hpp"
I dec(long a,long b){return {divfloor(a*unit,outscale),-divfloor(-b*unit,outscale)};}
bool inside(const I&a,const I&b){return b.lo<a.lo&&a.hi<b.hi;}
I inv(const I&a){if(a.hi<0)return -(I(1)/(-a));return I(1)/a;}
I sym(I z){return {-z.hi,z.hi};}
