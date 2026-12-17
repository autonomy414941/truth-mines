#pragma once
#include <algorithm>
#include <cassert>
#include <cmath>
#include <limits>
struct I {
  long double lo, hi;
  I(long double x=0):lo(x),hi(x){}
  I(long double a,long double b):lo(a),hi(b){assert(a<=b);}
};
static_assert(std::numeric_limits<long double>::is_iec559);
inline long double dn(long double x){return std::nextafter(x,-INFINITY);}
inline long double up(long double x){return std::nextafter(x,INFINITY);}
inline I operator+(I x,I y){return {dn(x.lo+y.lo),up(x.hi+y.hi)};}
inline I operator-(I x,I y){return {dn(x.lo-y.hi),up(x.hi-y.lo)};}
inline I operator*(I x,I y){
  long double a=x.lo*y.lo,b=x.lo*y.hi,c=x.hi*y.lo,d=x.hi*y.hi;
  return {dn(std::min({a,b,c,d})),up(std::max({a,b,c,d}))};
}
inline I operator/(I x,I y){assert(y.lo>0);return x*I(dn(1/y.hi),up(1/y.lo));}
inline I sq(I x){
  long double a=x.lo*x.lo,b=x.hi*x.hi;
  return {x.lo<=0&&x.hi>=0?0:dn(std::min(a,b)),up(std::max(a,b))};
}
inline I exp_small(I x){
  assert(x.lo>=0&&x.hi<1);
  I term(1),sum(1);
  for(int k=1;k<=24;++k){term=term*x/I(k);sum=sum+term;}
  I err=term*x/I(25)/(I(1)-x/I(26));
  return {sum.lo,(sum+err).hi};
}
inline I sinhc(I x){
  I y=sq(x); assert(y.hi<170);
  I term(1),sum(1);
  for(int k=1;k<=40;++k){term=term*y/I((2*k)*(2*k+1));sum=sum+term;}
  I err=term*y/I(82*83)/(I(1)-y/I(84*85));
  return {sum.lo,(sum+err).hi};
}
