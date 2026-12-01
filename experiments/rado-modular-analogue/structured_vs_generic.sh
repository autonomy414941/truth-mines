#!/bin/sh
# structured_vs_generic.sh: fewest colours the local search reaches (20 s per try) for structured and generic triples
# (1, b, c) at primes p = 1 mod 12: b, c roots of unity of order 3 or 4, small integers, or random.
for p in 61 109 157 313 421 601 1009; do
  set -- $(python3 -c "
import random
p=$p
def root(n):
    for g in range(2,p):
        r=pow(g,(p-1)//n,p)
        if all(pow(r,n//q,p)!=1 for q in (2,3) if n%q==0): return r
w=root(3); i=root(4); random.seed(p)
print(1,w, i,1, 2,3, w,i, random.randrange(2,p-1),random.randrange(2,p-1), random.randrange(2,p-1),random.randrange(2,p-1))")
  for name in "1,1,w" "1,i,1" "1,2,3" "1,w,i" "generic" "generic2"; do
    b=$1; c=$2; shift 2
    for K in 3 4 5 6 7 8 9 10 11 12 13 14 16 18 20; do
      r=$(./slsmod $b $c $p $K 1 20 | head -1)
      case "$r" in *"best 0 "*) echo "p $p $name b $b c $c colours $K"; break;; esac
    done
  done
done
