"""Positive and negative controls for the exact checker."""
from copy import deepcopy
from fractions import Fraction
from itertools import product
import json
from verify import (ROOT, coverage, count_hnfs, form, in_lattice, radius_mask,
                    require, short, upper, validate_base)


def rejects(fn, *args):
    try:
        fn(*args)
    except (KeyError, ValueError):
        return
    raise ValueError("negative control accepted")


def controls(exe):
    e = (1,0,0,0)
    coverage(exe,1,1,2,[(e,1),((0,1,0,0),2)])
    coverage(exe,1,2,1,[((2,0,0,0),1)])
    rejects(coverage,exe,1,2,1,[(e,1)])
    rejects(coverage,exe,1,1,2,[(e,1)])
    rejects(coverage,exe,1,1,1,[])
    rejects(coverage,exe,1,1,1,[((0,0,0,0),1)])
    require(count_hnfs(1,2)==16 and count_hnfs(1,3)==56, "small HNF totals")
    # Exercise every index-two kernel against a direct dot-product test over F_2.
    points = [p for p in product(range(2),repeat=4) if any(p)]
    for normal in points:
        coset = [p for p in points if sum(a*b for a,b in zip(p,normal))%2]
        rejects(coverage,exe,2,2,1,[(p,1) for p in coset])
    require(radius_mask(1,1,1)==(1<<38)-1, "short periods cover every bin")
    require(radius_mask(4,4,1)&1 == 0, "open annulus endpoint")
    require(radius_mask(9,9,1)&1, "strict annulus example")
    q,s = form(8,Fraction(0))
    require(set(short(q,s))=={tuple(int(i==j) for j in range(4)) for i in range(4)},
            "integer unit sphere")
    records=json.loads((ROOT/'order-5.json').read_text())
    entry=deepcopy(records[0])
    entry[2]=[0]*4
    rejects(validate_base,5,entry)
    entry=deepcopy(records[0])
    entry[3][0][4:]=[25000,0,0,0]
    rejects(validate_base,5,entry)
    att=json.loads((ROOT/'attainment.json').read_text())['5']
    basis=att['basis']
    require(in_lattice(basis[0],basis) and not in_lattice((0,0,0,1),basis),
            "basis membership")
    bad=deepcopy(att)
    bad['basis'][-1][-1]+=1
    rejects(upper,5,bad)
    bad=deepcopy(att)
    bad['separators'][0][4:]=[0]*4
    rejects(upper,5,bad)
    print('Positive and negative controls passed, including all 15 index-two kernels.')
