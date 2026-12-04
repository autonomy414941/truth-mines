#!/bin/bash
# Start every run quoted in README.md, in parallel, each at low priority in out/<name>/ (see run_mathics.sh).
# Needs build/ (python3 build_mathics_sources.py) and MATHICS set to a patched Mathics3 10.0.1.
set -e
cd "$(dirname "$0")"
run() { ./run_mathics.sh "out/$1" "${@:2}"; }
for D in 11 10; do
  for V in notebook corrected; do
    run search-d$D-$V bootstrap_search "DIM=$D;" "PARAM=4;" "BODY=\"percolation-$V.m\";"
    run coefficients-d$D-$V coefficient_report "DIM=$D;" "PARAM=4;" "BODY=\"percolation-$V.m\";"
  done
done
run from-below-d10 from_below "DIM=10;" "PARAM=4;" 'BODY="percolation-corrected.m";' "MONOTONE=True;"
run from-below-d11 from_below "DIM=11;" "PARAM=4;" 'BODY="percolation-corrected.m";' "NITER=80;"
for V in notebook corrected; do
  run green-identity-d11-$V bootstrap_search "DIM=11;" "PARAM=4;" "BODY=\"percolation-$V.m\";" 'DATA="data-green-identity";'
done
for K in 0.4 0.5 0.55 0.6 0.7 0.8; do
  run kappa-d10-$K bootstrap_search "DIM=10;" "PARAM=4;" 'BODY="percolation-corrected-kappa.m";' "KAPPA=$K;" "NITER=60;"
done
for K in 1.05 1.1 1.2 1.3; do
  run kappa-d11-$K bootstrap_search "DIM=11;" "PARAM=4;" 'BODY="percolation-corrected-kappa.m";' "KAPPA=$K;" "NITER=60;"
done
for D in 10 11; do for N in 6 8 10; do
  run extraction-length-d$D-$N bootstrap_search "DIM=$D;" "PARAM=4;" 'BODY="percolation-corrected.m";' "STEPS=$N;"
done; done
for F in 1 1.5 2 3; do
  run nonrep-d11-$F bootstrap_search "DIM=11;" "PARAM=4;" 'BODY="percolation-corrected-nonrep.m";' "NONREP=$F;" "NITER=60;"
done
for G in 1.06 1.09 1.12 1.15 1.20 1.30; do
  run grid-d10-gamma2-$G constant_grid "DIM=10;" "PARAM=4;" 'BODY="percolation-corrected.m";' "GAMMA2LIST={$G};" \
    "TLIST={0.5,0.75,1,1.25,1.5,2,3};"
done
