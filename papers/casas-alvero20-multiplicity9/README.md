# Degree 20, multiplicity nine: research backup
This is not a complete or independently audited proof of the multiplicity-nine bound, and not a PR submission. The separately preserved research snapshot contains exploratory scripts, including superseded attempts; it is not an executable full proof.
## Last residue configuration
The provisional case analysis reduces mask 223 to a normalized 19-adic scale with valuations 1/5, six distinct nonzero residue ratios 1,b,c,d,e,f, and f=e±6(d−e). Let D(X) be the product of the corresponding six linear factors and L(X) the remainder of X^10 modulo D. The normalized tail is proportional to X^10−L(X). Since the order 9 through 13 Hasse derivatives of X^19 vanish in characteristic 19, the corresponding evaluations of X^9 L(X) at 1,b,c,d,e must vanish. The five generators for each sign are in the input files. For the positive sign their ideal contains 1. For the negative sign it contains 7e−6d−1, which forces f=1, contrary to distinctness.
The witness is a straight-line polynomial identity transcript. Its verifier checks additions and multiplications over F19, without running the basis search. Run with C++17, FLINT and GMP:
```sh
g++ -O3 -std=c++17 verify_flat_cert.cpp -lflint -lgmp -o verify_flat_cert
for sign in +1 -1; do
    gzip -dc "223-interp-$sign.cert.gz" | ./verify_flat_cert "223-interp-$sign.in" b c d e
done
```
Expected successful transcript lengths: 1771 (positive), 1742 (negative). The bridge from the original degree-20 question through the preceding 19-adic case classification still needs an audit. A bounded standalone verifier for that entire bridge is not provided here.
