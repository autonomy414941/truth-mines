'use strict';
// Compare exact rational alternating-series bounds on a 1/40000 grid.
const D = 6_400_000_000n;
const factorial = [1n];
for (let j = 1; j <= 31; j++) factorial.push(factorial[j - 1] * BigInt(j));

function coefficients(m) {
  return Array.from({ length: m + 1 }, (_, j) =>
    (j % 2 ? -1n : 1n) * D ** BigInt(m - j) *
    (factorial[m] / factorial[j]) ** 2n);
}
function polynomial(coeffs, x) {
  let value = 0n;
  for (let j = coeffs.length - 1; j >= 0; j--) value = value * x + coeffs[j];
  return value;
}

const A = coefficients(30);
const B = coefficients(31);
const denA = D ** 30n * factorial[30] ** 2n;
const denB = D ** 31n * factorial[31] ** 2n;
const denominator = 5000n * denA * denB;
for (let j = 0; j <= 200000; j++) {
  const z = BigInt(j) ** 2n;
  const numerator =
    5000n * denB * polynomial(A, 3n * z) -
    2509n * denA * polynomial(B, z);
  if (100000n * numerator >= 49834n * denominator) {
    throw new Error('Bessel grid comparison failed at j=' + j);
  }
}
// 49834/100000 + (9/4)/80000 < 49837/100000.
if (9n * 100000n >= 3n * 320000n) {
  throw new Error('Between-grid error check failed');
}
// The final fraction 75253/825270 exceeds 1/11.
if (11n * 75253n <= 825270n) throw new Error('Final comparison failed');
console.log('PASS: 200001 exact Bessel grid comparisons and final inequalities.');
