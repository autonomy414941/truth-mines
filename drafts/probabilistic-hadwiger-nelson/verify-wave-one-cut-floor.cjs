'use strict';

const assert = require('node:assert/strict');
const size = 24;
const all = (1n << 24n) - 1n;
const bit = (i) => 1n << BigInt(i);

// Work in height units of 1/2000. L + 2*10^-5 < 1.848.
const Q = 2000n;
const upper = 3696n;

// Check the global estimates using integer cross-multiplication.
const N = 30001n;
const hNum = 3n;
const hDen = 2n * N;
const bNum = hNum;
const bDen = 50n * hDen;
const budgetDen = 10n ** 20n;
// Bad-height penalty eta*(b/2)^2/(18*315).
assert(bNum ** 2n * budgetDen > 1000n * 4n * 18n * 315n * bDen ** 2n);
// Any large sampled overlap would contribute at least kappa*(b/2)^2/18.
assert(bNum ** 2n * budgetDen > 100000n * 4n * 18n * bDen ** 2n);
assert(5n * hNum * Q < hDen);
assert(8n * Q < 100000n);
assert(923677693607n * 100000n + 2n * 500000000000n <
       924000000000n * 100000n);

const masks = new Set();
for (let start = 0; start < size; ++start) {
  for (let span = 0; span <= 8; ++span) {
    let mask = 0n;
    for (let j = 0; j <= span; ++j) {
      const i = (start + j) % size;
      const phase = i % 8;
      const left = 500n + 125n * BigInt(Math.min(phase, 8 - phase)) - 1n;
      const right = 125n * BigInt(Math.max(j, span - j)) - 1n;
      if (left + right > 1501n) continue;
      const u = Q * Q - (1500n - left) ** 2n;
      const v = Q * Q - (1500n - right) ** 2n;
      const residual = upper * upper - u - v;
      if (residual < 0n || residual * residual < 4n * u * v) continue;
      mask |= bit(i);
    }
    if (mask) masks.add(mask);
  }
}
const byPoint = Array.from({length: size}, (_, i) =>
  [...masks].filter((mask) => mask & bit(i)));
let calls = 0;
function cover(remaining, slots) {
  ++calls;
  if (!remaining) return true;
  if (!slots) return false;
  let options;
  for (let i = 0; i < size; ++i) {
    if ((remaining & bit(i)) &&
        (!options || byPoint[i].length < options.length)) options = byPoint[i];
  }
  for (const mask of new Set(options.map((candidate) => candidate & remaining))) {
    if (cover(remaining & ~mask, slots - 1)) return true;
  }
  return false;
}
assert.equal(masks.size, 132);
assert.equal(cover(all, 4), false);
assert.equal(calls, 26228);
console.log('PASS: 132 permitted masks, no four-mask cover, 26228 search nodes.');
