'use strict';
const assert = require('node:assert/strict');
const fs = require('node:fs');
const crypto = require('node:crypto');

const profilePath = process.argv[2];
if (!profilePath) throw Error('Provide the public cap22_finite_edge_profile.json');
const raw = fs.readFileSync(profilePath);
assert.equal(crypto.createHash('sha1').update('blob '+raw.length+'\0').update(raw).digest('hex'),
  '5b0d01d38fb8fdc35e71494a5f9128a87e60bc3f');
const profile = JSON.parse(raw);
assert.equal(profile.x, 923677693607);
assert(profile.left.every(([,w])=>w===0));
const Lnum = 2n*BigInt(profile.x);
for (const [,w] of profile.right) {
  assert(474n*Lnum < 1000n*BigInt(w) && 1000n*BigInt(w) < 526n*Lnum);
}
assert(1_846_000_000_000n < Lnum && Lnum < 1_848_000_000_000n);

// pi > 314/100 and L < 1848/1000; check frequency cutoffs.
assert(314n*1000n*100n > 169n*100n*1848n);
const l = 1848n, d = 1000n;
assert(16n*314n**2n*(9n*d*d+16n*l*l) > 81n*100n**2n*36n*l*l);
assert(2n*100n*57n**2n*100n**2n < 314n*7n*56n**2n*31n**2n);

// Upper, even partial sum of J0(t) at t=i/1000. Add <=.001
// between grid points by the derivative bound.
const N = 20, factorial = [1n], powers = [1n], base = 4000000n;
for (let j=1;j<=N;j++) {
  factorial[j] = factorial[j-1]*BigInt(j);
  powers[j] = powers[j-1]*base;
}
const denominator = powers[N]*factorial[N]**2n;
for (let i=1690;i<=7000;i++) {
  let numerator=0n, power=1n;
  const square=BigInt(i)**2n;
  for(let j=0;j<=N;j++) {
    const term=power*powers[N-j]*(factorial[N]/factorial[j])**2n;
    numerator += j%2 ? -term : term;
    power*=square;
  }
  assert(1000n*numerator <= (i<2250 ? 409n : 309n)*denominator);
}

// Sum of density squares <= 1/6 + (2/3)*.026^2 < .168.
// Weight of the first two horizontal modes <= 4/(3*pi^2) < .14.
assert(1_000_000n + 4n*26n**2n < 6n*168n*1000n);
assert(4n*100n**2n*100n < 3n*314n**2n*14n);
assert(168n*1000n + 310n*(1000n-168n) + 100n*140n < 440n*1000n);
// 4.07715e-6 is the published external cap22 defect certificate.
assert(29432n*407715n + 88n*1_000_000_000n < 100_000_000_000n);
console.log('PASS: radius agreement < .44 and budget 29,432 + two exceptional edges.');
