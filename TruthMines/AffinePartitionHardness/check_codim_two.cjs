"use strict";

// Exact full partitions of the binary cubes of dimensions two through four.
function countCodimensionTwoPartitions(n) {
    const N = 1 << n;
    const bit = x => 1n << BigInt(x);
    const flats = new Map();
    for (let a = 0; a < N; a++) {
        if (n === 2) flats.set(bit(a), "");
        for (let u = 1; n >= 3 && u < N; u++) {
            const pair = bit(a) | bit(a ^ u);
            if (n === 3) flats.set(pair, String(u));
            for (let v = u+1; n === 4 && v < N; v++) {
                flats.set(pair | bit(a ^ v) | bit(a ^ u ^ v),
                          [u,v,u^v].sort((x,y) => x-y).join(","));
            }
        }
    }
    const counts = [0,0,0];
    function visit(left, directions) {
        if (left === 0n) {
            const kind = [1,2,4].indexOf(new Set(directions).size);
            if (kind < 0) throw new Error("unexpected number of directions");
            counts[kind]++;
            return;
        }
        const first = left & -left;
        for (const [mask, dir] of flats) {
            if ((mask & first) && (mask & left) === mask) {
                visit(left ^ mask, [...directions,dir]);
            }
        }
    }
    visit((1n << BigInt(N))-1n, []);
    return counts;
}
const expected = [[1,0,0],[7,42,56],[35,630,840]];
for (let n=2; n<=4; n++) {
    const count = countCodimensionTwoPartitions(n);
    if (String(count) !== String(expected[n-2])) throw new Error("count mismatch");
    console.log(JSON.stringify({n,count}));
}
