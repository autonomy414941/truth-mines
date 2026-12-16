"use strict";

// Unit points, their sum, and zero in the six-bit cube.
const holes = [0,1,2,4,8,16,32,63];
const pieces = [[3,5,9,15],[6,14,17,25],[7,10,18,31],[11,12,19,20],[13,21,33,57],[22,23,26,27],[24,28,34,38],[29,30,36,39],[35,37,40,46],[41,42,44,47],[43,45,48,54],[49,50,52,55],[51,53,56,62],[58,59,60,61]];
const used = new Set(holes);
for (const flat of pieces) {
    if (flat.length !== 4 || flat.reduce((x, y) => x ^ y, 0) !== 0) {
        throw new Error("piece is not an affine plane");
    }
    for (const x of flat) {
        if (x < 0 || x >= 64 || used.has(x)) throw new Error("overlap or invalid point");
        used.add(x);
    }
}
if (pieces.length !== 14 || used.size !== 64) throw new Error("wrong complement");
for (let i=0; i<8; i++) for (let j=i+1; j<8; j++)
    for (let k=j+1; k<8; k++) for (let l=k+1; l<8; l++) {
        if ((holes[i]^holes[j]^holes[k]^holes[l]) === 0) throw new Error("a hole plane exists");
    }
console.log("14 disjoint planes; eight uncovered points contain no plane");
