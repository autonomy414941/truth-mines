"use strict";

// Represent a subset of the six-bit cube by a 64-bit BigInt mask.
const universeSize = 64;
const bit = x => 1n << BigInt(x);
const mask = xs => xs.reduce((bits, x) => bits | bit(x), 0n);
const positive = x => [0, 2, 4].some(i => ((x >> i) & 3) === 0);
const points = Array.from({length: universeSize}, (_, i) => i).filter(positive);

// Enumerate all linear subspaces through dimension five, with
// deduplication after each direction extension.
const groups = [new Map([[1n, [0]]])];
for (let dimension = 1; dimension <= 5; dimension++) {
    const layer = new Map();
    for (const subspace of groups[dimension - 1].values()) {
        const existing = mask(subspace);
        for (let direction = 1; direction < universeSize; direction++) {
            if (existing & bit(direction)) continue;
            const extension = subspace.concat(subspace.map(x => x ^ direction));
            layer.set(mask(extension), extension);
        }
    }
    groups.push(layer);
}

const flats = groups.map(layer => {
    const translated = new Set();
    for (const subspace of layer.values()) {
        for (const origin of points) {
            const flat = subspace.map(x => x ^ origin);
            if (flat.every(positive)) translated.add(mask(flat));
        }
    }
    return [...translated];
});

function hasPacking(candidates, remaining, used = 0n, start = 0) {
    if (remaining === 0) return true;
    for (let j = start; j <= candidates.length - remaining; j++) {
        if (!(used & candidates[j]) &&
            hasPacking(candidates, remaining - 1, used | candidates[j], j + 1)) {
            return true;
        }
    }
    return false;
}

if (points.length !== 37 || flats.map(layer => layer.length).join(",") !== "37,666,1092,117,3,0") {
    throw new Error("unexpected affine-flat family");
}
if (hasPacking(flats[3], 4)) throw new Error("four disjoint size-eight flats");
if (hasPacking(flats[4], 2)) throw new Error("two disjoint size-sixteen flats");
for (const largest of flats[4]) {
    const eights = flats[3].filter(flat => !(flat & largest));
    if (hasPacking(eights, 2)) throw new Error("two size-eight flats disjoint from a size-sixteen flat");
    for (const eight of eights) {
        if (hasPacking(flats[2], 3, largest | eight)) {
            throw new Error("disjoint sizes 16,8,4,4,4");
        }
    }
}
console.log(JSON.stringify({points: points.length, counts: flats.map(layer => layer.length)}));
