#!/usr/bin/env python3
"""Decode a Flammenkamp configuration PNG into a points file.
Usage: decode_png.py image.png n out.txt"""
import sys
import numpy as np
from PIL import Image
from collections import deque

def main():
    path, n, out = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    a = np.array(Image.open(path).convert('L'))
    dark = a < 100
    H, W = dark.shape
    lab = np.zeros((H, W), dtype=int); cur = 0; comps = []
    for y in range(H):
        for x in range(W):
            if dark[y, x] and lab[y, x] == 0:
                cur += 1; q = deque([(y, x)]); lab[y, x] = cur; pixels = []
                while q:
                    cy, cx = q.popleft(); pixels.append((cy, cx))
                    for dy, dx in ((1,0),(-1,0),(0,1),(0,-1)):
                        ny, nx = cy+dy, cx+dx
                        if 0 <= ny < H and 0 <= nx < W and dark[ny, nx] and lab[ny, nx] == 0:
                            lab[ny, nx] = cur; q.append((ny, nx))
                comps.append(pixels)
    cents = []
    for c in comps:
        if len(c) < 8: continue
        ys = [p[0] for p in c]; xs = [p[1] for p in c]
        cents.append((sum(xs)/len(xs), sum(ys)/len(ys)))
    cents = [c for c in cents if 15 <= c[0] <= 400 and 10 <= c[1] <= 398]
    def fit(vals, m):
        lo, hi = min(vals), max(vals); best = None
        for pitch in np.linspace((hi-lo)/(m-1)*0.98, (hi-lo)/(m-1)*1.02, 41):
            idx = [round((v-lo)/pitch) for v in vals]
            if min(idx) < 0 or max(idx) > m-1: continue
            err = sum(abs(v-(lo+i*pitch)) for v, i in zip(vals, idx))
            if best is None or err < best[0]: best = (err, lo, pitch, idx)
        return best
    ex = fit([c[0] for c in cents], n); ey = fit([c[1] for c in cents], n)
    pts = sorted(set(zip(ex[3], ey[3])))
    dev = max(abs(c[0]-(ex[1]+i*ex[2])) + abs(c[1]-(ey[1]+j*ey[2])) for c, i, j in zip(cents, ex[3], ey[3]))
    print(f"blobs={len(cents)} points={len(pts)} maxdev={dev:.2f}", file=sys.stderr)
    with open(out, 'w') as f:
        f.write(f"points {len(pts)} {n}\n")
        for x, y in pts: f.write(f"{x} {y}\n")

if __name__ == '__main__':
    main()
