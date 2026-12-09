"""Complete valley + failing-cell extra-normal multi-stage prover!"""
import time
from fractions import Fraction as F
# Self-contained valley + failing-cell extra-normal multi-stage branch-and-bound solver
MODES = [(1,1),(3,-1),(0,-1),(3,1),(1,-1),(4,1),(4,-1),(2,1),(2,-1),(0,1),(5,1),(5,-1)]
S = 10**10
def ceildiv(a, b): return -(-a // b)
def norm_up(u):
    from math import isqrt
    return isqrt(u[0]*u[0] + u[1]*u[1]) + 1

def analyze_v3(model, angles):
    for m_idx, (j, flip) in enumerate(MODES):
        if all(model.hi(v) <= b for v, b in zip(angles.extra(0, j, flip), angles.offset)):
            return ('ok', [m_idx])

    row_cache = {}
    def row(tick):
        if tick not in row_cache:
            i = F(tick, 128)
            r = [(lo - S//2, hi - S//2) for lo, hi in map(model.support, angles.hex(i))]
            row_cache[tick] = r + [(-hi, -lo) for lo, hi in r]
        return row_cache[tick]

    def mismatch(tick):
        pts = row(tick)
        return (sum(pts[i][0] for i in (0, 2, 4)), sum(pts[i][1] for i in (0, 2, 4)))

    coarse_ticks = sorted(set(range(-384, 769, 32)) | set(range(1024, 148*128 + 1, 256)))
    mism = {t: mismatch(t) for t in coarse_ticks}
    pos_ticks = [t for t in coarse_ticks if mism[t][0] > 0]
    neg_ticks = [t for t in coarse_ticks if mism[t][1] < 0]
    if not pos_ticks or not neg_ticks:
        fine_ticks = sorted(set(range(-384, 769, 8)) | set(range(800, 148*128 + 1, 64)))
        for t in fine_ticks:
            if t not in mism: mism[t] = mismatch(t)
        pos_ticks = [t for t in fine_ticks if mism[t][0] > 0]
        neg_ticks = [t for t in fine_ticks if mism[t][1] < 0]

    # Candidate valley directions (especially i in {46, 50, 56, 70, 81, 84}!)
    def valley_candidates():
        cands = []
        for idx_i in (46, 50, 56, 60, 70, 81, 84):
            t = idx_i * 128
            ml, mh = mismatch(t)
            if ml <= 0 <= mh or abs(ml + mh) < S // 20:
                for hv in angles.hex(idx_i):
                    cands.append(hv)
        if not cands:
            best_t = min(range(3840, 15361, 256), key=lambda t: abs(mismatch(t)[0] + mismatch(t)[1]))
            cands.extend(angles.hex(F(best_t, 128)))
        return cands

    if not pos_ticks or not neg_ticks:
        cands = valley_candidates()
        best_v = max(cands, key=lambda v: model.support(v)[1] - model.support(v)[0])
        return ('split_dir', best_v)

    all_pts = sorted([(t, 1) for t in pos_ticks] + [(t, -1) for t in neg_ticks])
    brackets = []
    for (t1, s1), (t2, s2) in zip(all_pts, all_pts[1:]):
        if s1 != s2:
            brackets.append((t1, t2))
    # Prefer interior brackets (away from 0) if available, sorted by width!
    brackets.sort(key=lambda ab: ab[1] - ab[0])

    failed_ticks = []

    def certify_cell(x, y):
        if y - x > 512: return None
        tol = ceildiv(S * (y - x)**2, (128 * 256)**2)
        al, ah = mismatch(x); bl, bh = mismatch(y)
        if min(al, bl) > tol or max(ah, bh) < -tol:
            return [y, -1]
        rx, ry = row(x), row(y)
        ix, iy = F(x, 128), F(y, 128)
        for m_idx, (j, flip) in enumerate(MODES):
            fx = [rx[(j + flip*k) % 6] for k in (0, 2, 4)]
            fy = [ry[(j + flip*k) % 6] for k in (0, 2, 4)]
            dx = angles.extra(ix, j, flip)
            dy = angles.extra(iy, j, flip)
            codes = []
            ok_mode = True
            for side in range(len(angles.offset)):
                found_code = 0
                for code in range(1, 17):
                    choice, shift_id = divmod(code - 1, 4)
                    if choice:
                        _, cs, off = angles.ext[side][choice - 1]
                        vx = angles.extrap(ix, j, flip, side, choice - 1)
                        vy = angles.extrap(iy, j, flip, side, choice - 1)
                    else:
                        cs, off = angles.coeffs[side], angles.offset[side]
                        vx, vy = dx[side], dy[side]
                    shift = -cs[shift_id - 1][0] if shift_id else 0
                    ex = model.hi(vx) - off
                    for (c, d), (lo, hi) in zip(cs, fx):
                        cc, dd = c + shift, d + shift
                        ex += ceildiv(max(cc*lo, cc*hi, dd*lo, dd*hi), S)
                    if ex >= -2 * tol: continue
                    ey = model.hi(vy) - off
                    for (c, d), (lo, hi) in zip(cs, fy):
                        cc, dd = c + shift, d + shift
                        ey += ceildiv(max(cc*lo, cc*hi, dd*lo, dd*hi), S)
                    if ey < -2 * tol:
                        found_code = code
                        break
                if not found_code:
                    ok_mode = False; break
                codes.append(found_code)
            if ok_mode:
                return [y, m_idx, *codes]
        return None

    def cover_interval(a, b, depth=0):
        if b - a <= 512:
            c = certify_cell(a, b)
            if c is not None: return [c]
        if depth >= 8 or b - a <= 4:
            failed_ticks.append((a + b) // 2)
            return None
        mid = (a + b) // 2
        left = cover_interval(a, mid, depth + 1)
        if left is None: return None
        right = cover_interval(mid, b, depth + 1)
        if right is None: return None
        return left + right

    for a, b in brackets[:8]:
        al, ah = mismatch(a); bl, bh = mismatch(b)
        sign_a = 1 if al > 0 else -1
        for _ in range(8):
            if b - a <= 16: break
            mid = (a + b) // 2
            ml, mh = mismatch(mid)
            if sign_a == 1 and ml > 0: a = mid
            elif sign_a == 1 and mh < 0: b = mid
            elif sign_a == -1 and mh < 0: a = mid
            elif sign_a == -1 and ml > 0: b = mid
            else: break
        cells = cover_interval(a, b)
        if cells is not None:
            return ('ok', [a, b, cells])

    # Collect candidate split vectors:
    # 1. Valley hex normals (i in 46, 50, 56, 81, 84)
    cands = list(valley_candidates())
    # 2. At each failed_tick, include its 3 hex normals AND the blocking extra side normal of the best mode!
    for ft in failed_ticks[:3]:
        i_snap = round(ft / 128)
        cands.extend(angles.hex(i_snap))
        rt = row(i_snap * 128)
        best_mode_exc = 10**30
        best_extra_v = None
        for m_idx, (j, flip) in enumerate(MODES):
            fx = [rt[(j + flip*k) % 6] for k in (0, 2, 4)]
            dx = angles.extra(i_snap, j, flip)
            worst_s_exc = -10**30
            worst_s_v = None
            for side in range(len(angles.offset)):
                cs, off = angles.coeffs[side], angles.offset[side]
                v = dx[side]
                ex = model.hi(v) - off
                for (c, d), (lo, hi) in zip(cs, fx):
                    ex += ceildiv(max(c*lo, c*hi, d*lo, d*hi), S)
                if ex > worst_s_exc:
                    worst_s_exc, worst_s_v = ex, v
            if worst_s_exc < best_mode_exc:
                best_mode_exc, best_extra_v = worst_s_exc, worst_s_v
        if best_extra_v is not None:
            cands.append(best_extra_v)

    best_v = max(cands, key=lambda v: model.support(v)[1] - model.support(v)[0])
    return ('split_dir', best_v)

def solve_v3(system, angles, bounds, active=(), rules=None, depth=0, max_depth=36):
    if rules is None:
        rules = list(system.rules)
    rules = [rr for rr in rules if rr[2]*bounds[rr[0]][rr[2]>0] + rr[3]*bounds[rr[1]][rr[3]>0] > rr[4]]
    rules_local = list(rules)
    system.sharpen(bounds, rules_local)
    c_bounds = system.contract(bounds, rules_local)
    if c_bounds is None:
        return [['e']]
    model = GenSupport(*system.points(c_bounds), active)
    status, payload = analyze_v3(model, angles)
    if status == 'ok':
        return [['f', payload]]
    if depth >= max_depth:
        raise RuntimeError(f"Max depth {max_depth} reached at bounds={c_bounds}")

    widths = [(c_bounds[j][1] - c_bounds[j][0]) * system.lengths[j] for j in range(5)]
    best_j = max(range(5), key=lambda j: widths[j] if (c_bounds[j][1] - c_bounds[j][0]) >= 2 else -1)
    max_w_phys = widths[best_j] // S

    v_dir = payload
    v_lo, v_hi = model.support(v_dir)
    v_gap = v_hi - v_lo

    # Like Uyar (depth 18: widths ~ 6.6e6 vs gap ~ 3.0e7): switch to 's' once 3 * max_w_phys < v_gap!
    if (c_bounds[best_j][1] - c_bounds[best_j][0]) >= 2 and (max_w_phys * 3 >= v_gap or v_gap <= 50):
        a, b = c_bounds[best_j]
        mid = (a + b) // 2
        b1 = list(c_bounds); b1[best_j] = (a, mid)
        b2 = list(c_bounds); b2[best_j] = (mid, b)
        t1 = solve_v3(system, angles, tuple(b1), active, rules_local, depth + 1, max_depth)
        t2 = solve_v3(system, angles, tuple(b2), active, rules_local, depth + 1, max_depth)
        return [['w', best_j]] + t1 + t2

    u = (int(v_dir[0]), int(v_dir[1]))
    if u[1] < 0 and (-u[0], -u[1]) in [angles.hex(50)[1], angles.hex(46)[1], angles.hex(56)[1]]:
        u = (-u[0], -u[1])
    N = norm_up(u)
    ulo, uhi = model.support(u)
    M = ((ulo + uhi) * N) // 2
    limit = S * N
    M = max(1, min(limit - 1, M))
    out = [['s', [u[0], u[1]], int(M)]]
    for plane in ((u, M), ((-u[0], -u[1]), limit - M)):
        added = list(system.plane_rules(plane))
        t_ch = solve_v3(system, angles, c_bounds, active + (plane,), rules_local + added, depth + 1, max_depth)
        out.extend(t_ch)
    return out
