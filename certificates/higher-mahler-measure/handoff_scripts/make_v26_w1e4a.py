with open('/tmp/run_inplace_bundle_v25_w1e4a.py', 'r') as f:
    src = f.read()

# 1. Upgrade build_certified_1d_hi to MW_th = max(7 * q + 2, 2 * p + 1), Nth_B = 384, and -5.00*S2 tail!
old_hi = '''_src_1d = (_inspect.getsource(bcv.build_certified_1d)
           .replace("def build_certified_1d(", "def build_certified_1d_hi(")
           .replace("MW_th = 4 * q + 2", "MW_th = 7 * q + 2")
           .replace("Nth_f, Nga_f, Np_f = 64, 48, 64",
                    "Nth_f, Nga_f, Np_f = (64 if MW_th <= 12 else 128), 48, 64"))'''
new_hi = '''_src_1d = (_inspect.getsource(bcv.build_certified_1d)
           .replace("def build_certified_1d(", "def build_certified_1d_hi(")
           .replace("MW_th = 4 * q + 2", "MW_th = max(7 * q + 2, 2 * p + 1)")
           .replace("Nth_f, Nga_f, Np_f = 64, 48, 64",
                    "Nth_f, Nga_f, Np_f = (64 if MW_th <= 12 else 128), 48, 64")
           .replace("Nth_B = 128 if MP_th <= 24 else 192", "Nth_B = (192 if MP_th <= 24 else 384)")
           .replace("min(-int(2.50 * S2), hb0_est - int(2.50 * S2))",
                    "min(-int(5.00 * S2), hb0_est - int(5.00 * S2))"))'''
assert old_hi in src, "old_hi not found"
src = src.replace(old_hi, new_hi)

# Use a distinct cache tag '1D_HI2' when p >= 8 so old MW_th=9 (8,1) entries don't shadow MW_th=17!
src = src.replace(
    "qkey = ('1D_HI', int(mode_m),",
    "qkey = ('1D_HI2' if bu.labels[int(mode_m)][0] >= 8 else '1D_HI', int(mode_m),"
)

# 2. Pre-seed the +0.007126 (8,1) pair [22, 24] at (1445287, 32417, -411323, -312745, -202263) and skip dead 1D_HI (8,1) MW_th=9 entries!
old_seed = '''    for m73 in (34, 35):
        persist_build_1d_lift(qc_73, m73, 1, 0, cache_rw)
    for it_c in list(cache_rw.values()):
        if it_c['kind'] == '1D' and it_c.get('MW_th') == 23:
            continue'''
new_seed = '''    for m73 in (34, 35):
        persist_build_1d_lift(qc_73, m73, 1, 0, cache_rw)
    pt_81 = (1445287, 1445288, 32417, 32418, -411323, -411322, -312745, -312744, -202263, -202262)
    st_81 = v4.pt_box_to_state_row(pt_81, 1.0, 0.0)
    qc_81 = es2.quantize_cert(pol.opt_1d_orbit72(st_81, 1.0, 0.0, 0, 22, np.random.default_rng(909)), pos_B)
    for m81 in (22, 24):
        persist_build_1d_hi(qc_81, m81, 1, 0, cache_rw)
    for k_c, it_c in list(cache_rw.items()):
        if it_c['kind'] == '1D' and it_c.get('MW_th') == 23:
            continue
        if k_c[0] == '1D_HI' and k_c[1] in (22, 24):
            continue'''
assert old_seed in src, "old_seed not found"
src = src.replace(old_seed, new_seed)

with open('/tmp/run_inplace_bundle_v26_w1e4a.py', 'w') as f:
    f.write(src)
print("Wrote /tmp/run_inplace_bundle_v26_w1e4a.py cleanly!")
