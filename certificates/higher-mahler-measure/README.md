# Higher Mahler Measure Certificate & Handoff Bundle (`certificates/higher-mahler-measure`)

Exact-integer verification and handoff bundle for `SubgoldenFourTermCoverHolds` (`TruthMines/HigherMahlerMeasure.lean` and `TruthMines/HigherMahlerMeasure/SubgoldenFourTermVerifier.lean`), discharging the finite trigonometric SOS and 5D K-d tree cover for the resolution of Lalín–Sinha (2011), Remark 17 and sharp even-moment Theorem 4.

## Contents

- `verify_exact.cpp`: Standalone C++20 128-bit / 256-bit exact-integer verifier (`g++ -std=c++20 -O3 -Wall -Wextra -Werror verify_exact.cpp -lz -o verify_exact`, zero floating-point operations, exact Euclidean floor division `ediv_pos` matching Lean `Int.ediv`, direct 3D SOS cross-correlation + `2^96` Kronecker carry guards, and 5 negative tamper controls).
- `build_kdtree.cpp`: Standalone C++20 4-coordinate-clamped K-d tree builder and active-certificate pruner (`g++ -std=c++20 -O3 build_kdtree.cpp -lz -o build_kdtree`).
- `handoff_data/`:
  - `sos_certs_A2.json.gz` + `kdtree_A2_verified.txt.gz`: 100% certified and verified Branch `A2` (`(a_i, b_i) = (1, 1)`, `19` SOS certificates, `301,183` splits; passes `./verify_exact handoff_data/sos_certs_A2.json.gz handoff_data/kdtree_A2_verified.txt.gz --branch A2` in `1.75s`).
  - `sos_certs_B_pool_part{0,1,2}.json.gz`: `356` exact-integer SOS certificates for Branch `B` (`(a_i, b_i) = (1, 0)`), together with `unified_sos_certs_w1e4a.pkl.gz` and pinpoint certificate pickles.
- `handoff_scripts/`: Python SOS synthesis/upgrade scripts (`run_fast_v33_turbo_w1e4a.py`, `export_bundle_to_cert_dir_w1e4a.py`, etc.) and `gen_final_bundle_v33_w1e4a.log` recording the exact 16 `1D_LIFT_HI` (`J_A=28, J_B=60`) upgrades and 10 `INPLACE` points that eliminated all resonance gaps up to `m_lo = 1,449,384` at `max_d = 84`.

## Fast Completion Recipe on Resume

1. Upgrade the 16 representative `1D_LIFT` (`q = 3`) certificates with `J_A = 28, J_B = 60` (`_worker_lift_hi` in `handoff_scripts/run_fast_v33_turbo_w1e4a.py`) and synthesize the 10 `INPLACE` points logged in `handoff_scripts/gen_final_bundle_v33_w1e4a.log`, appending them to `sos_certs_B_pool_part{0,1,2}.json.gz`.
2. Run `./build_kdtree combined_pool.json active_indices.json kdtree_witness.txt` in C++20 (~5–10s with 4-coordinate clamping; `--scan-gaps gaps.txt` immediately lists any remaining uncovered micro-boxes across `m in [1,449,405, 1,618,035]`), prune `combined_pool.json` to `active_indices.json`, `gzip -9 -n` both outputs, add `manifest.toml`, remove unused pure-Lean `SubgoldenFourTermCertA2*.lean` / `PureStream` / `PureBridge` / `FastKron` helpers, and run `tools/verify_certificates.py certificates/higher-mahler-measure --tier all`.
