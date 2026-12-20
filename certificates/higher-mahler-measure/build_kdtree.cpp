#define main verify_exact_unused_main
#include "verify_exact.cpp"
#undef main

#include <cmath>
#include <set>

static i128 isqrt_ceil_128(i128 x) {
  if (x <= 0) return 0;
  i128 r = static_cast<i128>(std::sqrt(static_cast<long double>(x)));
  while (r * r < x) ++r;
  while (r > 0 && (r - 1) * (r - 1) >= x) --r;
  return r;
}

static std::pair<int64_t, int64_t> best_tan_cpp(const Box5& b) {
  i128 dh_pos = b[6] - b[5];
  i128 dh_neg = b[7] - b[4];
  i128 dh_end = 0;
  if (dh_pos > 0) dh_end = dh_pos;
  else if (dh_neg < 0) dh_end = dh_neg;

  double e_hi = std::max(1.0, static_cast<double>(b[3]));
  double dh_d = static_cast<double>(dh_end);
  int64_t rho0 = std::clamp<int64_t>(static_cast<int64_t>(std::llround(1000.0 * dh_d / e_hi)), -8388000, 8388000);
  if (dh_end == 0) rho0 = 0;

  double A = (dh_d * dh_d) / e_hi;
  std::vector<int64_t> u_cands = {0};
  if (b[8] > 0) {
    int64_t u1 = (A > 0.5) ? static_cast<int64_t>(std::llround(1000.0 * static_cast<double>(b[8]) / (2.0 * A))) : 1000;
    u_cands.push_back(std::clamp<int64_t>(u1, 0, 1000));
    u_cands.push_back(1000);
  } else if (b[9] < 0) {
    int64_t u1 = (A > 0.5) ? static_cast<int64_t>(std::llround(1000.0 * static_cast<double>(b[9]) / (2.0 * A))) : -1000;
    u_cands.push_back(std::clamp<int64_t>(u1, -1000, 0));
    u_cands.push_back(-1000);
  }

  i128 best_v = -D4_SCALE;
  std::pair<int64_t, int64_t> best_p{0, 0};
  for (int64_t um : u_cands) {
    for (int64_t rm : {int64_t(0), rho0}) {
      i128 v = h_tan_d(b, um, rm);
      if (v > best_v) { best_v = v; best_p = {um, rm}; }
    }
  }
  return best_p;
}

static std::pair<int64_t, int64_t> choose_tau_cpp(const GroupedCert& gc, const Box5& b, const BoxAux& aux, i128 h_lb) {
  i128 a_u = gc.a_i * D_SCALE;
  i128 b_u = gc.b_i * D_SCALE;
  i128 al_p = b[4] + a_u + gc.ca0_u;
  i128 ah_p = b[5] + a_u + gc.ca0_u;
  i128 bl_p = b[4] + b_u + gc.cb0_u;
  i128 bh_p = b[5] + b_u + gc.cb0_u;
  i128 one_p_ca2_hi = D_SCALE + ediv_pos(gc.ca0_u * gc.ca0_u + D_SCALE - 1, D_SCALE);
  i128 one_p_cb2_hi = D_SCALE + ediv_pos(gc.cb0_u * gc.cb0_u + D_SCALE - 1, D_SCALE);
  i128 d1 = std::max<i128>(0, ediv_pos(one_p_ca2_hi * aux.m2_hi + D_SCALE - 1, D_SCALE) - D_SCALE - h_lb - sq_min_d(al_p, ah_p));
  i128 d2 = std::max<i128>(0, ediv_pos(one_p_cb2_hi * aux.m2_hi + D_SCALE - 1, D_SCALE) - D_SCALE - h_lb - sq_min_d(bl_p, bh_p));
  double d1f = static_cast<double>(d1) + 1.0;
  double d2f = static_cast<double>(d2) + 1.0;
  int64_t tc = std::clamp<int64_t>(static_cast<int64_t>(std::llround(1000.0 * std::sqrt(d2f / d1f))), 1, 100000);
  int64_t ts = std::clamp<int64_t>(static_cast<int64_t>(std::llround(1000.0 * std::sqrt(1000000.0 / d1f))), 1, 100000);
  return {tc, ts};
}

struct TreeNode {
  char kind = 0;
  int coord = 0;
  int64_t mid = 0;
  int reason = 0;
  int64_t um = 0, rm = 0;
  std::vector<std::array<int64_t, 3>> modes;
  int left = -1;
  int right = -1;
};

struct GapRecord {
  Box5 box;
  int worst_mode;
  long long worst_margin_d2;
};

struct SearchCtx {
  i128 a_i, b_i;
  const std::vector<GroupedCert>& gcerts;
  std::vector<int> uni_idxs;
  std::array<std::vector<int>, 41> mode1d_idxs;
  std::vector<TreeNode> nodes;
  int64_t splits = 0;
  int max_d = 0;
  bool scan_gaps = false;
  int gap_depth_cap = 86;
  std::vector<GapRecord> gaps;

  int check_dead(const Box5& b) {
    auto [r_inf, aux] = box_aux_d(b, a_i, b_i);
    if (r_inf >= 0) {
      int id = static_cast<int>(nodes.size());
      TreeNode nd; nd.kind = 'I'; nd.reason = r_inf;
      nodes.push_back(std::move(nd));
      return id;
    }
    auto [um, rm] = best_tan_cpp(b);
    if (h_tan_d(b, um, rm) > aux->H_max) {
      int id = static_cast<int>(nodes.size());
      TreeNode nd; nd.kind = 'T'; nd.um = um; nd.rm = rm;
      nodes.push_back(std::move(nd));
      return id;
    }
    return -1;
  }

  int try_clamp(const Box5& b, const BoxAux& aux, int depth, int fuel) {
    auto attempt = [&](int coord, i128 mid_i, bool dead_left) -> int {
      if (!(b[2 * coord] < mid_i && mid_i < b[2 * coord + 1])) return -1;
      int64_t mid = static_cast<int64_t>(mid_i);
      Box5 dead_b = b, live_b = b;
      if (dead_left) { dead_b[2 * coord + 1] = mid; live_b[2 * coord] = mid; }
      else           { dead_b[2 * coord] = mid;     live_b[2 * coord + 1] = mid; }
      int dead_id = check_dead(dead_b);
      if (dead_id < 0) return -1;
      splits++;
      int live_id = rec(live_b, depth, fuel - 1);
      int id = static_cast<int>(nodes.size());
      TreeNode nd; nd.kind = 'S'; nd.coord = coord; nd.mid = mid;
      nd.left = dead_left ? dead_id : live_id;
      nd.right = dead_left ? live_id : dead_id;
      nodes.push_back(std::move(nd));
      return id;
    };

    if (b[3] - b[2] > 4000 && b[3] > aux.e_bud_hi + 1000 && (b[3] - aux.e_bud_hi) * 3 > (b[3] - b[2])) {
      int r = attempt(1, std::max<i128>(b[2] + 1, aux.e_bud_hi + 1), false);
      if (r >= 0) return r;
    }
    i128 denom1 = aux.m2_hi - D_SCALE;
    if (b[5] - b[4] > 8000 && aux.m2_lo > 0 && denom1 > 0) {
      i128 h_rad = isqrt_ceil_128(ediv_pos(D_SCALE * denom1 * denom1 + aux.m2_lo - 1, aux.m2_lo)) + 200;
      i128 ha_lo = std::max(-a_i * D_SCALE - h_rad, -b_i * D_SCALE - h_rad);
      i128 ha_hi = std::min(-a_i * D_SCALE + h_rad, -b_i * D_SCALE + h_rad);
      if (ha_lo > b[4] && (ha_lo - b[4]) * 3 > (b[5] - b[4])) {
        int r = attempt(2, std::min<i128>(b[5] - 1, ha_lo), true);
        if (r >= 0) return r;
      }
      if (ha_hi < b[5] && (b[5] - ha_hi) * 3 > (b[5] - b[4])) {
        int r = attempt(2, std::max<i128>(b[4] + 1, ha_hi), false);
        if (r >= 0) return r;
      }
    }
    if (b[9] - b[8] > 8000) {
      if (-aux.H_max - 200 > b[8] && (-aux.H_max - b[8]) * 3 > (b[9] - b[8])) {
        int r = attempt(4, std::min<i128>(b[9] - 1, -aux.H_max - 2), true);
        if (r >= 0) return r;
      }
      if (aux.H_max + 200 < b[9] && (b[9] - aux.H_max) * 3 > (b[9] - b[8])) {
        int r = attempt(4, std::max<i128>(b[8] + 1, aux.H_max + 2), false);
        if (r >= 0) return r;
      }
    }
    if (b[7] - b[6] > 8000) {
      i128 p_bud = isqrt_ceil_128(D_SCALE * std::max<i128>(0, aux.e_bud_hi - b[2])) + 200;
      i128 dh_rad = isqrt_ceil_128(std::max<i128>(0, b[3] * aux.H_max)) + 300;
      i128 pa_lo = std::max(-p_bud, b[4] - dh_rad);
      i128 pa_hi = std::min(p_bud, b[5] + dh_rad);
      if (pa_lo > b[6] && (pa_lo - b[6]) * 3 > (b[7] - b[6])) {
        int r = attempt(3, std::min<i128>(b[7] - 1, pa_lo), true);
        if (r >= 0) return r;
      }
      if (pa_hi < b[7] && (b[7] - pa_hi) * 3 > (b[7] - b[6])) {
        int r = attempt(3, std::max<i128>(b[6] + 1, pa_hi), false);
        if (r >= 0) return r;
      }
    }
    return -1;
  }

  int rec(const Box5& b, int depth, int clamp_fuel) {
    if (depth > max_d) max_d = depth;
    auto [r_inf, aux] = box_aux_d(b, a_i, b_i);
    if (r_inf >= 0) {
      int id = static_cast<int>(nodes.size());
      TreeNode nd; nd.kind = 'I'; nd.reason = r_inf;
      nodes.push_back(std::move(nd));
      return id;
    }
    auto [um, rm] = best_tan_cpp(b);
    i128 htv = h_tan_d(b, um, rm);
    if (htv > aux->H_max) {
      int id = static_cast<int>(nodes.size());
      TreeNode nd; nd.kind = 'T'; nd.um = um; nd.rm = rm;
      nodes.push_back(std::move(nd));
      return id;
    }
    i128 h_lb = std::max<i128>(0, htv);

    std::vector<std::pair<int64_t, int64_t>> taus(gcerts.size());
    std::vector<i128> lv(gcerts.size(), 0);
    for (int ci : uni_idxs) {
      const auto& gc = gcerts[ci];
      auto [tc, ts] = choose_tau_cpp(gc, b, *aux, h_lb);
      taus[ci] = {tc, ts};
      i128 v = eval_core_d(gc, *gc.mx, b, *aux, h_lb, tc, ts);
      if (v > 0) {
        int id = static_cast<int>(nodes.size());
        TreeNode nd; nd.kind = 'U'; nd.um = um; nd.rm = rm;
        nd.modes.push_back({ci, tc, ts});
        nodes.push_back(std::move(nd));
        return id;
      }
      lv[ci] = v + *gc.mx;
    }

    std::vector<std::array<int64_t, 3>> winners;
    winners.reserve(41);
    bool all_ok = true;
    int worst_m = 0;
    i128 worst_v = D4_SCALE;
    for (int m_i = 0; m_i < 41; ++m_i) {
      i128 best_mv = -D4_SCALE;
      std::array<int64_t, 3> bt{0, 1, 1};
      for (int ci : uni_idxs) {
        i128 v = lv[ci] - *gcerts[ci].rhs_41[m_i];
        if (v > best_mv) {
          best_mv = v;
          bt = {ci, taus[ci].first, taus[ci].second};
          if (v > 0) break;
        }
      }
      if (best_mv <= 0) {
        for (int ci : mode1d_idxs[m_i]) {
          auto [tc, ts] = choose_tau_cpp(gcerts[ci], b, *aux, h_lb);
          i128 v = eval_core_d(gcerts[ci], *gcerts[ci].rhs_41[m_i], b, *aux, h_lb, tc, ts);
          if (v > best_mv) {
            best_mv = v;
            bt = {ci, tc, ts};
            if (v > 0) break;
          }
        }
      }
      if (best_mv <= 0) {
        all_ok = false;
        if (best_mv < worst_v) { worst_v = best_mv; worst_m = m_i; }
        if (!scan_gaps || depth < gap_depth_cap) break;
      } else {
        winners.push_back(bt);
      }
    }
    if (all_ok) {
      int id = static_cast<int>(nodes.size());
      TreeNode nd; nd.kind = 'M'; nd.um = um; nd.rm = rm; nd.modes = std::move(winners);
      nodes.push_back(std::move(nd));
      return id;
    }

    if (clamp_fuel > 0) {
      int cl = try_clamp(b, *aux, depth, clamp_fuel);
      if (cl >= 0) return cl;
    }

    constexpr double W[5] = {4.5, 2.2, 2.8, 2.2, 1.05};
    int best_c = -1;
    double best_sc = -1.0;
    for (int c = 0; c < 5; ++c) {
      i128 len = b[2 * c + 1] - b[2 * c];
      if (len > 1) {
        double sc = W[c] * static_cast<double>(len);
        if (sc > best_sc) { best_sc = sc; best_c = c; }
      }
    }
    if (scan_gaps && (best_c < 0 || depth >= gap_depth_cap)) {
      gaps.push_back({b, worst_m, static_cast<long long>(worst_v)});
      int id = static_cast<int>(nodes.size());
      TreeNode nd; nd.kind = 'I'; nd.reason = 0;
      nodes.push_back(std::move(nd));
      return id;
    }
    if (best_c < 0 || depth >= 140) {
      std::cerr << "UNCOVERED BOX mode=" << worst_m << " v=" << static_cast<long long>(worst_v)
                << " depth=" << depth << " m=[" << static_cast<long long>(b[0]) << "," << static_cast<long long>(b[1])
                << "] e=[" << static_cast<long long>(b[2]) << "," << static_cast<long long>(b[3])
                << "] h=[" << static_cast<long long>(b[4]) << "," << static_cast<long long>(b[5])
                << "] p=[" << static_cast<long long>(b[6]) << "," << static_cast<long long>(b[7])
                << "] s=[" << static_cast<long long>(b[8]) << "," << static_cast<long long>(b[9]) << "]\n";
      std::exit(2);
    }
    int64_t lo_c = static_cast<int64_t>(b[2 * best_c]);
    int64_t hi_c = static_cast<int64_t>(b[2 * best_c + 1]);
    int64_t mid = (best_c == 4 && lo_c < -20000 && hi_c > 20000) ? 0 : (lo_c + (hi_c - lo_c) / 2);
    Box5 bl = b; bl[2 * best_c + 1] = mid;
    Box5 br = b; br[2 * best_c] = mid;
    splits++;
    int l_id = rec(bl, depth + 1, 8);
    int r_id = rec(br, depth + 1, 8);
    int id = static_cast<int>(nodes.size());
    TreeNode nd; nd.kind = 'S'; nd.coord = best_c; nd.mid = mid; nd.left = l_id; nd.right = r_id;
    nodes.push_back(std::move(nd));
    return id;
  }
};

static void collect_used(const std::vector<TreeNode>& nodes, int root_id, std::set<int>& used) {
  std::vector<int> stk = {root_id};
  while (!stk.empty()) {
    int u = stk.back(); stk.pop_back();
    const auto& nd = nodes[u];
    if (nd.kind == 'S') { stk.push_back(nd.right); stk.push_back(nd.left); }
    else if (nd.kind == 'U' || nd.kind == 'M') {
      for (const auto& m : nd.modes) used.insert(static_cast<int>(m[0]));
    }
  }
}

static void emit_tree(std::ostream& os, const std::vector<TreeNode>& nodes, int root_id, const std::map<int, int>& remap) {
  std::vector<int> stk = {root_id};
  while (!stk.empty()) {
    int u = stk.back(); stk.pop_back();
    const auto& nd = nodes[u];
    if (nd.kind == 'S') {
      os << "S " << nd.coord << " " << nd.mid << "\n";
      stk.push_back(nd.right);
      stk.push_back(nd.left);
    } else if (nd.kind == 'I') {
      os << "I " << nd.reason << "\n";
    } else if (nd.kind == 'T') {
      os << "T " << nd.um << " " << nd.rm << "\n";
    } else if (nd.kind == 'U') {
      os << "U " << nd.um << " " << nd.rm << " " << remap.at(static_cast<int>(nd.modes[0][0]))
         << " " << nd.modes[0][1] << " " << nd.modes[0][2] << "\n";
    } else if (nd.kind == 'M') {
      os << "M " << nd.um << " " << nd.rm;
      for (const auto& m : nd.modes) {
        os << " " << remap.at(static_cast<int>(m[0])) << " " << m[1] << " " << m[2];
      }
      os << "\n";
    }
  }
}

int main(int argc, char** argv) {
  require_cond(argc >= 4, "usage: build_kdtree <in_pool.json> <out_active_indices.json> <out_kdtree.txt> [--scan-gaps <gaps.txt>]");
  bool scan_gaps = (argc >= 6 && std::string(argv[4]) == "--scan-gaps");
  std::string gaps_path = scan_gaps ? argv[5] : "";

  std::string jtxt = read_text_or_gz(argv[1]);
  JsonReader jr{jtxt, 0};
  jr.expect('{');
  std::string schema;
  std::vector<FullCertInput> raw_a2, raw_b;
  while (true) {
    std::string k = jr.read_str();
    jr.expect(':');
    if (k == "schema") schema = jr.read_str();
    else if (k == "A2") raw_a2 = jr.read_cert_list();
    else if (k == "B") raw_b = jr.read_cert_list();
    else fail("unknown key");
    if (jr.try_consume('}')) break;
    jr.expect(',');
  }

  std::vector<GroupedCert> gc_a2, gc_b;
  for (const auto& fc : raw_a2) gc_a2.push_back(compile_full_cert(fc, 1, 1));
  for (const auto& fc : raw_b) gc_b.push_back(compile_full_cert(fc, 1, 0));
  std::cout << "Compiled pool: A2=" << gc_a2.size() << ", B=" << gc_b.size() << std::endl;

  auto run_branch = [&](i128 ai, i128 bi, const Box5& root, const std::vector<GroupedCert>& gcs, bool do_scan) {
    SearchCtx ctx{ai, bi, gcs, {}, {}, {}, 0, 0, do_scan, 88, {}};
    for (int i = 0; i < static_cast<int>(gcs.size()); ++i) {
      if (gcs[i].mx.has_value()) ctx.uni_idxs.push_back(i);
      else {
        for (int m = 0; m < 41; ++m) {
          if (gcs[i].rhs_41[m].has_value()) ctx.mode1d_idxs[m].push_back(i);
        }
      }
    }
    for (int m = 0; m < 41; ++m) {
      std::sort(ctx.mode1d_idxs[m].begin(), ctx.mode1d_idxs[m].end(),
                [&](int a, int b) { return *gcs[a].rhs_41[m] < *gcs[b].rhs_41[m]; });
    }
    int root_id = ctx.rec(root, 0, 16);
    return std::make_pair(std::move(ctx), root_id);
  };

  constexpr Box5 ROOT_A2 = {1187500, 1618035, 0, 614740, -2100000, 100000, -1000000, 1000000, -1618100, 1618100};
  constexpr Box5 ROOT_B  = {1280776, 1618035, 0, 614740, -2100000, 100000, -1000000, 1000000, -1618100, 1618100};

  auto [ctx_a2, root_a2] = run_branch(1, 1, ROOT_A2, gc_a2, false);
  std::cout << "A2 covered! splits=" << ctx_a2.splits << " max_d=" << ctx_a2.max_d << std::endl;
  auto [ctx_b, root_b] = run_branch(1, 0, ROOT_B, gc_b, scan_gaps);
  std::cout << "B finished! splits=" << ctx_b.splits << " max_d=" << ctx_b.max_d << " gaps=" << ctx_b.gaps.size() << std::endl;

  if (scan_gaps) {
    std::ofstream gf(gaps_path);
    for (const auto& g : ctx_b.gaps) {
      gf << g.worst_mode << " " << g.worst_margin_d2;
      for (int k = 0; k < 10; ++k) gf << " " << static_cast<long long>(g.box[k]);
      gf << "\n";
    }
    return 0;
  }

  std::set<int> used_a2, used_b;
  collect_used(ctx_a2.nodes, root_a2, used_a2);
  collect_used(ctx_b.nodes, root_b, used_b);

  std::map<int, int> map_a2, map_b;
  std::vector<int> act_a2, act_b;
  for (int x : used_a2) { map_a2[x] = static_cast<int>(act_a2.size()); act_a2.push_back(x); }
  for (int x : used_b)  { map_b[x]  = static_cast<int>(act_b.size());  act_b.push_back(x);  }

  std::ofstream af(argv[2]);
  af << "{\"A2\":[";
  for (size_t i = 0; i < act_a2.size(); ++i) { if (i) af << ","; af << act_a2[i]; }
  af << "],\"B\":[";
  for (size_t i = 0; i < act_b.size(); ++i)  { if (i) af << ","; af << act_b[i]; }
  af << "]}\n";

  std::ofstream kf(argv[3]);
  kf << "HEADER higher-mahler-subgolden-kdtree-v1\n";
  kf << "BRANCH A2 1 1 1187500 1618035 0 614740 -2100000 100000 -1000000 1000000 -1618100 1618100\n";
  emit_tree(kf, ctx_a2.nodes, root_a2, map_a2);
  kf << "END_BRANCH A2\n";
  kf << "BRANCH B 1 0 1280776 1618035 0 614740 -2100000 100000 -1000000 1000000 -1618100 1618100\n";
  emit_tree(kf, ctx_b.nodes, root_b, map_b);
  kf << "END_BRANCH B\n";
  std::cout << "Active certs: A2=" << act_a2.size() << ", B=" << act_b.size() << std::endl;
  return 0;
}
