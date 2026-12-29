module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import TruthMines.Results.QuinticDelPezzoManin.PolytopeSum

/-!
# Manin–Peyre Conjecture for Non-Split `(1, 1, 2)` Smooth Quintic Del Pezzo Surfaces over `ℚ`

This module states and proves the full Manin–Peyre conjecture—including Peyre's exact Tamagawa
leading constant `peyreConstant d = (1 / 24) · τ_∞(S_d) · lim_{N → ∞} ∏_{p ≤ N} τ_p(S_d) > 0`
and an explicit `O_d(B (log B)² log log B)` error term—for every fixed non-split `(1, 1, 2)` smooth
quintic del Pezzo surface

`S_d : y₀ (x₀ x₁ - d x₂²) + y₁ x₂ (x₀ - x₁) = 0  ⊂  ℙ²_ℚ × ℙ¹_ℚ`

(`d : ℤ`, `¬ IsSquare d`, Picard rank `ρ(S_d) = 4`), counting rational points in the open
complement `U_d ⊂ S_d` of all ten geometric `(-1)`-curves with respect to the `ℓ_∞` biprojective
anticanonical height `H(x) H(y) ≤ B` on the normal form `S_d`.

Note that `¬ IsSquare d` automatically excludes `d = 0` and `d = 1`, and `S_{d₁} ≅_ℚ S_{d₂}` if
and only if `d₁ / d₂ ∈ (ℚˣ)²`: explicitly, for `c ∈ ℚˣ` with `c² d ∈ ℤ`, the map
`([x₀ : x₁ : x₂], [y₀ : y₁]) ↦ ([x₀ : x₁ : c x₂], [c y₀ : y₁])` defines a `ℚ`-isomorphism
`S_{c² d} ≅_ℚ S_d` that pulls back the `ℓ_∞` biprojective height `H(x) H(y)` on `S_d` to a
rescaled anticanonical height on `S_{c² d}` when `|c| ≠ 1`. Since every rational square class in
`ℚˣ / (ℚˣ)² \ {1}` has a unique squarefree integer representative `d ∈ ℤ \ {0, 1}`, restricting `d`
to squarefree integers `d ∉ {0, 1}` furnishes one canonical anticanonical height per `ℚ`-isomorphism
class (while our theorems hold directly for every non-square `d : ℤ`).
Prior to this formalization, to the best of our knowledge and as surveyed in Heath-Brown and
Loughran (`arXiv:2506.02829`, June 2025, §1.1), among non-split `(1, 1, 2)` quintic del Pezzo
surfaces over `ℚ`, Manin's asymptotic was known only for the Gaussian splitting field `ℚ(i)`
(`d = -c²` with `c ≠ 0`, proved for a standard anticanonical height on `S_{-1}` by de la Bretèche
and Fouvry, *J. Reine Angew. Math.* **576** (2004), 63–122), while Heath-Brown and Loughran
(`arXiv:2506.02829`) established order-of-magnitude bounds
`B (log B)³ ≪ #(openPoints d B) ≪ B (log B)³` (Theorem 1.1) and the half-cone asymptotic for
`N₁(U_d, B)` (`H(x) ≤ H(y)`, equation (1.2), Theorem 1.3). Every quadratic splitting field
`ℚ(√d) ≠ ℚ(i)` (`¬ IsSquare d ∧ ¬ IsSquare (-d)`, covering all real quadratic fields `d > 1` and
all imaginary quadratic fields `ℚ(√d) ≠ ℚ(i)`) is newly resolved here; for each fixed non-square
integer `d : ℤ`, our theorems establish the full Manin–Peyre asymptotic as `B → ∞` (with a
`d`-dependent implied constant `C = C(d) > 0` in `O_d(B (log B)² log log B)`) for the specific
`ℓ_∞` biprojective anticanonical height `H(x) H(y)` on `S_d` (transferring to arbitrary adelic
anticanonical metrics would require an equidistribution theorem analogous to Heath-Brown and
Loughran's Theorem 1.5, not proved here).
-/

open Finset Filter
open scoped Topology

@[expose] public section

noncomputable section

namespace QuinticDelPezzoManin

/-- **Strict positivity of Peyre's Tamagawa constant**:
For every non-square integer `d`, the real density `τ_∞(S_d)` and the ordered prime-cutoff Euler
product `lim_{N → ∞} ∏_{p ≤ N} τ_p(S_d)` (`eulerProductAdic d`) converge to strictly positive real
numbers, so `0 < peyreConstant d`. -/
theorem peyreConstant_pos {d : ℤ} (hd : ¬ IsSquare d) :
    0 < peyreConstant d :=
  peyreConstant_pos_of_not_isSquare hd

/-- **Quantitative Manin–Peyre asymptotic with `O_d(B (log B)² log log B)` error term**:
For every non-square integer `d`, there exists `C > 0` such that for all `B ≥ 16`,
`|#(openPoints d B) - peyreConstant d · B · (log B)³| ≤ C · B · (log B)² · log (log B)`. -/
theorem manin_peyre_error {d : ℤ} (hd : ¬ IsSquare d) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 16 ≤ B →
      |(#(openPoints d B) : ℝ) - peyreConstant d * B * (Real.log B) ^ 3| ≤
        C * B * (Real.log B) ^ 2 * Real.log (Real.log B) := by
  have hd_ne : d ≠ 0 := fun h0 => hd ⟨0, by rw [h0]; ring⟩
  have htau_pos : 0 < tauInfty d := tauInfty_pos hd_ne
  obtain ⟨C_ch, hCch_pos, hch⟩ := chamberPoints_sieve_main hd
  obtain ⟨C_poly, hCpoly_pos, hpoly⟩ := sum_outerNatPolytope_normSieveWeight_approx hd
  refine ⟨3 * C_ch + tauInfty d * C_poly, by positivity, fun B hB => ?_⟩
  have hB_pos : 0 < B := by linarith
  set S_poly : ℝ := ∑ t ∈ outerNatPolytope B (shaveT3 B),
    normSieveWeight d t.1 t.2.1 t.2.2 / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ))
  have hopen_eq : (#(openPoints d B) : ℝ) =
      (#(chamberPoints d B 0) : ℝ) + (#(chamberPoints d B 1) : ℝ) +
        (#(chamberPoints d B 2) : ℝ) := by
    exact_mod_cast card_openPoints_eq_sum_chambers hd B
  have h0 := hch 0 B hB
  have h1 := hch 1 B hB
  have h2 := hch 2 B hB
  have hsum_ch :
      |(#(openPoints d B) : ℝ) - tauInfty d * baseSieveConst d * B * S_poly| ≤
        3 * C_ch * B * (Real.log B) ^ 2 * Real.log (Real.log B) := by
    rw [hopen_eq]
    have hrew :
        ((#(chamberPoints d B 0) : ℝ) + (#(chamberPoints d B 1) : ℝ) +
            (#(chamberPoints d B 2) : ℝ)) -
          tauInfty d * baseSieveConst d * B * S_poly =
        ((#(chamberPoints d B 0) : ℝ) - (1 / 3 : ℝ) * tauInfty d * baseSieveConst d * B * S_poly) +
          ((#(chamberPoints d B 1) : ℝ) - (1 / 3 : ℝ) * tauInfty d * baseSieveConst d * B * S_poly) +
          ((#(chamberPoints d B 2) : ℝ) - (1 / 3 : ℝ) * tauInfty d * baseSieveConst d * B * S_poly) := by
      ring
    rw [hrew]
    have t1 := abs_add_le
      (((#(chamberPoints d B 0) : ℝ) - (1 / 3 : ℝ) * tauInfty d * baseSieveConst d * B * S_poly) +
        ((#(chamberPoints d B 1) : ℝ) - (1 / 3 : ℝ) * tauInfty d * baseSieveConst d * B * S_poly))
      ((#(chamberPoints d B 2) : ℝ) - (1 / 3 : ℝ) * tauInfty d * baseSieveConst d * B * S_poly)
    have t2 := abs_add_le
      ((#(chamberPoints d B 0) : ℝ) - (1 / 3 : ℝ) * tauInfty d * baseSieveConst d * B * S_poly)
      ((#(chamberPoints d B 1) : ℝ) - (1 / 3 : ℝ) * tauInfty d * baseSieveConst d * B * S_poly)
    linarith
  have hpoly_scaled :
      |tauInfty d * baseSieveConst d * B * S_poly - peyreConstant d * B * (Real.log B) ^ 3| ≤
        (tauInfty d * C_poly) * B * (Real.log B) ^ 2 * Real.log (Real.log B) := by
    have hrew :
        tauInfty d * baseSieveConst d * B * S_poly - peyreConstant d * B * (Real.log B) ^ 3 =
          (tauInfty d * B) *
            (baseSieveConst d * S_poly - alphaPeyre * eulerProductAdic d * (Real.log B) ^ 3) := by
      unfold peyreConstant; ring
    rw [hrew, abs_mul, abs_of_pos (mul_pos htau_pos hB_pos)]
    calc (tauInfty d * B) *
          |baseSieveConst d * S_poly - alphaPeyre * eulerProductAdic d * (Real.log B) ^ 3|
        ≤ (tauInfty d * B) * (C_poly * (Real.log B) ^ 2 * Real.log (Real.log B)) :=
          mul_le_mul_of_nonneg_left (hpoly B hB) (mul_nonneg htau_pos.le hB_pos.le)
      _ = (tauInfty d * C_poly) * B * (Real.log B) ^ 2 * Real.log (Real.log B) := by ring
  have htri := abs_sub_le (#(openPoints d B) : ℝ)
    (tauInfty d * baseSieveConst d * B * S_poly)
    (peyreConstant d * B * (Real.log B) ^ 3)
  have hrhs :
      3 * C_ch * B * (Real.log B) ^ 2 * Real.log (Real.log B) +
        (tauInfty d * C_poly) * B * (Real.log B) ^ 2 * Real.log (Real.log B) =
      (3 * C_ch + tauInfty d * C_poly) * B * (Real.log B) ^ 2 * Real.log (Real.log B) := by ring
  linarith

/-- **Manin–Peyre Conjecture for non-split `(1, 1, 2)` smooth quintic del Pezzo surfaces**:
For every non-square integer `d`,
`#(openPoints d B) / (B (log B)³) → peyreConstant d` as `B → ∞`. -/
theorem manin_peyre_nonsplit_quintic_del_pezzo {d : ℤ} (hd : ¬ IsSquare d) :
    Tendsto (fun B : ℝ => (#(openPoints d B) : ℝ) / (B * (Real.log B) ^ 3))
      atTop (𝓝 (peyreConstant d)) := by
  obtain ⟨C, hC_pos, herr⟩ := manin_peyre_error hd
  have hlog_div : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero)
  have hll_div : Tendsto (fun B : ℝ => C * (Real.log (Real.log B) / Real.log B)) atTop (𝓝 0) := by
    simpa [mul_zero] using (hlog_div.comp Real.tendsto_log_atTop).const_mul C
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hll_div ε hε),
    Real.tendsto_log_atTop.eventually_gt_atTop 1,
    eventually_ge_atTop (16 : ℝ)] with B hB1 hlogB_gt1 hB16
  rw [Real.dist_eq] at hB1 ⊢
  rw [sub_zero] at hB1
  have hB_pos : 0 < B := by linarith
  have hlogB_pos : 0 < Real.log B := by linarith
  have hllB_pos : 0 < Real.log (Real.log B) := Real.log_pos hlogB_gt1
  have hdenom_pos : 0 < B * (Real.log B) ^ 3 := by positivity
  have hdiff_eq :
      (#(openPoints d B) : ℝ) / (B * (Real.log B) ^ 3) - peyreConstant d =
        ((#(openPoints d B) : ℝ) - peyreConstant d * B * (Real.log B) ^ 3) /
          (B * (Real.log B) ^ 3) := by
    field_simp [hB_pos.ne', hlogB_pos.ne']
  rw [hdiff_eq, abs_div, abs_of_pos hdenom_pos]
  have hbound :
      |(#(openPoints d B) : ℝ) - peyreConstant d * B * (Real.log B) ^ 3| /
          (B * (Real.log B) ^ 3) ≤
        C * (Real.log (Real.log B) / Real.log B) := by
    calc |(#(openPoints d B) : ℝ) - peyreConstant d * B * (Real.log B) ^ 3| /
            (B * (Real.log B) ^ 3)
        ≤ (C * B * (Real.log B) ^ 2 * Real.log (Real.log B)) / (B * (Real.log B) ^ 3) :=
          div_le_div_of_nonneg_right (herr B hB16) hdenom_pos.le
      _ = C * (Real.log (Real.log B) / Real.log B) := by
        field_simp [hB_pos.ne', hlogB_pos.ne']
  have hrhs_pos : 0 < C * (Real.log (Real.log B) / Real.log B) := by positivity
  rw [abs_of_pos hrhs_pos] at hB1
  exact lt_of_le_of_lt hbound hB1

end QuinticDelPezzoManin
