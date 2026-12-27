module
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.UnitaryDual
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# A length-32 bound for the SU(2) temporal Wilson density

Compute an upper bound on the genuine Bessel coefficients, then
control every nonconstant term of the normalized transition kernel.
-/

@[expose] public section
namespace TemporalBridge
open TruthMines.Core.MeasureTheory.GaugeTheory
open SU2WilsonBessel
open Finset
noncomputable section

private theorem cf_box (n : ℕ) {l u : ℝ} (hl : 0 ≤ l)
    (h : l ≤ adjacentRatio (n+1) 10 ∧ adjacentRatio (n+1) 10 ≤ u) :
    10/(2*((n+1:ℕ):ℝ)+10*u) ≤ adjacentRatio n 10 ∧
    adjacentRatio n 10 ≤ 10/(2*((n+1:ℕ):ℝ)+10*l) := by
  rw [adjacentRatio_eq_cf n]
  have hh := hl.trans h.1
  exact ⟨div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith),
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)⟩

theorem adjacent_bound {β : ℝ} (hβ : 0 ≤ β) (hb : β ≤ 10)
    {n : ℕ} (hn : 1 ≤ n) : adjacentRatio n β ≤ 6/7 := by
  refine le_trans (adjacentRatio_monoOn_nonneg n hβ (hβ.trans hb) hb) ?_
  by_cases h : 5 ≤ n
  · rw [adjacentRatio_eq_cf n]
    have hx := adjacentRatio_nonneg (n+1) (by norm_num : (0:ℝ) ≤ 10)
    have hy : (6:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast (show 6 ≤ n+1 by omega)
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h8 := And.intro (adjacentRatio_nonneg 8 (by norm_num : (0:ℝ) ≤ 10))
      (adjacentRatio_lt_one 8 10).le
  have h7 := cf_box 7 le_rfl h8
  norm_num at h7
  have h6 := cf_box 6 (by norm_num) h7
  norm_num at h6
  have h5 := cf_box 5 (by norm_num) h6
  norm_num at h5
  have h4 := cf_box 4 (by norm_num) h5
  norm_num at h4
  have h3 := cf_box 3 (by norm_num) h4
  norm_num at h3
  have h2 := cf_box 2 (by norm_num) h3
  norm_num at h2
  have h1 := cf_box 1 (by norm_num) h2
  norm_num at h1
  interval_cases n <;> linarith

theorem ratio {β : ℝ} (hβ : 0 ≤ β) (hb : β ≤ 10) (m : ℕ) :
    normalizedRatio m β ≤ (6/7)^m := by
  unfold normalizedRatio
  calc
    _ ≤ ∏ _ ∈ range m, (6/7 : ℝ) := prod_le_prod₀
          (fun _ _ => adjacentRatio_nonneg _ hβ)
          (fun _ _ => adjacent_bound hβ hb (by omega))
    _ = _ := by rw [prod_const, card_range]

theorem density_ratio :
    4*(6/7:ℝ)^32 < 1/33 := by norm_num

theorem term {u : ℝ} (hu : 0 ≤ u) (h : u ≤ 6/7)
    {k : ℕ} (hk : 32 ≤ k) :
    4 * u^k ≤ (1/33:ℝ) := by
  have h₁ := pow_le_pow_left₀ hu h k
  have h₂ := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 6/7) (by norm_num) hk
  linarith [density_ratio]

theorem geometric {β : ℝ} (hβ : 0 ≤ β) (hb : β ≤ 10)
    (m k : ℕ) (hk : 32 ≤ k) :
    (((m+1:ℕ):ℝ))^2 * (normalizedRatio m β)^k ≤ (1/33:ℝ)^m := by
  have hm : ((m+1:ℕ):ℝ) ≤ 2^m := by
    induction m with
    | zero => norm_num
    | succ m ih => push_cast at *; rw [pow_succ]; linarith
  calc
    _ ≤ (2^m)^2 * (((6/7:ℝ)^m)^k) := by
          gcongr
          · exact pow_nonneg (normalizedRatio_nonneg _ hβ) _
          · exact normalizedRatio_nonneg _ hβ
          · exact ratio hβ hb _
    _ = (4*(6/7:ℝ)^k)^m := by
      rw [← pow_mul, mul_comm m 2, pow_mul, ← pow_mul (6/7:ℝ), mul_comm m k, pow_mul,
        mul_pow]
      norm_num
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
      (term (by norm_num) le_rfl hk) _

theorem majorant :
    Summable fun m : ℕ => ((m+1:ℕ):ℝ)^2 * (6/7:ℝ)^m := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 2
    (by norm_num : ‖(6/7:ℝ)‖ < 1)
  have ht := ((summable_nat_add_iff 1).mpr h).mul_right (7/6:ℝ)
  apply ht.congr
  intro n
  rw [pow_succ]
  ring

theorem uniform_decay {β s : ℝ} (hβ : 0 ≤ β) (hb : β ≤ 10)
    (χ : ℕ → ℝ) (hχ : ∀ m, |χ m| ≤ ((m+1:ℕ):ℝ)) (hz : χ 0 = 1)
    (k : ℕ) (hk : 32 ≤ k)
    (hs : HasSum (fun m => ((m+1:ℕ):ℝ)*(normalizedRatio m β)^k * χ m) s) :
    |s-1| ≤ 1/32 := by
  have h := hs.sub (hasSum_ite_eq (0:ℕ) (1:ℝ))
  have he := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/33)
    (by norm_num)).sub (hasSum_ite_eq (0:ℕ) (1:ℝ))
  rw [← Real.norm_eq_abs]
  apply le_trans (h.norm_le_of_bounded he ?_) (by norm_num)
  intro m
  by_cases hm : m = 0
  · simp [hm, hz, normalizedRatio]
  · simp only [ite_eq_right hm, sub_zero]
    have hn := normalizedRatio_nonneg m hβ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity :
        0 ≤ ((m+1:ℕ):ℝ) * normalizedRatio m β ^ k)]
    apply le_trans (mul_le_mul_of_nonneg_left (hχ m) (by positivity))
    nlinarith only [geometric hβ hb m k hk]

/-- An elementary spatial Wilson plaquette reads at most eight coarse
variables. Each coarse variable is touched by at most 8 * 32 such terms. -/
theorem row {b δ : ℝ} (hb : b ≤ 1/4096) (hd : δ ≤ 1/32) :
    2*δ+7*(8*32)*b ≤ 1/2 := by linarith

theorem chain_decay {I : Type*} [Fintype I] (C : I → I → ℝ) (v : I → ℝ)
    (hC : ∀ i j, 0 ≤ C i j) (hrow : ∀ i, ∑ j, C i j ≤ 1/2)
    (h : ∀ i, v i ≤ 1) (d : I → ℕ)
    (hi : ∀ i, 0 < d i → v i ≤ ∑ j, C i j * v j)
    (hs : ∀ i j, 0 < C i j → d i ≤ d j + 1)
    (k : ℕ) : ∀ i, k ≤ d i → v i ≤ (1/2)^k := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    intro i hd
    refine (hi i (by omega)).trans ?_
    rw [pow_succ']
    apply le_trans _ (mul_le_mul_of_nonneg_right (hrow i) (by positivity))
    rw [sum_mul]
    apply sum_le_sum
    intro j _
    rcases (hC i j).eq_or_lt with hx | hx
    · simp [← hx]
    · have hh := hs i j hx
      exact mul_le_mul_of_nonneg_left (ih j (by omega)) hx.le

theorem separator {δ : ℝ}
    (hd : δ ≤ 4 * 3 * (2 * 8192)^3 * (1/2)^61) :
    δ < 1 ∧ 4*δ/(1-δ) ≤ 1/80 := by
  have h : δ ≤ 3/131072 := hd.trans (by norm_num)
  have hp : 0 < 1-δ := by linarith
  rw [div_le_iff₀ hp]
  constructor <;> linarith


open _root_.MeasureTheory CompactGraph CompactHarmonic

abbrev G := SUN 2

theorem spin_to_trace (m : ℕ) (g : G) :
    ((spinDualEquiv m).representative.matrices g).1.trace = (spinCharacter m g : ℂ) := by
  rw [← spinDualEquiv_character]
  let a := spinDualEquiv m
  change _ = LinearMap.trace ℂ (Fin a.dimension → ℂ) (a.representative.matrices g).1.toLin'
  simp [a]

private theorem trace_convolution (a b : IrrepClass G) [Decidable (a=b)] (x : G) :
    (∫ g, (a.representative.matrices g).1.trace *
      (b.representative.matrices (x*g⁻¹)).1.trace ∂sunHaar 2) =
      if a=b then (b.representative.matrices x).1.trace / (b.dimension:ℂ) else 0 := by
  classical
  let A := a.representative.matrices
  let B := b.representative.matrices
  let I := Fin a.dimension
  let J := Fin b.dimension
  have expand (g : G) : (A g).1.trace * (B (x*g⁻¹)).1.trace =
      ∑ i : J, ∑ j : J, ∑ t : I, (B x).1 i j * ((A g).1 t t * star ((B g).1 i j)) := by
    rw [map_mul, map_inv]
    change (A g).1.trace * ((B x).1 * (B g).1.conjTranspose).trace = _
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [sum_mul]
    apply sum_congr rfl
    intro t _
    ring
  have hint (i j : J) (t : I) : Integrable (fun g => (B x).1 i j *
      ((A g).1 t t * star ((B g).1 i j))) (sunHaar 2) := by
    have cA := (continuous_subtype_val.matrix_elem t t).comp a.representative.continuous_matrices
    have cB := (continuous_subtype_val.matrix_elem i j).comp b.representative.continuous_matrices
    exact (continuous_const.mul (cA.mul cB.star)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (∫ g, (A g).1.trace * (B (x*g⁻¹)).1.trace ∂sunHaar 2) = _
  simp_rw [expand]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun t _ => hint i j t]
  simp_rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun t _ => hint _ j t,
    integral_finsetSum _ fun t _ => hint _ _ t, integral_const_mul]
  let := b.representative.irreducible_matrices
  by_cases h : a=b
  · subst a
    have : Nonempty (Fin b.dimension) := ⟨⟨0, Nat.succ_pos _⟩⟩
    dsimp only [A, B, I, J]
    simp only [schurCoefficients_self (sunHaar 2) b.representative.matrices b.representative.continuous_matrices,
      Fintype.card_fin, ite_true]
    simp [ite_and, mul_ite, ite_div, Matrix.trace, Matrix.diag, sum_div]
    simp only [div_eq_mul_inv]
  · let := a.representative.irreducible_matrices
    let := inequivalent_representatives (Ne.symm h)
    simp_rw [schurCoefficients_of_inequivalent (sunHaar 2) B A b.representative.continuous_matrices
      a.representative.continuous_matrices]
    simp [h]

theorem spin_convolution (m n : ℕ) (x : G) :
    (∫ g, spinCharacter m g * spinCharacter n (x*g⁻¹) ∂sunHaar 2) =
      if m=n then spinCharacter m x / ((m+1:ℕ):ℝ) else 0 := by
  classical
  have h := trace_convolution (spinDualEquiv m) (spinDualEquiv n) x
  simp only [spin_to_trace, spinDualEquiv_dimension, EmbeddingLike.apply_eq_iff_eq,
    ← Complex.ofReal_mul, integral_complex_ofReal] at h
  apply Complex.ofReal_injective
  by_cases he : m=n
  · simpa [he] using h
  · simpa [he] using h

private def charC (m : ℕ) : C(G,ℝ) :=
  ⟨spinCharacter m, (Polynomial.Chebyshev.U ℝ (m:ℤ)).continuous.comp continuous_halfTrace⟩

private def shift (x : G) : C(G,G) := ⟨fun g => x*g⁻¹, by fun_prop⟩

private theorem cov_int (f h : C(G,ℝ)) (τ : C(G,G)) :
    Integrable (fun g => f g * h (τ g)) (sunHaar 2) :=
  (f.continuous.mul (h.continuous.comp τ.continuous)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private def pairing (f : C(G,ℝ)) (τ : C(G,G)) : C(G,ℝ) →ₗ[ℝ] ℝ where
  toFun h := ∫ g, f g * h (τ g) ∂sunHaar 2
  map_add' h k := by
    simp only [ContinuousMap.add_apply, mul_add]
    exact integral_add (cov_int f h τ) (cov_int f k τ)
  map_smul' r h := by
    simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← integral_const_mul]
    simp only [mul_left_comm r]

private def test (f : C(G,ℝ)) (τ : C(G,G)) : C(G,ℝ) →L[ℝ] ℝ :=
  (pairing f τ).mkContinuous ‖f‖ fun h => by
    have hh := norm_integral_le_of_norm_le_const (μ := sunHaar 2) (C := ‖f‖*‖h‖)
      (f := fun g : G => f g * h (τ g))
      (ae_of_all _ fun g => by
        rw [norm_mul]
        exact mul_le_mul (ContinuousMap.norm_coe_le_norm f g)
          (ContinuousMap.norm_coe_le_norm h (τ g)) (norm_nonneg _) (norm_nonneg _))
    simpa [pairing, Measure.real_def] using hh

theorem eigen {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) (x : G) :
    (∫ g, spinCharacter m g * wilsonNormalizedKernelContinuous β (x*g⁻¹) ∂sunHaar 2) =
      normalizedRatio m β * spinCharacter m x := by
  have h := (test (charC m) (shift x)).hasSum
    (hasSum_wilsonNormalizedCharacterExpansion_uniform hβ)
  refine h.unique ((hasSum_ite_eq' m (normalizedRatio m β * spinCharacter m x)).congr_fun ?_)
  intro n
  change (∫ g, spinCharacter m g *
      (((n+1:ℕ):ℝ) * wilsonNormalizedCoeff n β * spinCharacter n (x*g⁻¹)) ∂sunHaar 2) = _
  simp_rw [mul_left_comm _ (((n+1:ℕ):ℝ) * wilsonNormalizedCoeff n β)]
  rw [integral_const_mul, spin_convolution, wilsonNormalizedCoeff_eq_normalizedRatio n hβ]
  by_cases he : m=n
  · subst n
    simp only [ite_true]
    field_simp
  · simp [he]

/-- After n+1 plaquettes. Each step integrates the previous density against
the genuine one-plaquette Wilson transition using normalized SU(2) Haar. -/
def walk (β : ℝ) : ℕ → G → ℝ
  | 0 => wilsonNormalizedKernelContinuous β
  | n+1 => fun x => ∫ g, walk β n g * wilsonNormalizedKernelContinuous β (x*g⁻¹) ∂sunHaar 2

private def wave (β : ℝ) (k m : ℕ) : C(G,ℝ) :=
  ⟨fun g => ((m+1:ℕ):ℝ) * normalizedRatio m β ^ k * spinCharacter m g,
    continuous_const.mul (charC m).continuous⟩

private theorem waves {β : ℝ} (hβ : 0 ≤ β) (hb : β ≤ 10) (n : ℕ) :
    Summable (wave β (n+1)) := by
  refine Summable.of_norm_bounded majorant (fun m => ?_)
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro g
  change ‖((m+1:ℕ):ℝ) * normalizedRatio m β ^ (n+1) * spinCharacter m g‖ ≤ _
  have hn := normalizedRatio_nonneg m hβ
  have hq := normalizedRatio_le_one m hβ
  have hp := pow_le_pow_of_le_one hn hq (show 1 ≤ n+1 by omega)
  rw [pow_one] at hp
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity :
      0 ≤ ((m+1:ℕ):ℝ) * normalizedRatio m β ^ (n+1))]
  calc
    _ ≤ ((m+1:ℕ):ℝ) * (6/7:ℝ)^m * ((m+1:ℕ):ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hp.trans (ratio hβ hb m)) (by positivity))
        (abs_spinCharacter_le m g) (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem series {β : ℝ} (hβ : 0 ≤ β) (hb : β ≤ 10) (n : ℕ) (x : G) :
    HasSum (fun m => ((m+1:ℕ):ℝ) * normalizedRatio m β ^ (n+1) * spinCharacter m x)
      (walk β n x) := by
  induction n generalizing x with
  | zero =>
    let ev : C(G,ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ x
    refine (ev.hasSum (hasSum_wilsonNormalizedCharacterExpansion_uniform hβ)).congr_fun ?_
    intro m
    change _ = ((m+1:ℕ):ℝ) * wilsonNormalizedCoeff m β * spinCharacter m x
    rw [wilsonNormalizedCoeff_eq_normalizedRatio m hβ, zero_add, pow_one]
  | succ n ih =>
    let F := ∑' m, wave β (n+1) m
    have hf (g : G) : F g = walk β n g :=
      ((ContinuousMap.evalCLM ℝ g).hasSum (waves hβ hb n).hasSum).unique (ih g)
    let P := test ((wilsonNormalizedKernelContinuous β).comp (shift x)) (ContinuousMap.id G)
    have hP : P F = walk β (n+1) x := by
      change (∫ g, wilsonNormalizedKernelContinuous β (x*g⁻¹) * F g ∂sunHaar 2) = _
      simp_rw [hf, mul_comm _ (walk β n _)]
      rw [walk]
    rw [← hP]
    refine (P.hasSum (waves hβ hb n).hasSum).congr_fun ?_
    intro m
    change _ = ∫ g, wilsonNormalizedKernelContinuous β (x*g⁻¹) *
      (((m+1:ℕ):ℝ) * normalizedRatio m β ^ (n+1) * spinCharacter m g) ∂sunHaar 2
    simp_rw [mul_comm _ (_ * spinCharacter m _), mul_assoc]
    rw [integral_const_mul, integral_const_mul, eigen hβ, pow_succ _ (n+1)]
    ring

/-- Explicit uniform minorization and majorization on SU(2) at every
coupling from zero through ten, including central twists of the endpoint. -/
theorem walk_bound {β : ℝ} (hβ : 0 ≤ β) (hb : β ≤ 10) (n : ℕ) (hn : 31 ≤ n) (x : G) :
    |walk β n x - 1| ≤ 1/32 :=
  uniform_decay hβ hb (fun m => spinCharacter m x) (fun m => abs_spinCharacter_le m x)
    (spinCharacter_zero x) (n+1) (by omega) (series hβ hb n x)

theorem walk_tail {β : ℝ} (hβ : 0 ≤ β) (hb : β ≤ 10) (l : ℕ) (x : G) :
    |walk β (31+l) x - 1| ≤ (1/32)*(6/7)^l := by
  have h := (series hβ hb (31+l) x).sub (hasSum_ite_eq (0:ℕ) (1:ℝ))
  have he := ((hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/33)
    (by norm_num)).sub (hasSum_ite_eq (0:ℕ) (1:ℝ))).mul_right ((6/7)^l)
  rw [← Real.norm_eq_abs]
  apply le_trans (h.norm_le_of_bounded he ?_) (by norm_num)
  intro m
  by_cases hm : m = 0
  · simp [hm, normalizedRatio]
  · simp only [ite_eq_right hm, sub_zero]
    have hn := normalizedRatio_nonneg m hβ
    have hr : normalizedRatio m β ≤ 6/7 :=
      (ratio hβ hb m).trans ((pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 6/7)
        (by norm_num) (show 1 ≤ m by omega)).trans_eq (pow_one _))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity :
        0 ≤ ((m+1:ℕ):ℝ) * normalizedRatio m β ^ (31+l+1))]
    apply le_trans (mul_le_mul_of_nonneg_left (abs_spinCharacter_le m x) (by positivity))
    rw [show 31+l+1 = 32+l by omega, pow_add]
    calc
      _ = ((m+1:ℕ):ℝ)^2 * normalizedRatio m β ^ 32 * normalizedRatio m β ^ l := by ring
      _ ≤ _ := mul_le_mul (geometric hβ hb m 32 le_rfl)
        (pow_le_pow_left₀ hn hr _) (by positivity) (by positivity)

theorem walk_mass {β : ℝ} (hβ : 0 ≤ β) (hb : β ≤ 10) (n : ℕ) :
    (∫ g, walk β n g ∂sunHaar 2) = 1 := by
  let F := ∑' m, wave β (n+1) m
  have hf (g : G) : F g = walk β n g :=
    ((ContinuousMap.evalCLM ℝ g).hasSum (waves hβ hb n).hasSum).unique (series hβ hb n g)
  let P := test (charC 0) (ContinuousMap.id G)
  have hP : P F = ∫ g, walk β n g ∂sunHaar 2 := by
    change (∫ g, spinCharacter 0 g * F g ∂sunHaar 2) = _
    simp_rw [hf, spinCharacter_zero, one_mul]
  rw [← hP]
  refine (P.hasSum (waves hβ hb n).hasSum).unique ((hasSum_ite_eq (0:ℕ) (1:ℝ)).congr_fun ?_)
  intro m
  change (∫ g, spinCharacter 0 g *
      (((m+1:ℕ):ℝ) * normalizedRatio m β ^ (n+1) * spinCharacter m g) ∂sunHaar 2) = _
  simp_rw [mul_left_comm _ (((m+1:ℕ):ℝ) * normalizedRatio m β ^ (n+1))]
  rw [integral_const_mul, integral_spinCharacter_mul]
  by_cases h : m=0
  · simp [h, normalizedRatio]
  · simp [h, Ne.symm h]

theorem walk_nonnegative {β : ℝ} (hβ : 0 < β) (n : ℕ) (x : G) : 0 ≤ walk β n x := by
  have hk (g : G) : 0 ≤ wilsonNormalizedKernelContinuous β g :=
    mul_nonneg (inv_nonneg.mpr (wilsonCharacterCoeff_pos 0 hβ).le) (Real.exp_pos _).le
  induction n generalizing x with
  | zero => exact hk x
  | succ n ih =>
    rw [walk]
    exact integral_nonneg (fun g => mul_nonneg (ih g) (hk _))

end
end TemporalBridge

