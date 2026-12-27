module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.Algebra.Star.Unitary
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBlockHeatBath
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.Haar
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.SourceMeasure

/-!
# Quaternion staple decomposition for the Wilson single-link heat bath

Creutz heat-bath construction; Gattringer and Lang, Quantum Chromodynamics on
the Lattice, §4.3.1. The normalized trace is the existing SU2WilsonBessel.halfTrace.
The staple identity uses the actual plaquette holonomy and counts each incident
plaquette only once; the four edges are distinct on periods at least two.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Filter Set Finset Matrix SU2WilsonBessel
open scoped BigOperators Matrix

/-- `2 × 2` complex matrix representation `!![a, b; -star b, star a]` of a quaternion `(a, b) ∈ ℂ²`. -/
private def quatMatrix2 (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![a, b; -star b, star a]

private theorem mul_star_self_eq_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  change z * (starRingEnd ℂ) z = _
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Every `U : SUN 2` has quaternion entries `U₁₁ = star U₀₀`, `U₁₀ = -star U₀₁`, and
`‖U₀₀‖² + ‖U₀₁‖² = 1`. -/
private theorem sun2_entries_eq (U : SUN 2) :
    U.1 1 1 = star (U.1 0 0) ∧ U.1 1 0 = -star (U.1 0 1) ∧
      ‖U.1 0 0‖ ^ 2 + ‖U.1 0 1‖ ^ 2 = 1 := by
  obtain ⟨h11, h10⟩ := su2_entries_conj U
  have hU := Matrix.mem_specialUnitaryGroup_iff.mp U.2
  have hdet : (U.1).det = 1 := hU.2
  rw [Matrix.det_fin_two, h11, h10] at hdet
  have hdet' : U.1 0 0 * star (U.1 0 0) + U.1 0 1 * star (U.1 0 1) = 1 := by
    linear_combination hdet
  rw [mul_star_self_eq_norm_sq, mul_star_self_eq_norm_sq] at hdet'
  have hre := congrArg Complex.re hdet'
  simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re] at hre
  exact ⟨h11, h10, hre⟩

private theorem sun2_eq_quatMatrix2 (U : SUN 2) :
    U.1 = quatMatrix2 (U.1 0 0) (U.1 0 1) := by
  obtain ⟨h11, h10, -⟩ := sun2_entries_eq U
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quatMatrix2, h11, h10]

/-- Unit-norm quaternion `(a, b) ∈ ℂ²` (`‖a‖² + ‖b‖² = 1`) defines an element of `SUN 2`. -/
private def quatToSUN2 (a b : ℂ) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) : SUN 2 :=
  ⟨quatMatrix2 a b, by
    have hconj_sum : a * star a + b * star b = 1 := by
      rw [mul_star_self_eq_norm_sq, mul_star_self_eq_norm_sq]
      exact_mod_cast h
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [quatMatrix2, Matrix.mul_apply, Fin.sum_univ_two]
      · exact hconj_sum
      · ring
      · ring
      · change star b * b + star a * a = 1
        linear_combination hconj_sum
    · rw [Matrix.det_fin_two]
      simp only [quatMatrix2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      change a * star a - b * (-star b) = 1
      linear_combination hconj_sum⟩

/-- Polar factorization of an arbitrary quaternionic complex matrix.
The real scale is its quaternion norm, including the zero matrix. -/
theorem su2_matrix_polar_of_entries (A : Matrix (Fin 2) (Fin 2) ℂ)
    (h11 : A 1 1 = star (A 0 0)) (h10 : A 1 0 = -star (A 0 1)) :
    ∃ V : SUN 2,
      A = (Real.sqrt (‖A 0 0‖ ^ 2 + ‖A 0 1‖ ^ 2) : ℂ) • V.1 := by
  let a : ℂ := A 0 0
  let b : ℂ := A 0 1
  let κ : ℝ := Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2)
  have hκ_nn : 0 ≤ κ := Real.sqrt_nonneg _
  have hM_eq : A = quatMatrix2 a b := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quatMatrix2, a, b, h11, h10]
  change ∃ V : SUN 2, A = (κ : ℂ) • V.1
  by_cases hκ0 : κ = 0
  · refine ⟨1, ?_⟩
    have hsq0 : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 0 := by
      have hnn : 0 ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by positivity
      nlinarith [Real.sq_sqrt hnn, hκ0]
    have ha0 : a = 0 := norm_eq_zero.mp (by
      nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖, norm_nonneg a])
    have hb0 : b = 0 := norm_eq_zero.mp (by
      nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖, norm_nonneg b])
    rw [hκ0, hM_eq, ha0, hb0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quatMatrix2]
  · have hκ_c_ne : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ0
    have hnorm_unit : ‖a / (κ : ℂ)‖ ^ 2 + ‖b / (κ : ℂ)‖ ^ 2 = 1 := by
      rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hκ_nn,
        div_pow, div_pow, ← add_div]
      have hsq : κ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := Real.sq_sqrt (by positivity)
      rw [← hsq]
      exact div_self (pow_ne_zero 2 hκ0)
    let V : SUN 2 := quatToSUN2 (a / (κ : ℂ)) (b / (κ : ℂ)) hnorm_unit
    refine ⟨V, ?_⟩
    rw [hM_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [V, quatToSUN2, quatMatrix2, Matrix.smul_apply, Matrix.of_apply,
        Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    · exact (mul_div_cancel₀ a hκ_c_ne).symm
    · exact (mul_div_cancel₀ b hκ_c_ne).symm
    · rw [star_div₀, Complex.star_def, Complex.conj_ofReal]
      field_simp [hκ_c_ne]
    · rw [star_div₀, Complex.star_def, Complex.conj_ofReal]
      exact (mul_div_cancel₀ (star a) hκ_c_ne).symm

/-- The entire real linear span of special unitary two-by-two matrices has
the quaternionic entry relations; coefficients need not be positive. -/
theorem su2_real_sum_conj_entries {α : Type*} (S : Finset α) (c : α → ℝ)
    (F : α → SUN 2) :
    let A := ∑ k ∈ S, (c k : ℂ) • (F k).1
    A 1 1 = star (A 0 0) ∧ A 1 0 = -star (A 0 1) := by
  intro A
  constructor
  · simp only [A, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.star_def, map_sum, map_mul, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(sun2_entries_eq (F k)).1, Complex.star_def]
  · simp only [A, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.star_def, map_sum, map_mul, Complex.conj_ofReal, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(sun2_entries_eq (F k)).2.1, Complex.star_def]
    ring

private theorem finset_hypot_sum_le {α : Type*} (S : Finset α) (a b : α → ℂ) :
    Real.sqrt (‖∑ k ∈ S, a k‖ ^ 2 + ‖∑ k ∈ S, b k‖ ^ 2) ≤
      ∑ k ∈ S, Real.sqrt (‖a k‖ ^ 2 + ‖b k‖ ^ 2) := by
  let v : α → EuclideanSpace ℂ (Fin 2) := fun k => WithLp.toLp 2 ![a k, b k]
  have hsum : (∑ k ∈ S, v k) = WithLp.toLp 2 ![∑ k ∈ S, a k, ∑ k ∈ S, b k] := by
    apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_sum]
    funext i
    fin_cases i <;> simp [v, Finset.sum_apply]
  have h := norm_sum_le S v
  rw [hsum] at h
  simpa [EuclideanSpace.norm_eq, Fin.sum_univ_two, v] using h

/-- **Exact `SU(2)` Quaternion Sum Closure**:
Any finite sum `∑ k ∈ S, (F k).1` of `SU(2)` matrices equals `(κ : ℂ) • V.1` for some `V : SUN 2`
and scalar `0 ≤ κ ≤ S.card`. -/
theorem su2_sum_eq_norm_smul {α : Type*} (S : Finset α) (F : α → SUN 2) :
    ∃ (κ : ℝ) (V : SUN 2), 0 ≤ κ ∧ κ ≤ (S.card : ℝ) ∧
      (∑ k ∈ S, (F k).1) = (κ : ℂ) • V.1 := by
  let a : ℂ := ∑ k ∈ S, (F k).1 0 0
  let b : ℂ := ∑ k ∈ S, (F k).1 0 1
  let κ : ℝ := Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2)
  have hκ_nn : 0 ≤ κ := Real.sqrt_nonneg _
  have hκ_le : κ ≤ (S.card : ℝ) := by
    calc
      κ ≤ ∑ k ∈ S, Real.sqrt (‖(F k).1 0 0‖ ^ 2 + ‖(F k).1 0 1‖ ^ 2) :=
        finset_hypot_sum_le S (fun k => (F k).1 0 0) (fun k => (F k).1 0 1)
      _ = ∑ _k ∈ S, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [(sun2_entries_eq (F k)).2.2, Real.sqrt_one]
      _ = (S.card : ℝ) := by simp
  have hM_eq : (∑ k ∈ S, (F k).1) = quatMatrix2 a b := by
    have hq : ∀ k ∈ S, (F k).1 = quatMatrix2 ((F k).1 0 0) ((F k).1 0 1) :=
      fun k _ => sun2_eq_quatMatrix2 (F k)
    rw [Finset.sum_congr rfl hq]
    ext i j
    rw [Matrix.sum_apply]
    fin_cases i <;> fin_cases j
    · simp [quatMatrix2, a]
    · simp [quatMatrix2, b]
    · simp [quatMatrix2, b, Finset.sum_neg_distrib]
    · simp [quatMatrix2, a]
  obtain ⟨V, hV⟩ := su2_matrix_polar_of_entries (quatMatrix2 a b)
    (by simp [quatMatrix2]) (by simp [quatMatrix2])
  refine ⟨κ, V, hκ_nn, hκ_le, hM_eq.trans ?_⟩
  simpa [κ, quatMatrix2] using hV

/-- The unoriented support of the canonical four plaquette occurrences, in boundary order. -/
theorem plaquetteEdgeSet_eq_boundary {L : Fin 4 → ℕ} (p : Plaquette4D L) :
    plaquetteEdgeSet p =
      {(p.1.1, p.1.2.1), (shiftSite p.1.1 p.1.2.1, p.1.2.2),
        (shiftSite p.1.1 p.1.2.2, p.1.2.1), (p.1.1, p.1.2.2)} := by
  ext e
  change e ∈ Finset.univ.image (WilsonGradient.plaquetteEdge p) ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, _, rfl⟩
    fin_cases i <;> simp [WilsonGradient.plaquetteEdge]
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, Finset.mem_univ _, rfl⟩
    · exact ⟨1, Finset.mem_univ _, rfl⟩
    · exact ⟨2, Finset.mem_univ _, rfl⟩
    · exact ⟨3, Finset.mem_univ _, rfl⟩

/-- The canonical source faces of a single link are its unoriented incident plaquettes. -/
theorem mem_sourceFaces_singleton_iff {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e : Link4D L) (p : Plaquette4D L) :
    p ∈ WilsonPolymer.sourceFaces {e} ↔ e ∈ plaquetteEdgeSet p := by
  rw [WilsonPolymer.mem_sourceFaces, plaquetteEdgeSet, Finset.mem_image]
  simp

theorem shiftSite_ne_self_of_ge2 {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) (z : Site4D L) (ρ : Fin 4) :
    shiftSite z ρ ≠ z := by
  intro h
  have h1 := congrFun h ρ
  simp only [shiftSite, Function.update_self] at h1
  have h0 : (1 : ZMod (L ρ)) = 0 := by linear_combination h1
  have hv := congrArg ZMod.val h0
  have hlt : 1 < L ρ := lt_of_lt_of_le (by decide : 1 < 2) (hge2 ρ)
  rw [ZMod.val_one'' (ne_of_gt hlt), ZMod.val_zero] at hv
  omega

/-- Staple holonomy of an elementary plaquette `p` with respect to link `e`, oriented so that
`Re Tr(plaquetteHolonomy (update U e g) p) = Re Tr(g * stapleOfPlaquette U e p)`. Its value is used only when the link belongs to the boundary. -/
def stapleOfPlaquette {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (e : Link4D L) (p : Plaquette4D L) : SUN N :=
  let z := p.1.1; let α := p.1.2.1; let γ := p.1.2.2
  if e = (z, α) then
    U (shiftSite z α, γ) * (U (shiftSite z γ, α))⁻¹ * (U (z, γ))⁻¹
  else if e = (shiftSite z α, γ) then
    (U (shiftSite z γ, α))⁻¹ * (U (z, γ))⁻¹ * U (z, α)
  else if e = (shiftSite z γ, α) then
    (U (shiftSite z α, γ))⁻¹ * (U (z, α))⁻¹ * U (z, γ)
  else
    U (shiftSite z γ, α) * (U (shiftSite z α, γ))⁻¹ * (U (z, α))⁻¹

theorem trace_re_plaquetteHolonomy_update {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) (U : GaugeConfig N L) (e : Link4D L) (g : SUN N)
    {p : Plaquette4D L} (hp : p ∈ (WilsonPolymer.sourceFaces {e})) :
    (plaquetteHolonomy (Function.update U e g) p).1.trace.re =
      (g.1 * (stapleOfPlaquette U e p).1).trace.re := by
  have hp_mem := (mem_sourceFaces_singleton_iff e p).mp hp
  rcases p with ⟨⟨z, α, γ⟩, hlt⟩
  have hαγ : α ≠ γ := ne_of_lt hlt
  have hsh_α : shiftSite z α ≠ z := shiftSite_ne_self_of_ge2 hge2 z α
  have hsh_γ : shiftSite z γ ≠ z := shiftSite_ne_self_of_ge2 hge2 z γ
  have h12 : ((z, α) : Link4D L) ≠ (shiftSite z α, γ) := fun h => hαγ (Prod.mk.inj h).2
  have h13 : ((z, α) : Link4D L) ≠ (shiftSite z γ, α) := fun h => hsh_γ (Prod.mk.inj h).1.symm
  have h14 : ((z, α) : Link4D L) ≠ (z, γ) := fun h => hαγ (Prod.mk.inj h).2
  have h23 : ((shiftSite z α, γ) : Link4D L) ≠ (shiftSite z γ, α) :=
    fun h => hαγ.symm (Prod.mk.inj h).2
  have h24 : ((shiftSite z α, γ) : Link4D L) ≠ (z, γ) := fun h => hsh_α (Prod.mk.inj h).1
  have h34 : ((shiftSite z γ, α) : Link4D L) ≠ (z, γ) := fun h => hαγ (Prod.mk.inj h).2
  have htr_star (M : Matrix (Fin N) (Fin N) ℂ) : (star M).trace.re = M.trace.re := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.star_apply, Complex.star_def,
      Complex.re_sum, Complex.conj_re]
  simp only [plaquetteEdgeSet_eq_boundary, Finset.mem_insert, Finset.mem_singleton] at hp_mem
  rcases hp_mem with rfl | rfl | rfl | rfl
  · unfold plaquetteHolonomy stapleOfPlaquette
    dsimp only
    simp only [↓reduceIte]
    rw [Function.update_self,
      Function.update_of_ne h12.symm, Function.update_of_ne h13.symm,
      Function.update_of_ne h14.symm]
    change (g.1 * (U (shiftSite z α, γ)).1 * ((U (shiftSite z γ, α))⁻¹).1 *
        ((U (z, γ))⁻¹).1).trace.re =
      (g.1 * ((U (shiftSite z α, γ)).1 * ((U (shiftSite z γ, α))⁻¹).1 *
        ((U (z, γ))⁻¹).1)).trace.re
    simp only [Matrix.mul_assoc]
  · unfold plaquetteHolonomy stapleOfPlaquette
    dsimp only
    simp only [h12.symm, ↓reduceIte]
    rw [Function.update_of_ne h12, Function.update_self,
      Function.update_of_ne h23.symm, Function.update_of_ne h24.symm]
    change ((U (z, α)).1 * g.1 * ((U (shiftSite z γ, α))⁻¹).1 * ((U (z, γ))⁻¹).1).trace.re =
      (g.1 * (((U (shiftSite z γ, α))⁻¹).1 * ((U (z, γ))⁻¹).1 * (U (z, α)).1)).trace.re
    have htr : ((U (z, α)).1 * (g.1 * (((U (shiftSite z γ, α))⁻¹).1 * ((U (z, γ))⁻¹).1))).trace =
        (g.1 * (((U (shiftSite z γ, α))⁻¹).1 * ((U (z, γ))⁻¹).1) * (U (z, α)).1).trace :=
      Matrix.trace_mul_comm (U (z, α)).1 _
    simpa only [Matrix.mul_assoc] using congrArg Complex.re htr
  · unfold plaquetteHolonomy stapleOfPlaquette
    dsimp only
    simp only [h13.symm, h23.symm, ↓reduceIte]
    rw [Function.update_of_ne h13, Function.update_of_ne h23,
      Function.update_self, Function.update_of_ne h34.symm]
    rw [← htr_star ((U (z, α) * U (shiftSite z α, γ) * g⁻¹ * (U (z, γ))⁻¹).1)]
    change (star ((U (z, α)).1 * (U (shiftSite z α, γ)).1 * (star g.1) *
        (star (U (z, γ)).1))).trace.re =
      (g.1 * ((star (U (shiftSite z α, γ)).1) * (star (U (z, α)).1) * (U (z, γ)).1)).trace.re
    simp only [star_mul, star_star]
    have htr : ((U (z, γ)).1 * (g.1 * (star (U (shiftSite z α, γ)).1 *
          star (U (z, α)).1))).trace =
        (g.1 * (star (U (shiftSite z α, γ)).1 * star (U (z, α)).1) * (U (z, γ)).1).trace :=
      Matrix.trace_mul_comm (U (z, γ)).1 _
    simpa only [Matrix.mul_assoc] using congrArg Complex.re htr
  · unfold plaquetteHolonomy stapleOfPlaquette
    dsimp only
    simp only [h14.symm, h24.symm, h34.symm, ↓reduceIte]
    rw [Function.update_of_ne h14, Function.update_of_ne h24,
      Function.update_of_ne h34, Function.update_self]
    rw [← htr_star ((U (z, α) * U (shiftSite z α, γ) * (U (shiftSite z γ, α))⁻¹ * g⁻¹).1)]
    change (star ((U (z, α)).1 * (U (shiftSite z α, γ)).1 * (star (U (shiftSite z γ, α)).1) *
        (star g.1))).trace.re =
      (g.1 * ((U (shiftSite z γ, α)).1 * (star (U (shiftSite z α, γ)).1) *
        (star (U (z, α)).1))).trace.re
    simp only [star_mul, star_star, Matrix.mul_assoc]


end TruthMines.Core.MeasureTheory.GaugeTheory
