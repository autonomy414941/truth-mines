module

public import TruthMines.Results.YangMills4DMassGap.PolyakovCeiling.AdjacentIncrement
public import TruthMines.Results.YangMills4DMassGap.SU2WilsonEnergyBound

/-!
# Actual finite-cylinder energy estimate

Sum the three spatial winding-trace increments, each bounded by the
corresponding temporal plaquette strip. The sum of the three temporal
plaquette defects at a site is bounded by total mean energy divided by
the actual number of sites. Thus the argument needs no unproved
directional symmetry assumption. The exact finite-volume correction
is retained; it vanishes only in the fixed-spatial-box limit.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.YangMills4DMassGap.PolyakovCeiling

open _root_.MeasureTheory Filter
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux
open TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel
open TruthMines.Results.YangMills4DMassGap.BesselEnergy
open scoped BigOperators Topology

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

def temporalPlaquette (x : Site4D L) (d : Fin 3) : Plaquette4D L :=
  ⟨(x, 0, d.succ), Fin.succ_pos d⟩

def temporalDefect (x : Site4D L) (d : Fin 3) (U : GaugeConfig 2 L) : ℝ :=
  1-halfTrace (plaquetteHolonomy U (temporalPlaquette x d))

theorem temporalDefect_continuous (x : Site4D L) (d : Fin 3) :
    Continuous (temporalDefect x d) :=
  continuous_const.sub (continuous_halfTrace.comp (continuous_plaquetteHolonomy _))

theorem temporalDefect_expectation_base (β : ℝ) (x y : Site4D L) (d : Fin 3) :
    wilsonExpectation 2 L β (temporalDefect x d) =
      wilsonExpectation 2 L β (temporalDefect y d) := by
  rw [← wilsonExpectation_translateConfig β (x-y)
    (F := temporalDefect y d) (temporalDefect_continuous y d)]
  simp only [temporalDefect, temporalPlaquette, plaquetteHolonomy_translateConfig,
    translatePlaquetteEquiv_mk]
  rw [show y+(x-y)=x by abel]

private def temporalEmbedding : Site4D L × Fin 3 ↪ Plaquette4D L where
  toFun q := temporalPlaquette q.1 q.2
  inj' a b h := by
    have he := congrArg Subtype.val h
    exact Prod.ext (congrArg Prod.fst he) (Fin.succ_injective (congrArg
      (fun x : Site4D L × Fin 4 × Fin 4 => x.2.2) he))

private theorem defect_nonneg (A : SUN 2) : 0 ≤ 1-halfTrace A := by
  have h := abs_re_trace_le_dim_of_mem_unitaryGroup (Matrix.mem_specialUnitaryGroup_iff.mp A.2).1
  have h' := le_abs_self (A.1.trace.re)
  norm_num [halfTrace] at h ⊢
  linarith

/-- The actual sum over all temporal plaquettes is a subset of total
Wilson plaquette energy. -/
theorem temporalDefect_sum_le (U : GaugeConfig 2 L) :
    (∑ x : Site4D L, ∑ d : Fin 3, temporalDefect x d U) ≤ totalDefect L U := by
  rw [← Fintype.sum_prod_type]
  change (∑ q : Site4D L × Fin 3,
    (1-halfTrace (plaquetteHolonomy U (temporalEmbedding q)))) ≤ _
  rw [← Finset.sum_map]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun p _ _ => defect_nonneg (plaquetteHolonomy U p))

theorem temporalDefect_sum_expectation_le (β : ℝ) (x : Site4D L) :
    (Fintype.card (Site4D L):ℝ) *
      (∑ d : Fin 3, wilsonExpectation 2 L β (temporalDefect x d)) ≤ meanEnergy L β := by
  have hi (y : Site4D L) (d : Fin 3) : Integrable (temporalDefect y d) (wilsonMeasure 2 L β) :=
    (temporalDefect_continuous y d).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hh := integral_mono
    (integrable_finsetSum Finset.univ (fun y _ =>
      integrable_finsetSum Finset.univ (fun d _ => hi y d)))
    ((continuous_totalDefect L).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (temporalDefect_sum_le (L := L))
  rw [integral_finsetSum _ (fun y _ => integrable_finsetSum _ (fun d _ => hi y d))] at hh
  simp_rw [integral_finsetSum _ (fun d _ => hi _ d), integral_wilsonMeasure,
    temporalDefect_expectation_base β _ x] at hh
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, meanEnergy] using hh

/-- The spatially isotropic cylinder with actual time period `n`. -/
abbrev cylinderLengths (m n : ℕ) : Fin 4 → ℕ := Fin.cons n (fun _ : Fin 3 => m)

theorem cylinder_volume (m n : ℕ) :
    Fintype.card (Site4D (cylinderLengths m n)) = n*m^3 := by
  simp [Site4D,Fintype.card_pi,ZMod.card,cylinderLengths,Fin.prod_univ_succ,pow_succ,mul_assoc]

/-- A real finite-cylinder increment moment, on the unmodified Wilson measure. -/
def windingIncrement (m n : ℕ) [NeZero m] [NeZero n] (β : ℝ) (d : Fin 3) : ℝ :=
  wilsonExpectation 2 (cylinderLengths m n) β (fun U =>
    (windingTrace d.succ (shiftSite 0 0) U - windingTrace d.succ 0 U)^2)

/-- Actual three-direction finite-volume bound, with no large-volume limit
premise. The correction is the genuine Bessel free-energy remainder. -/
theorem windingIncrement_sum_le (m n : ℕ) [NeZero m] [NeZero n]
    (hm : 2 ≤ m) (hn : 2 ≤ n) {β : ℝ} (hβ : 0 < β) :
    (∑ d : Fin 3, windingIncrement m n β d) ≤
      2*(m:ℝ)^2*(6*Real.log 24/β+
        (4/(3*β)*(-3*Real.log (I (β/4))-Real.log (I (6*β))))/(n*m^3:ℕ)) := by
  let K := cylinderLengths m n
  have hK (i : Fin 4) : 2 ≤ K i := by
    refine Fin.cases hn (fun d => hm) i
  have hc : 0 < (Fintype.card (Site4D K):ℝ) := by positivity
  have hsum : (∑ d : Fin 3, windingIncrement m n β d) ≤
      2*(m:ℝ)^2*(∑ d : Fin 3, wilsonExpectation 2 K β (temporalDefect 0 d)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun d _ =>
      windingTrace_adjacent_expectation_le (L := K) β 0 (Fin.succ_pos d)
  have hE := temporalDefect_sum_expectation_le (L := K) β 0
  have hb := meanEnergy_le K hK hβ
  have h := (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hE.trans hb)
  refine hsum.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  change _ ≤ _
  have hcard : Fintype.card (Site4D K) = n*m^3 := cylinder_volume m n
  rw [hcard] at h
  convert h using 1 <;> field_simp [ne_of_gt hc] <;> ring

end TruthMines.Results.YangMills4DMassGap.PolyakovCeiling
