/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Projection

/-!
# The squared distance identity on chart slices
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset
open Geometry
open scoped Classical ENNReal

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

namespace Fourier

namespace Canonical

/-!
## Local energy and the real scalar product on a box
-/

section

@[expose] public def squared (f : Section v) (x : Base) : ℝ :=
  ∫ c, ‖density v f x c‖ ^ 2 ∂law v x

@[expose] public def pairing (g f : Section v) (x : Base) : ℝ :=
  ∫ c, inner ℝ (density v g x c) (density v f x c) ∂law v x

variable {v} {f g : Section v}

public lemma difference (hf : Admissible f) (hg : Admissible g) :
    Admissible (f - g) := by
  refine ⟨?_,fun x => (hf.regular x).sub (hg.regular x),?_⟩
  · intro x w y d hn
    by_cases h : f x w y d = 0
    · exact hg.support x w y d (fun he => hn (by simp [he,h]))
    · exact hf.support x w y d h
  · intro x w w' y y' d d' ε u s t hε h hd
    exact congrArg₂ (· - ·) (hf.radial _ _ _ _ _ _ _ _ _ _ _ hε h hd)
      (hg.radial _ _ _ _ _ _ _ _ _ _ _ hε h hd)

variable (x : Base)

public lemma density_sub (f g : Section v) (c : Free v) :
    density v (f-g) x c = density v f x c - density v g x c := by
  simp only [density,Pi.sub_apply,mul_sub]

public lemma density_continuous (hm : smooth v f) : Continuous (density v f x) :=
  continuous_const.mul ((hm x).continuous.comp (continuous_const.prodMk continuous_id))

public lemma on_law {E : Type} [NormedAddCommGroup E] {h : Free v → E} (hh : Continuous h) :
    Integrable h (law v x) := by
  have hk : IsCompact (rectangle v x.b) :=
    (isCompact_univ_pi fun _ => isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hi : IntegrableOn h (rectangle v x.b) (freeMeasure v) := by
    unfold freeMeasure tensorHaar
    exact ContinuousOn.integrableOn_compact hk hh.continuousOn
  exact hi.smul_measure ENNReal.ofReal_ne_top

public lemma square_integrable (hm : smooth v f) :
    Integrable (fun c => ‖density v f x c‖ ^ 2) (law v x) :=
  on_law x ((density_continuous x hm).norm.pow 2)

public lemma squared_nonneg (f : Section v) : 0 ≤ squared v f x :=
  integral_nonneg fun _ => sq_nonneg _

public lemma square_split (hf : Admissible f) (hg : Admissible g) :
    squared v f x = squared v g x + 2 * pairing v g (f-g) x + squared v (f-g) x := by
  have hd := (difference hf hg).regular
  have hp : Integrable (fun c => inner ℝ (density v g x c) (density v (f-g) x c)) (law v x) :=
    on_law x ((density_continuous x hg.regular).inner (density_continuous x hd))
  have hh : Integrable (fun c => ‖density v g x c‖ ^ 2 +
      2 * inner ℝ (density v g x c) (density v (f-g) x c)) (law v x) :=
    (square_integrable x hg.regular).add (hp.const_mul 2)
  rw [squared,squared,squared,pairing,← integral_const_mul,
    ← integral_add (square_integrable x hg.regular) (hp.const_mul _),
    ← integral_add hh (square_integrable x hd)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun c => ?_
  dsimp only
  rw [← norm_add_sq_real,density_sub,add_sub_cancel]

end

/-!
## Orthogonal projection onto the sections constant on joint strata
-/

section

variable {v} {f g : Section v} (C : StratumValues)

public lemma pair_value {x : Base} (hi : x.integral) {N : ℤ} (hn : upperBound x ≤ N)
    {c : Free v} (hc : c ∈ rectangle v x.b) (z : ℂ) :
    inner ℝ (density v (assemble v C) x c) z =
      ∑ e ∈ Icc (lower (label x)) N,
        (stratum v x 1 e).indicator (fun _ => inner ℝ (C (label x) e) z) c := by
  obtain ⟨e,he,ha⟩ := stratum_exists v x 1 hi hc
  obtain ⟨hl,hu⟩ := mem_Icc.mp he
  rw [assembled_density C hi hc hl ha,
    sum_eq_single_of_mem e (mem_Icc.mpr ⟨hl,hu.trans hn⟩),Set.indicator_of_mem ha]
  intro j hj hje
  exact Set.indicator_of_notMem (fun h => hje
    (stratum_unique v x 1 j (mem_Icc.mp hj).1 hl h ha)) _

public lemma pair_pieces {s : Label} {x : Base} (hx : x ∈ members s) (hf : Admissible f) :
    pairing v (assemble v C) f x =
      ∑ n ∈ Icc (lower s) (ceilingAt s), inner ℝ (C s n) (piece v f x n) := by
  obtain ⟨hi,rfl⟩ := mem_members.mp hx
  let H := fun n : ℤ => (stratum v x 1 n).indicator
    (fun c => inner ℝ (C (label x) n) (density v f x c))
  have ht (n : ℤ) : Integrable (H n) (law v x) :=
    (on_law x (continuous_const.inner (density_continuous x hf.regular))).indicator
      (stratum_measurable v x 1 n)
  unfold pairing
  calc
    _ = ∫ c, ∑ n ∈ Icc (lower (label x)) (ceilingAt (label x)), H n c ∂law v x := by
      apply integral_congr_ae
      exact (box_ae v x).mono fun c hc => pair_value C hi (ceiling_bound hx) hc _
    _ = _ := by
      rw [integral_finsetSum _ (fun n _ => ht n)]
      apply sum_congr rfl
      intro n _
      unfold H piece
      rw [integral_indicator (stratum_measurable v _ _ _)]
      exact integral_inner (density_integrable x hf.support hf.regular).restrict _

public lemma piece_sub (hf : Admissible f) (hg : Admissible g) (x : Base) (n : ℤ) :
    piece v (f-g) x n = piece v f x n - piece v g x n := by
  simp only [piece,density_sub]
  exact integral_sub (density_integrable x hf.support hf.regular).restrict
    (density_integrable x hg.support hg.regular).restrict

public lemma cross_zero (hf : Admissible f)
    (he : agreeAt (piece v f) (piece v (assemble v C))) (s : Label) :
    (∑ x ∈ members s, pairing v (assemble v C) (f-assemble v C) x) = 0 := by
  have hg := admissible_assemble v C
  rw [sum_congr rfl (fun x hx => pair_pieces C hx (difference hf hg)),sum_comm]
  apply sum_eq_zero
  intro n hn
  simp only [← inner_sum,piece_sub hf hg,sum_sub_distrib,he s n (mem_Icc.mp hn).1,
    sub_self,inner_zero_right]

public theorem finite_pythagoras (hf : Admissible f)
    (he : agreeAt (piece v f) (piece v (assemble v C))) (s : Label) :
    (∑ x ∈ members s, squared v f x) =
      (∑ x ∈ members s, squared v (assemble v C) x) +
      ∑ x ∈ members s, squared v (f-assemble v C) x := by
  simp only [square_split _ hf (admissible_assemble v C),sum_add_distrib,← mul_sum,
    cross_zero C hf he,mul_zero,add_zero]

end

/-!
## Cancellation of the quotient Jacobian within each label

The remaining weight is constant across the members. This is needed
for the orthogonality to be valid in the original Hilbert norm.
-/

section

variable {v} {f : Section v} {x : Base} {s : Label}

public lemma cost_identity (hi : x.integral) :
    -heightIndex (label x) + (-(size x.b : ℤ) + index x) = -cost x := by
  rw [height_formula hi,cost,Base.mass_eq,index]
  simp only [size,Fin.sum_univ_three,Nat.cast_add]
  ring

public lemma restrict_energy (hu : supported v f) (x : Base) :
    (∫⁻ c in rectangle v x.b, energyAt v f x c ∂freeMeasure v) =
      ∫⁻ c, energyAt v f x c ∂freeMeasure v := by
  rw [← lintegral_indicator (rectangle_measurable v _)]
  apply lintegral_congr
  intro c
  by_cases h : c ∈ rectangle v x.b
  · exact Set.indicator_of_mem h _
  · have he : f x 1 c.1 c.2 = 0 := by
      by_contra hn
      exact h (in_box x hu hn)
    rw [Set.indicator_of_notMem h,energyAt,he,energy_zero]

public lemma term_squared (hf : Admissible f) (hi : x.integral) :
    term v f x = Q v (-heightIndex (label x)) * ENNReal.ofReal (squared v f x) := by
  have he (c : Free v) :
      ENNReal.ofReal (‖density v f x c‖ ^ 2) = Q v (index x) * energyAt v f x c :=
    energy_scale v (index x) _
  rw [squared,ofReal_integral_eq_lintegral_ofReal (square_integrable x hf.regular)
    (Filter.Eventually.of_forall fun c => sq_nonneg _),law,lintegral_smul_measure,smul_eq_mul]
  simp only [he]
  rw [lintegral_const_mul _ (energyAt_measurable hf.regular x),restrict_energy hf.support,
    ← mul_assoc (Q v _),← Q_add,← mul_assoc,← Q_add,add_assoc,cost_identity hi,term]

public lemma term_sum (hf : Admissible f) (s : Label) :
    (∑ y ∈ members s, term v f y) =
    Q v (-heightIndex s) * ENNReal.ofReal (∑ y ∈ members s, squared v f y) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => squared_nonneg y _),mul_sum]
  apply sum_congr rfl
  intro y h
  rw [term_squared hf (mem_members.mp h).1,(mem_members.mp h).2]

public lemma by_label (hu : supported v f) :
    (∑' y, term v f y) = ∑' t, ∑ y ∈ members t, term v f y := by
  rw [← ENNReal.tsum_fiberwise _ label]
  apply tsum_congr
  intro t
  rw [_root_.tsum_subtype,tsum_eq_sum (s := members t)]
  · exact sum_congr rfl fun y hy =>
      Set.indicator_of_mem (show y ∈ label ⁻¹' {t} from (mem_members.mp hy).2) _
  · intro y hy
    by_cases he : label y = t
    · rw [Set.indicator_of_mem (show y ∈ label ⁻¹' {t} from he)]
      by_contra hn
      exact hy (mem_members.mpr ⟨cost_support hu hn,he⟩)
    · exact Set.indicator_of_notMem (show y ∉ label ⁻¹' {t} from he) _

end

/-!
## Exact Pythagoras on the full set of frames

The identity is valid for extended norms. The competing section need
not have finite norm. Equality at a finite minimum is pointwise.
-/

section

variable {v} {f g : Section v}

public theorem pythagoras (C : StratumValues) (hf : Admissible f)
    (he : agreeAt (piece v f) (piece v (assemble v C))) :
    (∑' x, term v f x) =
      (∑' x, term v (assemble v C) x) + ∑' x, term v (f-assemble v C) x := by
  have hg := admissible_assemble v C
  have hd := difference hf hg
  rw [by_label hf.support,by_label hg.support,by_label hd.support,← ENNReal.tsum_add]
  apply tsum_congr
  intro s
  rw [term_sum hf,term_sum hg,term_sum hd,finite_pythagoras C hf he,ENNReal.ofReal_add
    (sum_nonneg fun _ _ => squared_nonneg _ _) (sum_nonneg fun _ _ => squared_nonneg _ _),
    mul_add]

public lemma term_faithful (hf : Admissible f) (x : Base) (ht : term v f x = 0) :
    ∀ w y d, f x w y d = 0 := by
  have hμ : (freeMeasure v).IsOpenPosMeasure := by
    unfold freeMeasure tensorHaar
    infer_instance
  rw [term,mul_eq_zero] at ht
  have ha := (lintegral_eq_zero_iff (energyAt_measurable hf.regular x)).mp
    (ht.resolve_left (Q_pos v _).ne')
  have he : (fun c : Free v => f x 1 c.1 c.2) =ᵐ[freeMeasure v] 0 := by
    filter_upwards [ha] with c hc
    change ENNReal.ofReal (‖f x 1 c.1 c.2‖ ^ 2) = 0 at hc
    have hn := le_antisymm (ENNReal.ofReal_eq_zero.mp hc) (sq_nonneg _)
    exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hn)
  have hz := Measure.eq_of_ae_eq he
    ((hf.regular x).continuous.comp (continuous_const.prodMk continuous_id)) continuous_const
  intro w y d
  rw [← unit_section x 1 w hf.radial (y,d)]
  exact congrFun hz _

public theorem least_norm (C : StratumValues) (hf : Admissible f)
    (he : agreeAt (piece v f) (piece v (assemble v C)))
    (hfin : (∑' x, term v (assemble v C) x) ≠ ⊤) :
    (∑' x, term v (assemble v C) x) ≤ (∑' x, term v f x) ∧
    ((∑' x, term v f x) = (∑' x, term v (assemble v C) x) → f = assemble v C) := by
  rw [pythagoras C hf he]
  refine ⟨le_self_add,fun h => ?_⟩
  have hd := (ENNReal.add_right_inj hfin).mp (h.trans (add_zero _).symm)
  have hz := ENNReal.tsum_eq_zero.mp hd
  apply sub_eq_zero.mp
  funext x w y d
  exact term_faithful (difference hf (admissible_assemble v C)) x (hz x) w y d

end

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
