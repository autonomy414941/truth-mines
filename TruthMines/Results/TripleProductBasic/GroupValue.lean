/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Glue
public import TruthMines.Results.TripleProductBasic.GroupMatrix

/-!
# Covariant functions and the norm on the stabilizer slice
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

/-!
## Evaluation of the normalized orbit vector

All matrix variables are retained in the input. Vanishing outside
admissible integer levels follows from the extension itself.
-/

section

namespace Level

variable (m : Level)

@[expose] public def degree := m.t + m.aux - ∑ i, m.κ i

@[expose] public def amplitude (f : Section v) (z : Free v) : ℂ :=
  if m.valid then
    (rootQ v : ℂ) ^ m.degree *
      f m.base 1 (change v m.gap m.w z).1 (change v m.gap m.w z).2
  else 0

variable {v} {b : Physical v} {F : Bundle v} {χ : Scale v} {f : Section v}
  (hb : Extends F b) (hf : Lifts (opposite v χ) f F)
include hb hf

public lemma generator_frame (u : Uppers v) (h : ShortUppers v) (k : KParts v) :
    generator v b (m.frame u h k) = phase v χ (start u) * m.amplitude v f (free u h) := by
  have hn : (rootQ v : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (zero_lt_one.trans (rootQ_pos v)).ne'
  rw [generator,m.frameTime,m.frameOrder,m.base_frame,hb.1,m.reduced_matrices,prolong]
  by_cases hi : (0 : Levels) ≤ m.T ∧ (0 : Levels) ≤ m.κ
  swap
  · have hx : ¬ m.valid := fun a => hi ⟨a.1,a.2.1⟩
    rw [ite_eq_right hi,amplitude,ite_eq_right hx,mul_zero,mul_zero]
  rw [ite_eq_left hi,hf,value,← Level.base]
  by_cases hd : m.base.diagonal = m.diag
  swap
  · have hx : ¬ m.valid := fun a => hd a.2.2
    rw [ite_eq_right hd,amplitude,ite_eq_right hx,mul_zero,mul_zero,mul_zero]
  have hx : m.valid := ⟨hi.1,hi.2,hd⟩
  rw [ite_eq_left hd,amplitude,ite_eq_left hx,m.last_reduced]
  change (rootQ v : ℂ) ^ (m.t + m.aux) * ((rootQ v : ℂ) ^ (-(∑ i, m.κ i)) *
    (charge v (opposite v χ) m.base.T (m.reduced u h) *
      f m.base 1 (change v m.gap m.w (free u h)).1 (change v m.gap m.w (free u h)).2)) = _
  rw [m.charge_reduced u h χ hi.1,degree,sub_eq_add_neg,zpow_add₀ hn (m.t + m.aux)]
  ring

public lemma generator_input (z : Free v) (k : KParts v) :
    generator v b (input v z * (m.torus v * pack v k)) = m.amplitude v f z := by
  obtain ⟨u,h,he,hs,hz⟩ := input_exists z
  rw [he,← mul_assoc,← frame,m.generator_frame hb hf,hs,hz,AddChar.map_zero_eq_one,one_mul]

end Level

variable {v} {b : Physical v} {F : Bundle v} {χ : Scale v} {f : Section v}
  (hb : Extends F b) (hf : Lifts (opposite v χ) f F)
include hb hf

public lemma generator_compact (k : KParts v) (g : Gamma v) :
    generator v b (g * pack v k) = generator v b g := by
  obtain ⟨u,h,m,k',rfl⟩ := decompose v g
  have he : pack v k' * pack v k = pack v (k'*k) := Prod.ext rfl (Prod.ext rfl (one_mul _))
  rw [mul_assoc _ (pack v k'),he,← Level.frame,← Level.frame,
    m.generator_frame hb hf,m.generator_frame hb hf]

public lemma generator_upper (u : Uppers v) (h : ShortUppers v) (z : Free v) (g : Gamma v) :
    generator v b (input v z * (upper v u h * g)) =
      phase v χ (start u) * generator v b (input v (z + free u h) * g) := by
  obtain ⟨u',h',m,k,rfl⟩ := decompose v g
  obtain ⟨u₀,h₀,he,hs,hz⟩ := input_exists z
  obtain ⟨u₁,h₁,he',hs',hz'⟩ := input_exists (z + free u h)
  rw [he,he']
  simp only [← mul_assoc,← upper_mul]
  rw [← Level.frame,← Level.frame,m.generator_frame hb hf,m.generator_frame hb hf]
  simp only [start_mul,free_mul,
    hs,hz,hs',hz',zero_add,AddChar.map_add_eq_mul,mul_assoc,add_assoc]

end

/-!
## Continuity in the four free unipotent coordinates
-/

public lemma continuous_root {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    Continuous (fun t : LocalField v => Matrix.GeneralLinearGroup.transvection i j h t) := by
  apply (GodementJacquet.matrixVal_isOpenEmbedding v n).isEmbedding.continuous_iff.mpr
  change Continuous (fun t : LocalField v => Matrix.transvection i j t)
  apply continuous_matrix
  intro a b
  simp only [Matrix.transvection,Matrix.add_apply,Matrix.single_apply]
  exact continuous_const.add (continuous_id.if_const _ continuous_const)

public lemma continuous_input : Continuous (input v) := by
  have ht (i : B) : Continuous (fun z : Free v => (Pi.single 0 z.2 : Triple v) i) := by
    by_cases hi : i = 0
    · simpa [hi] using (continuous_snd : Continuous (fun z : Free v => z.2))
    · simp only [Pi.single_eq_of_ne hi]
      exact continuous_const
  have hs : Continuous (shear v) := continuous_root v _ _ (by decide)
  have hh : Continuous (line v) := continuous_root v _ _ (by decide)
  exact (continuous_pi fun i => hs.comp
    (((continuous_apply i).comp continuous_fst).add (ht i))).prodMk
      ((continuous_pi fun i => hh.comp (ht i)).prodMk continuous_const)

/-!
## Smoothness and unipotent covariance of the normalized section
-/

section

open Filter Topology

variable {v}

@[expose] public def uniform {A : Type} (f : Gamma v → A) : Prop :=
  ∀ᶠ k in 𝓝 (1 : Gamma v), ∀ g, f (g*k) = f g

public lemma uniform.cont {A : Type} [TopologicalSpace A] {f : Gamma v → A}
    (hf : uniform f) : Continuous f := by
  apply IsLocallyConstant.continuous
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hc : Tendsto (fun g => x⁻¹*g) (𝓝 x) (𝓝 1) := by
    simpa only [inv_mul_cancel] using (continuous_const_mul x⁻¹).tendsto x
  exact (hc.eventually hf).mono fun g hg => by simpa using hg x

public lemma uniform_pack {A : Type} {f : Gamma v → A}
    (hf : ∀ (k : KParts v) g, f (g * pack v k) = f g) : uniform f := by
  let E (n : ℕ) : Set (B → FinitePlaceGL n v) :=
    Set.univ.pi (fun _ => (finitePlaceIntegralSubgroup n v : Set (FinitePlaceGL n v)))
  have hE (n : ℕ) : IsOpen (E n) :=
    isOpen_set_pi Set.finite_univ fun _ _ => finitePlaceIntegralSubgroup_isOpen n v
  have hs (n : ℕ) : (1 : B → FinitePlaceGL n v) ∈ E n :=
    fun _ _ => (finitePlaceIntegralSubgroup n v).one_mem
  have h₀ : IsOpen ({1} : Set (Multiplicative ℤ)) := isOpen_discrete _
  have h := (hE 3).prod ((hE 2).prod h₀)
  apply (eventually_mem_set.mpr (h.mem_nhds (show (1 : Gamma v) ∈ _
    from ⟨hs 3,hs 2,rfl⟩))).mono
  rintro ⟨k,r,t⟩ ⟨hk,hr,ht⟩
  change t = 1 at ht
  subst t
  exact hf (fun i => ⟨k i,hk i (Set.mem_univ i)⟩,fun i => ⟨r i,hr i (Set.mem_univ i)⟩)

public lemma uniform_grade : uniform (grade v) :=
  uniform_pack fun k g => by rw [grade_mul,grade_pack,add_zero]

public structure Wave (χ : Scale v) (f : Gamma v → ℂ) : Prop where
  smooth : uniform f
  upper_rule : ∀ u h z g, f (input v z * (upper v u h * g)) =
    phase v χ (start u) * f (input v (z + free u h) * g)

public lemma generator_wave {b : Physical v} {F : Bundle v} {χ : Scale v} {f : Section v}
    (hb : Extends F b) (hf : Lifts (opposite v χ) f F) : Wave χ (generator v b) :=
  ⟨uniform_pack (generator_compact hb hf),generator_upper hb hf⟩

end

/-!
## The norm on the grade-zero slice

The characteristic function imposing the grade and the actual
upper quotient coordinates are kept inside the Hilbert norm.
-/

section

open Filter Topology

@[expose] public def fiberMass (f : Gamma v → ℂ) (g : Gamma v) : ℝ≥0∞ :=
  ∫⁻ z, energy (f (input v z * g)) ∂freeMeasure v

@[expose] public def layer (r : ℤ) (f : Gamma v → ℂ) (g : Gamma v) : ℝ≥0∞ :=
  if grade v g = r then fiberMass v f g else 0

public lemma energy_zero : energy 0 = 0 := by simp [energy]

public lemma energy_scale (a : ℤ) (w : ℂ) :
    energy ((rootQ v : ℂ) ^ a * w) = Q v a * energy w := by
  have hp := zero_lt_one.trans (rootQ_pos v)
  rw [energy,energy,norm_mul,norm_zpow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
    mul_pow,ENNReal.ofReal_mul (sq_nonneg _),Q]
  have he : ((rootQ v) ^ a) ^ 2 = (v.asIdeal.absNorm : ℝ) ^ a := by
    rw [← zpow_natCast,← zpow_mul,show a * (↑(2 : ℕ) : ℤ) = ↑(2 : ℕ) * a by ring,zpow_mul,
      zpow_natCast,rootQ,Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [he]

variable {v}

attribute [local instance] countableGL countableT free_sigma

public lemma energy_measurable {A : Type} [MeasurableSpace A] {f : A → ℂ} (hf : Measurable f) :
    Measurable (fun x => energy (f x)) :=
  (hf.norm.pow_const (2 : ℕ)).ennreal_ofReal

namespace Wave

variable {χ : Scale v} {f : Gamma v → ℂ} (hf : Wave χ f)
include hf

public lemma sample_measurable : Measurable (sample v f) := by
  have h : MeasurableSet {c : Coordinates v | grade v c.1 = 0} :=
    measurableSet_eq_fun ((uniform_grade (v := v)).cont.measurable.comp measurable_fst) measurable_const
  exact Measurable.ite h (hf.smooth.cont.comp
    (((continuous_input v).comp continuous_snd).mul continuous_fst)).measurable measurable_const

public lemma mass_measurable (g : Gamma v) :
    Measurable (fun z => energy (f (input v z * g))) :=
  energy_measurable (hf.smooth.cont.comp
    ((continuous_input v).mul continuous_const)).measurable

public lemma square_formula :
    squareNorm v f = ∫⁻ g, layer v 0 f g ∂flagMeasure v := by
  rw [squareNorm,density,lintegral_prod _ (energy_measurable hf.sample_measurable).aemeasurable]
  refine lintegral_congr fun g => ?_
  by_cases h : grade v g = 0
  · simp only [sample,h,ite_true,layer,fiberMass]
  · simp only [sample,h,ite_false,layer,energy_zero,lintegral_zero]

public lemma layer_upper (r : ℤ) (u : Uppers v) (h : ShortUppers v) (g : Gamma v) :
    layer v r f (upper v u h * g) = layer v r f g := by
  rw [layer,layer,grade_mul,grade_upper,zero_add]
  have he : fiberMass v f (upper v u h * g) = fiberMass v f g := by
    unfold fiberMass
    refine Eq.trans ?_ ((free_add v (free u h)).lintegral_comp (hf.mass_measurable g))
    apply lintegral_congr
    intro z
    simp only [hf.upper_rule,energy,norm_mul,phase_norm,one_mul]
  rw [he]

end Wave

end

end Fourier

end TruthMines.Results.TripleProductBasic
