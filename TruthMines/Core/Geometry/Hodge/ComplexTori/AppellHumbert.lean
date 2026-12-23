module

public import TruthMines.Core.Geometry.Hodge.ComplexTori.Atlas
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Appell–Humbert line bundles on complex tori

A real alternating form `E` on a complex vector space `V` with
`E (i u) (i v) = E u v` and integer values on a lattice `L` determines the
Hermitian form `H u v = E (i u) v + i E u v` (complex linear in `u`).
Choose an integral bilinear splitting `B - Bᵀ = E` on `L`. Then
`a λ v = exp (π H v λ + π/2 H λ λ + π i B λ λ)` is a holomorphic factor of
automorphy. Gluing the local lifts of the actual quotient `V ⧸ L` by these
factors gives a native Mathlib holomorphic line bundle: the Appell–Humbert
bundle `L(H, α)` with semicharacter `α λ = exp (π i B λ λ)`.

Reference: Birkenhake–Lange, *Complex Abelian Varieties*, §2.2.
-/

namespace TruthMines.Core.Geometry.Hodge.AppellHumbert

open scoped Manifold Topology ContDiff ComplexConjugate
open Set Filter Complex

@[expose] public section

noncomputable section

section Forms

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]

theorem ofReal_smul_vec [IsScalarTower ℝ ℂ V] (r : ℝ) (v : V) : (r : ℂ) • v = r • v := by
  rw [← smul_one_smul ℂ r v, Complex.real_smul, mul_one]

/-- A real alternating form of Hodge type `(1,1)` with integer values on a lattice.
These are exactly the constant representatives of integral `(1,1)` classes of the
torus `V ⧸ L`. -/
structure IntegralHodgeForm (L : Submodule ℤ V) where
  /-- The underlying real bilinear form. -/
  form : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  form_self : ∀ u, form u u = 0
  form_I : ∀ u v, form (I • u) (I • v) = form u v
  form_int : ∀ u ∈ L, ∀ v ∈ L, ∃ n : ℤ, form u v = n

variable {L : Submodule ℤ V} (Ω : IntegralHodgeForm L)

namespace IntegralHodgeForm

theorem form_antisymm (u v : V) : Ω.form u v = -Ω.form v u := by
  have h := Ω.form_self (u + v)
  simp only [map_add, LinearMap.add_apply, Ω.form_self u, Ω.form_self v, zero_add, add_zero] at h
  linarith

theorem form_I_left (u v : V) : Ω.form (I • u) v = -Ω.form u (I • v) := by
  have h := Ω.form_I (I • u) v
  rw [smul_smul, I_mul_I, neg_one_smul, map_neg, LinearMap.neg_apply] at h
  linarith

/-- The Hermitian form `H u v = E (i u) v + i E u v`, complex linear in `u`. -/
def herm (u v : V) : ℂ := (Ω.form (I • u) v : ℂ) + I * (Ω.form u v : ℂ)

theorem herm_add_left (u u' v : V) : Ω.herm (u + u') v = Ω.herm u v + Ω.herm u' v := by
  simp only [herm, smul_add, map_add, LinearMap.add_apply, ofReal_add]
  ring

theorem herm_add_right (u v v' : V) : Ω.herm u (v + v') = Ω.herm u v + Ω.herm u v' := by
  simp only [herm, map_add, ofReal_add]
  ring

theorem herm_real_smul_left (r : ℝ) (u v : V) : Ω.herm (r • u) v = r * Ω.herm u v := by
  simp only [herm, smul_comm I r u, map_smul, LinearMap.smul_apply, smul_eq_mul, ofReal_mul]
  ring

theorem herm_real_smul_right (r : ℝ) (u v : V) : Ω.herm u (r • v) = r * Ω.herm u v := by
  simp only [herm, map_smul, smul_eq_mul, ofReal_mul]
  ring

theorem herm_I_left (u v : V) : Ω.herm (I • u) v = I * Ω.herm u v := by
  simp only [herm, smul_smul, I_mul_I, neg_one_smul, map_neg, LinearMap.neg_apply, ofReal_neg]
  ring_nf
  rw [I_sq]
  ring

theorem herm_zero_right (u : V) : Ω.herm u 0 = 0 := by simp [herm]

theorem herm_im (u v : V) : (Ω.herm u v).im = Ω.form u v := by simp [herm]

theorem herm_re (u v : V) : (Ω.herm u v).re = Ω.form (I • u) v := by simp [herm]

theorem herm_swap (u v : V) : Ω.herm v u = conj (Ω.herm u v) := by
  have h1 := Ω.form_I_left v u
  have h4 := Ω.form_antisymm v (I • u)
  apply Complex.ext
  · rw [herm_re, conj_re, herm_re]
    linarith
  · rw [herm_im, conj_im, herm_im, Ω.form_antisymm]

theorem herm_self_im (u : V) : (Ω.herm u u).im = 0 := by rw [herm_im, Ω.form_self]

theorem herm_self_ofReal (u : V) : ((Ω.herm u u).re : ℂ) = Ω.herm u u := by
  apply Complex.ext <;> simp [Ω.herm_self_im u]

theorem herm_sub_swap (u v : V) : Ω.herm u v - Ω.herm v u = 2 * I * Ω.form u v := by
  rw [Ω.herm_swap u v]
  apply Complex.ext <;> simp [herm_im, herm_re]
  ring

theorem herm_smul_left (a : ℂ) (u v : V) : Ω.herm (a • u) v = a * Ω.herm u v := by
  have ha : a • u = a.re • u + a.im • (I • u) := by
    conv_lhs => rw [← Complex.re_add_im a]
    rw [add_smul, mul_smul, ofReal_smul_vec, ofReal_smul_vec]
  rw [ha, herm_add_left, herm_real_smul_left, herm_real_smul_left, herm_I_left]
  conv_rhs => rw [← Complex.re_add_im a]
  ring

variable [FiniteDimensional ℝ V]

/-- The complex linear functional `v ↦ H v w`. -/
def hermLeft (w : V) : V →L[ℂ] ℂ where
  toFun v := Ω.herm v w
  map_add' u u' := Ω.herm_add_left u u' w
  map_smul' a u := Ω.herm_smul_left a u w
  cont := by
    let f : V →ₗ[ℝ] ℂ :=
      { toFun := fun v => Ω.herm v w
        map_add' := fun u u' => Ω.herm_add_left u u' w
        map_smul' := fun r u => by
          rw [Ω.herm_real_smul_left]
          rfl }
    exact f.continuous_of_finiteDimensional

@[simp] theorem hermLeft_apply (w v : V) : Ω.hermLeft w v = Ω.herm v w := rfl

end IntegralHodgeForm

/-- An integral bilinear splitting `B - Bᵀ = E` of the form on the lattice. -/
structure Splitting where
  /-- The integral bilinear form. -/
  B : L → L → ℤ
  B_add_left : ∀ a a' b, B (a + a') b = B a b + B a' b
  B_add_right : ∀ a b b', B a (b + b') = B a b + B a b'
  B_sub : ∀ a b, (B a b : ℝ) - B b a = Ω.form a b

private theorem form_basis_expand {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ L) (x y : L) :
    Ω.form x y = ∑ i, ∑ j, ((b.repr x i : ℝ) * (b.repr y j : ℝ)) * Ω.form (b i) (b j) := by
  have hx : (x : V) = ∑ i, (b.repr x i : ℝ) • (b i : V) := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Int.cast_smul_eq_zsmul ℝ]
  have hy : (y : V) = ∑ j, (b.repr y j : ℝ) • (b j : V) := by
    conv_lhs => rw [← b.sum_repr y]
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Int.cast_smul_eq_zsmul ℝ]
  rw [hx, hy]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Every integral `(1,1)` form admits an integral splitting: take the strictly
upper-triangular part in a lattice basis. -/
theorem exists_splitting [DiscreteTopology L] [FiniteDimensional ℝ V] [IsZLattice ℝ L] :
    Nonempty (Splitting Ω) := by
  classical
  have := ZLattice.module_free ℝ L
  have := ZLattice.module_finite ℝ L
  let ι := Module.Free.ChooseBasisIndex ℤ L
  let b : Module.Basis ι ℤ L := Module.Free.chooseBasis ℤ L
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hint (i j : ι) : ∃ n : ℤ, Ω.form (b i) (b j) = n :=
    Ω.form_int _ (b i).property _ (b j).property
  let c : ι → ι → ℤ := fun i j => (hint i j).choose
  have hc (i j : ι) : (c i j : ℝ) = Ω.form (b i) (b j) := (hint i j).choose_spec.symm
  let B : L → L → ℤ := fun x y =>
    ∑ i, ∑ j, if e i < e j then b.repr x i * b.repr y j * c i j else 0
  refine ⟨⟨B, ?_, ?_, ?_⟩⟩
  · intro x x' y
    simp only [B, map_add, Finsupp.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  · intro x y y'
    simp only [B, map_add, Finsupp.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  · intro x y
    rw [form_basis_expand Ω b x y]
    simp only [B, Int.cast_sum, Int.cast_ite, Int.cast_mul, Int.cast_zero]
    rw [Finset.sum_comm (f := fun i j => if e i < e j then
      ((b.repr y i : ℤ) : ℝ) * ((b.repr x j : ℤ) : ℝ) * ((c i j : ℤ) : ℝ) else 0),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hc i j]
    rcases lt_trichotomy (e i) (e j) with h | h | h
    · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le)]
      ring
    · have hij : i = j := e.injective h
      subst hij
      rw [ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _), hc, Ω.form_self]
      ring
    · rw [ite_eq_right (not_lt.mpr h.le), ite_eq_left h, hc j i, hc i j, Ω.form_antisymm (b j : V)]
      ring

end Forms

section Factor

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  {L : Submodule ℤ V} (Ω : IntegralHodgeForm L) (s : Splitting Ω)

/-- The Appell–Humbert factor of automorphy
`a l v = exp (π H v l + π/2 H l l + π i B l l)`. -/
def factor (l : L) (v : V) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * Ω.herm v l + (Real.pi : ℂ) / 2 * Ω.herm l l +
    (Real.pi : ℂ) * I * (s.B l l : ℂ))

theorem Splitting.B_zero_left (b : L) : s.B 0 b = 0 := by
  have h := s.B_add_left 0 0 b
  rw [add_zero] at h
  linarith

/-- The cocycle identity of the factor of automorphy; it uses integrality of `E`. -/
theorem factor_add (l m : L) (v : V) :
    factor Ω s (l + m) v = factor Ω s l (v + m) * factor Ω s m v := by
  unfold factor
  rw [← Complex.exp_add]
  have h1 := Ω.herm_sub_swap l m
  have h2 : (Ω.form l m : ℂ) = (s.B l m : ℂ) - (s.B m l : ℂ) := by
    rw [← s.B_sub l m]
    push_cast
    ring
  have key : (Real.pi : ℂ) * Ω.herm v ↑(l + m) + (Real.pi : ℂ) / 2 * Ω.herm ↑(l + m) ↑(l + m) +
      (Real.pi : ℂ) * I * (s.B (l + m) (l + m) : ℂ) =
      ((Real.pi : ℂ) * Ω.herm (v + ↑m) ↑l + (Real.pi : ℂ) / 2 * Ω.herm ↑l ↑l +
        (Real.pi : ℂ) * I * (s.B l l : ℂ) +
      ((Real.pi : ℂ) * Ω.herm v ↑m + (Real.pi : ℂ) / 2 * Ω.herm ↑m ↑m +
        (Real.pi : ℂ) * I * (s.B m m : ℂ))) + (s.B l m : ℂ) * (2 * Real.pi * I) := by
    simp only [Submodule.coe_add, Ω.herm_add_left, Ω.herm_add_right, s.B_add_left,
      s.B_add_right, Int.cast_add]
    linear_combination ((Real.pi : ℂ) / 2) * h1 + ((Real.pi : ℂ) * I) * h2
  rw [key, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

@[simp] theorem factor_zero (v : V) : factor Ω s 0 v = 1 := by
  simp [factor, Ω.herm_zero_right, s.B_zero_left]

/-- The Appell–Humbert Hermitian metric `exp (-π H v v)` on the trivial cover line. -/
def metric (v : V) : ℝ := Real.exp (-(Real.pi * (Ω.herm v v).re))

theorem metric_pos (v : V) : 0 < metric Ω v := Real.exp_pos _

/-- The factor of automorphy is unitary for the metric `exp (-π H v v)`. -/
theorem norm_factor_sq_mul_metric (l : L) (v : V) :
    ‖factor Ω s l v‖ ^ 2 * metric Ω (v + l) = metric Ω v := by
  rw [factor, Complex.norm_exp, sq, metric, metric, ← Real.exp_add, ← Real.exp_add]
  congr 1
  have hswap : (Ω.herm (↑l) v).re = (Ω.herm v ↑l).re := by
    rw [Ω.herm_swap v ↑l, conj_re]
  simp only [Ω.herm_add_left, Ω.herm_add_right, add_re, mul_re, ofReal_re, ofReal_im,
    I_re, I_im, intCast_re, intCast_im, div_re, div_im, hswap, Ω.herm_self_im,
    zero_mul, mul_zero, sub_zero]
  norm_num
  ring

variable [FiniteDimensional ℝ V]

theorem factor_eq_exp (l : L) :
    factor Ω s l = fun v => Complex.exp ((Real.pi : ℂ) * Ω.hermLeft l v +
      ((Real.pi : ℂ) / 2 * Ω.herm l l + (Real.pi : ℂ) * I * (s.B l l : ℂ))) := by
  funext v
  simp only [factor, IntegralHodgeForm.hermLeft_apply, add_assoc]

theorem contDiff_factor (l : L) {n : WithTop ℕ∞} : ContDiff ℂ n (factor Ω s l) := by
  rw [factor_eq_exp]
  exact Complex.contDiff_exp.comp ((contDiff_const.mul (Ω.hermLeft l).contDiff).add contDiff_const)

theorem continuous_factor (l : L) : Continuous (factor Ω s l) :=
  (contDiff_factor Ω s l (n := 0)).continuous

end Factor

section Bundle

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  (L : Submodule ℤ V) [DiscreteTopology L]

/-- The chosen covering chart: a local lift of the quotient to the vector space. -/
def chart (i : ComplexTorus L) : OpenPartialHomeomorph (ComplexTorus L) V :=
  let _ := torusChartedSpace L
  chartAt V i
omit [NormedSpace ℂ V] [NormedSpace ℝ V] in

theorem proj_chart (i : ComplexTorus L) (x : ComplexTorus L) (hx : x ∈ (chart L i).source) :
    QuotientAddGroup.mk (s := L.toAddSubgroup) (chart L i x) = x := by
  let _ := torusChartedSpace L
  rw [← congrFun (torus_chartAt_symm L i) (chart L i x)]
  exact (chart L i).left_inv hx
omit [NormedSpace ℂ V] [NormedSpace ℝ V] in

theorem in_chart (i : ComplexTorus L) : i ∈ (chart L i).source := by
  let _ := torusChartedSpace L
  exact mem_chart_source V i

/-- The deck difference from the lift in chart `i` to the lift in chart `j`
(zero away from the overlap, where it is never used). -/
def displacement (i j x : ComplexTorus L) : L := by
  classical
  exact if h : x ∈ (chart L i).source ∩ (chart L j).source then
    ⟨chart L j x - chart L i x, QuotientAddGroup.eq_iff_sub_mem.1
      ((proj_chart L j x h.2).trans (proj_chart L i x h.1).symm)⟩
  else 0

omit [NormedSpace ℂ V] [NormedSpace ℝ V] in
theorem displacement_val (i j x : ComplexTorus L)
    (hx : x ∈ (chart L i).source ∩ (chart L j).source) :
    (displacement L i j x : V) = chart L j x - chart L i x := by
  simp only [displacement, dite_eq_left hx]

omit [NormedSpace ℂ V] [NormedSpace ℝ V] in
theorem chart_eq_add_displacement (i j x : ComplexTorus L)
    (hx : x ∈ (chart L i).source ∩ (chart L j).source) :
    chart L j x = chart L i x + (displacement L i j x : V) := by
  rw [displacement_val L i j x hx]
  abel

omit [NormedSpace ℂ V] [NormedSpace ℝ V] in
theorem displacement_self (i x : ComplexTorus L) (hx : x ∈ (chart L i).source) :
    displacement L i i x = 0 := by
  apply Subtype.ext
  rw [displacement_val L i i x ⟨hx, hx⟩, sub_self]
  rfl

omit [NormedSpace ℂ V] [NormedSpace ℝ V] in
theorem displacement_comp (i j k x : ComplexTorus L)
    (hx : x ∈ (chart L i).source ∩ (chart L j).source ∩ (chart L k).source) :
    displacement L j k x + displacement L i j x = displacement L i k x := by
  apply Subtype.ext
  change (displacement L j k x : V) + (displacement L i j x : V) =
    (displacement L i k x : V)
  rw [displacement_val L j k x ⟨hx.1.2, hx.2⟩, displacement_val L i j x hx.1,
    displacement_val L i k x ⟨hx.1.1, hx.2⟩]
  abel

omit [NormedSpace ℂ V] [NormedSpace ℝ V] in
theorem displacement_eventually_const (i j x : ComplexTorus L)
    (hx : x ∈ (chart L i).source ∩ (chart L j).source) :
    displacement L i j =ᶠ[𝓝 x] fun _ => displacement L i j x := by
  let U := (chart L i).source ∩ (chart L j).source
  have ho : IsOpen U := (chart L i).open_source.inter (chart L j).open_source
  let Δ : U → L := fun y => ⟨chart L j y - chart L i y, QuotientAddGroup.eq_iff_sub_mem.1
    ((proj_chart L j y y.property.2).trans (proj_chart L i y y.property.1).symm)⟩
  have hc : Continuous Δ :=
    ((((chart L j).continuousOn.mono inter_subset_right).domRestrict).sub
      (((chart L i).continuousOn.mono inter_subset_left).domRestrict)).subtype_mk _
  let O : Set U := Δ ⁻¹' {Δ ⟨x, hx⟩}
  have ho' : IsOpen (Subtype.val '' O : Set (ComplexTorus L)) :=
    ho.isOpenMap_subtype_val _ ((isOpen_discrete _).preimage hc)
  have hx' : x ∈ Subtype.val '' O := ⟨⟨x, hx⟩, rfl, rfl⟩
  filter_upwards [ho'.mem_nhds hx'] with y hy
  obtain ⟨y, hy, rfl⟩ := hy
  change Δ y = Δ ⟨x, hx⟩ at hy
  apply Subtype.ext
  rw [displacement_val L i j y.val y.property, displacement_val L i j x hx]
  exact congrArg Subtype.val hy

variable {L} (Ω : IntegralHodgeForm L) (s : Splitting Ω) [FiniteDimensional ℝ V]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The Mathlib vector bundle core glued by the Appell–Humbert factor of automorphy.
For `F = ℂ` (or `Unit → ℂ`) this is the Appell–Humbert line bundle. -/
def bundleCore : VectorBundleCore ℂ (ComplexTorus L) F (ComplexTorus L) where
  baseSet i := (chart L i).source
  isOpen_baseSet i := (chart L i).open_source
  indexAt := id
  mem_baseSet_at := in_chart L
  coordChange i j x :=
    factor Ω s (displacement L i j x) (chart L i x) • ContinuousLinearMap.id ℂ F
  coordChange_self i x hx z := by
    simp [displacement_self L i x hx]
  continuousOn_coordChange i j x hx := by
    have hc : ContinuousAt (fun y => factor Ω s (displacement L i j x) (chart L i y) •
        ContinuousLinearMap.id ℂ F) x :=
      ((continuous_factor Ω s _).continuousAt.comp ((chart L i).continuousAt hx.1)).smul
        continuousAt_const
    refine (hc.congr_of_eventuallyEq ?_).continuousWithinAt
    filter_upwards [displacement_eventually_const L i j x hx] with y hy
    rw [hy]
  coordChange_comp i j k x hx z := by
    change factor Ω s (displacement L j k x) (chart L j x) •
      (factor Ω s (displacement L i j x) (chart L i x) • z) =
      factor Ω s (displacement L i k x) (chart L i x) • z
    rw [smul_smul, ← displacement_comp L i j k x hx, factor_add,
      ← chart_eq_add_displacement L i j x hx.1]

theorem bundleCore_coordChange (i j x : ComplexTorus L) :
    (bundleCore Ω s F).coordChange i j x =
      factor Ω s (displacement L i j x) (chart L i x) • ContinuousLinearMap.id ℂ F := rfl

/-- The transition functions are holomorphic in the actual analytic torus atlas. -/
theorem bundleCore_isHolomorphic :
    let _ := torusChartedSpace L
    (bundleCore Ω s F).IsContMDiff 𝓘(ℂ,V) ω := by
  let _ := torusChartedSpace L
  let _ : IsManifold 𝓘(ℂ,V) ω (ComplexTorus L) := torus_isManifold L
  constructor
  intro i j x hx
  let g : V → F →L[ℂ] F := fun v =>
    factor Ω s (displacement L i j x) v • ContinuousLinearMap.id ℂ F
  have hg : ContDiff ℂ ω g := (contDiff_factor Ω s _).smul contDiff_const
  have hch : ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,V) ω (chart L i) x :=
    (contMDiffOn_chart (I := 𝓘(ℂ,V)) (n := ω) (x := i)).contMDiffAt
      ((chart L i).open_source.mem_nhds hx.1)
  have h := hg.contMDiff.contMDiffAt.comp x hch
  refine (h.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [displacement_eventually_const L i j x hx] with y hy
  change factor Ω s (displacement L i j y) (chart L i y) • ContinuousLinearMap.id ℂ F =
    factor Ω s (displacement L i j x) (chart L i y) • ContinuousLinearMap.id ℂ F
  rw [hy]

/-- The fiber of the Appell–Humbert line bundle. -/
abbrev LineFiber (x : ComplexTorus L) := (bundleCore Ω s (Unit → ℂ)).Fiber x

/-- The Appell–Humbert line bundle is a native Mathlib holomorphic vector bundle. -/
theorem line_isHolomorphic :
    let _ := torusChartedSpace L
    ContMDiffVectorBundle ω (Unit → ℂ) (LineFiber Ω s) 𝓘(ℂ,V) := by
  let _ := torusChartedSpace L
  let _ := bundleCore_isHolomorphic Ω s (Unit → ℂ)
  exact (bundleCore Ω s (Unit → ℂ)).instContMDiffVectorBundle

/-- The metric of the cover in chart `i`. -/
def chartMetric (i x : ComplexTorus L) : ℝ := metric Ω (chart L i x)

omit [FiniteDimensional ℝ V] in
/-- On overlaps the chart metrics transform by the squared norm of the transition. -/
theorem chartMetric_change (i j x : ComplexTorus L)
    (hx : x ∈ (chart L i).source ∩ (chart L j).source) :
    ‖factor Ω s (displacement L i j x) (chart L i x)‖ ^ 2 * chartMetric Ω j x =
      chartMetric Ω i x := by
  rw [chartMetric, chartMetric, chart_eq_add_displacement L i j x hx]
  exact norm_factor_sq_mul_metric Ω s _ _

end Bundle

end
end

end TruthMines.Core.Geometry.Hodge.AppellHumbert
