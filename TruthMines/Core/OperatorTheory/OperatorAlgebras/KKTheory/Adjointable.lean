module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.NonUnital
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Module.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Hilbert C*-modules, standard modules, and adjointable operators

Building directly on Mathlib's `CStarModule`, this file develops right Hilbert `B`-modules via
`CStarModule Bᵐᵒᵖ E` (avoiding duplication of `CStarModule` and its norm core), together with:

* Right-module Cauchy–Schwarz inequalities `innerR_self_mul_self_le` and `norm_innerR_le`, and
  the Hilbert C*-module norm identity `norm_eq_csSup_innerR`.
* Adjointable operators `Adjointable B E F` (`ℒ_B(E, F)`), automatic `ℂ`-linearity,
  right `B`-linearity, automatic boundedness via the Closed Graph Theorem
  (`ContinuousLinearMap.ofSeqClosedGraph`), the C*-identity `norm_adj_comp_self`, completeness,
  and the `CStarAlgebra` structure on `Adjointable B E E`.
* Unitary equivalences `AdjointableEquiv B E F` (`E ≃_u F`).
* The standard finite module `StdFinite n B := WithCStarModule (Bᵐᵒᵖ) (Fin n → Bᵐᵒᵖ)` and the standard
  right Hilbert `B`-module `StdHilbert B` (`ℓ²(ℕ, B)`, countably generated when `B` is σ-unital),
  with coordinate embeddings
  `stdSingle`, finite-rank projections `stdProj`, `stdHilbertAddEquiv`, and completeness.
* Positivity of Gram matrices in `CStarMatrix (Fin n) (Fin n) B` and the positivity criterion
  `innerR_nonneg_of_nonneg` for adjointable operators.

## References

* E. C. Lance, *Hilbert C*-Modules: A Toolkit for Operator Algebraists*, Cambridge University
  Press, 1995, Ch. 1–2 and Ch. 4.
* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., Cambridge University Press, 1998,
  Ch. VI (§13).
* K. K. Jensen and K. Thomsen, *Elements of KK-Theory*, Birkhäuser, 1991, Ch. 1.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace NNReal BigOperators

namespace TruthMines.Core.OperatorTheory.OperatorAlgebras.KKTheory

/-! ### Right Hilbert C*-module helpers over `CStarModule Bᵐᵒᵖ E` -/

section RightModule

variable {B E F : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Right action of `b : B` on a right Hilbert `B`-module encoded as `CStarModule Bᵐᵒᵖ E`. -/
abbrev rsmul [SMul Bᵐᵒᵖ E] (x : E) (b : B) : E := MulOpposite.op b • x

/-- The `B`-valued inner product of a right Hilbert `B`-module, linear in the second variable
and conjugate-linear in the first (`innerR B x y = star x * y` on `Bᵐᵒᵖ`). -/
abbrev innerR (B : Type*) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup E] [Module ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
    (x y : E) : B :=
  MulOpposite.unop (inner Bᵐᵒᵖ x y)

variable [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
variable [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F]

@[simp] lemma innerR_add_right (x y z : E) :
    innerR B x (y + z) = innerR B x y + innerR B x z := by
  simp [innerR]

@[simp] lemma innerR_add_left (x y z : E) :
    innerR B (x + y) z = innerR B x z + innerR B y z := by
  simp [innerR, CStarModule.inner_add_left]

@[simp] lemma innerR_sub_right (x y z : E) :
    innerR B x (y - z) = innerR B x y - innerR B x z := by
  simp [innerR, CStarModule.inner_sub_right]

@[simp] lemma innerR_sub_left (x y z : E) :
    innerR B (x - y) z = innerR B x z - innerR B y z := by
  simp [innerR, CStarModule.inner_sub_left]

@[simp] lemma innerR_zero_right (x : E) : innerR B x 0 = 0 := by
  simp [innerR]

@[simp] lemma innerR_zero_left (x : E) : innerR B 0 x = 0 := by
  simp [innerR]

@[simp] lemma innerR_neg_right (x y : E) : innerR B x (-y) = -innerR B x y := by
  simp [innerR]

@[simp] lemma innerR_neg_left (x y : E) : innerR B (-x) y = -innerR B x y := by
  simp [innerR]

@[simp] lemma innerR_smul_right (c : ℂ) (x y : E) :
    innerR B x (c • y) = c • innerR B x y := by
  simp [innerR]

@[simp] lemma innerR_smul_left (c : ℂ) (x y : E) :
    innerR B (c • x) y = star c • innerR B x y := by
  simp [innerR, CStarModule.inner_smul_left_complex]

@[simp] lemma innerR_rsmul_right (x y : E) (b : B) :
    innerR B x (rsmul y b) = innerR B x y * b := by
  simp [innerR, rsmul]

@[simp] lemma innerR_rsmul_left (x y : E) (b : B) :
    innerR B (rsmul x b) y = star b * innerR B x y := by
  simp [innerR, rsmul, CStarModule.inner_op_smul_left]

@[simp] lemma star_innerR (x y : E) : star (innerR B x y) = innerR B y x := by
  change MulOpposite.unop (star (inner Bᵐᵒᵖ x y)) = MulOpposite.unop (inner Bᵐᵒᵖ y x)
  rw [CStarModule.star_inner]

lemma innerR_self_nonneg (x : E) : 0 ≤ innerR B x x :=
  CStarModule.inner_self_nonneg (A := Bᵐᵒᵖ) (x := x)

lemma innerR_self_eq_zero_iff (x : E) : innerR B x x = 0 ↔ x = 0 := by
  change MulOpposite.unop (inner Bᵐᵒᵖ x x) = 0 ↔ x = 0
  rw [MulOpposite.unop_eq_zero_iff]
  exact CStarModule.inner_self (A := Bᵐᵒᵖ)

lemma innerR_sum_right {ι : Type*} (s : Finset ι) (x : E) (y : ι → E) :
    innerR B x (∑ i ∈ s, y i) = ∑ i ∈ s, innerR B x (y i) := by
  simp [innerR]

lemma innerR_sum_left {ι : Type*} (s : Finset ι) (x : ι → E) (y : E) :
    innerR B (∑ i ∈ s, x i) y = ∑ i ∈ s, innerR B (x i) y := by
  simp [innerR]

lemma norm_eq_sqrt_norm_innerR_self (x : E) : ‖x‖ = √‖innerR B x x‖ := by
  simpa [innerR, MulOpposite.norm_unop] using CStarModule.norm_eq_sqrt_norm_inner_self (A := Bᵐᵒᵖ) x

lemma norm_sq_eq_norm_innerR_self (x : E) : ‖x‖ ^ 2 = ‖innerR B x x‖ := by
  simpa [innerR, MulOpposite.norm_unop] using CStarModule.norm_sq_eq Bᵐᵒᵖ (x := x)

/-- Hilbert C*-module Cauchy–Schwarz inequality in `B`-valued order form (Lance Prop. 1.1):
`⟨x, y⟩* ⟨x, y⟩ ≤ ‖⟨x, x⟩‖ • ⟨y, y⟩`. -/
theorem innerR_self_mul_self_le (x y : E) :
    star (innerR B x y) * innerR B x y ≤ ‖innerR B x x‖ • innerR B y y := by
  have h := CStarModule.inner_mul_inner_swap_le (A := Bᵐᵒᵖ) (x := x) (y := y)
  have h' : MulOpposite.unop (inner Bᵐᵒᵖ x y * inner Bᵐᵒᵖ y x) ≤
      MulOpposite.unop (‖x‖ ^ 2 • inner Bᵐᵒᵖ y y) := h
  rw [norm_sq_eq_norm_innerR_self (B := B) x] at h'
  simpa [innerR, star_innerR] using h'

/-- Hilbert C*-module Cauchy–Schwarz inequality in norm form (Lance Prop. 1.1):
`‖⟨x, y⟩‖ ≤ ‖x‖ * ‖y‖`. -/
theorem norm_innerR_le (x y : E) : ‖innerR B x y‖ ≤ ‖x‖ * ‖y‖ := by
  simpa [innerR, MulOpposite.norm_unop] using CStarModule.norm_inner_le (A := Bᵐᵒᵖ) E (x := x) (y := y)

/-- Right `B`-module norm submultiplicativity: `‖x ⬝ b‖ ≤ ‖x‖ * ‖b‖`. -/
lemma norm_rsmul_le (x : E) (b : B) : ‖rsmul x b‖ ≤ ‖x‖ * ‖b‖ := by
  have hsq : ‖rsmul x b‖ ^ 2 ≤ (‖x‖ * ‖b‖) ^ 2 := by
    rw [norm_sq_eq_norm_innerR_self (B := B), innerR_rsmul_left, innerR_rsmul_right, ← mul_assoc]
    have hle : star b * innerR B x x * b ≤ ‖innerR B x x‖ • (star b * b) := by
      simpa only [mul_assoc] using
        CStarAlgebra.star_left_conjugate_le_norm_smul b (innerR B x x)
          (innerR_self_nonneg (B := B) x).isSelfAdjoint
    have hnn : 0 ≤ star b * innerR B x x * b := by
      simpa only [mul_assoc] using
        star_left_conjugate_nonneg (innerR_self_nonneg (B := B) x) b
    calc ‖star b * innerR B x x * b‖
        ≤ ‖‖innerR B x x‖ • (star b * b)‖ := CStarAlgebra.norm_le_norm_of_le_of_nonneg hle hnn
      _ = ‖innerR B x x‖ * ‖star b * b‖ := by
          rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
      _ = ‖x‖ ^ 2 * ‖b‖ ^ 2 := by
          rw [norm_sq_eq_norm_innerR_self (B := B), CStarRing.norm_star_mul_self, sq]
      _ = (‖x‖ * ‖b‖) ^ 2 := by ring
  nlinarith [norm_nonneg (rsmul x b), mul_nonneg (norm_nonneg x) (norm_nonneg b)]

/-- Hilbert C*-module norm duality identity: `‖x‖ = sup_{‖y‖ ≤ 1} ‖⟨y, x⟩‖`. -/
theorem norm_eq_csSup_innerR (x : E) :
    ‖x‖ = sSup { ‖innerR B y x‖ | (y : E) (_ : ‖y‖ ≤ 1) } := by
  simpa [innerR, MulOpposite.norm_unop] using CStarModule.norm_eq_csSup (A := Bᵐᵒᵖ) x

end RightModule

lemma eq_zero_of_forall_innerR_eq_zero (B : Type*) [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E]
    [CStarModule Bᵐᵒᵖ E] {x : E} (h : ∀ y : E, innerR B x y = 0) : x = 0 :=
  (innerR_self_eq_zero_iff (B := B) x).mp (h x)

lemma eq_of_forall_innerR_eq (B : Type*) [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E]
    [CStarModule Bᵐᵒᵖ E] {x y : E} (h : ∀ z : E, innerR B x z = innerR B y z) : x = y :=
  sub_eq_zero.mp <| eq_zero_of_forall_innerR_eq_zero B fun z => by
    rw [innerR_sub_left, h z, sub_self]

lemma innerR_eq_of_innerR_right (B : Type*) [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E]
    [CStarModule Bᵐᵒᵖ E] {x y : E} (h : ∀ z : E, innerR B z x = innerR B z y) : x = y :=
  eq_of_forall_innerR_eq B fun z => by
    calc innerR B x z = star (innerR B z x) := (star_innerR z x).symm
      _ = star (innerR B z y) := congrArg star (h z)
      _ = innerR B y z := star_innerR z y

section RightModule2

variable {B E F : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
variable [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F]



lemma continuous_innerR : Continuous fun p : E × E => innerR B p.1 p.2 :=
  MulOpposite.continuous_unop.comp (CStarModule.continuous_inner (A := Bᵐᵒᵖ) (E := E))

lemma rsmul_add_left (x y : E) (b : B) : rsmul (x + y) b = rsmul x b + rsmul y b :=
  eq_of_forall_innerR_eq B fun z => by simp [mul_add]

lemma rsmul_add_right (x : E) (b c : B) : rsmul x (b + c) = rsmul x b + rsmul x c :=
  eq_of_forall_innerR_eq B fun z => by simp [add_mul]

lemma rsmul_sub_left (x y : E) (b : B) : rsmul (x - y) b = rsmul x b - rsmul y b :=
  eq_of_forall_innerR_eq B fun z => by simp [mul_sub]

lemma rsmul_sub_right (x : E) (b c : B) : rsmul x (b - c) = rsmul x b - rsmul x c :=
  eq_of_forall_innerR_eq B fun z => by simp [sub_mul]

lemma rsmul_zero_right (x : E) : rsmul x (0 : B) = 0 :=
  eq_of_forall_innerR_eq B fun z => by simp

lemma rsmul_zero_left (b : B) : rsmul (0 : E) b = 0 :=
  eq_of_forall_innerR_eq B fun z => by simp

lemma rsmul_neg_left (x : E) (b : B) : rsmul (-x) b = -rsmul x b :=
  eq_of_forall_innerR_eq B fun z => by simp

lemma rsmul_mul (x : E) (b c : B) : rsmul (rsmul x b) c = rsmul x (b * c) :=
  eq_of_forall_innerR_eq B fun z => by simp [mul_assoc]

lemma rsmul_smul_left (c : ℂ) (x : E) (b : B) : rsmul (c • x) b = c • rsmul x b :=
  eq_of_forall_innerR_eq B fun z => by simp [mul_smul_comm]

lemma rsmul_smul_right (c : ℂ) (x : E) (b : B) : rsmul x (c • b) = c • rsmul x b :=
  eq_of_forall_innerR_eq B fun z => by simp [smul_mul_assoc]

lemma rsmul_sum_left {ι : Type*} (s : Finset ι) (x : ι → E) (b : B) :
    rsmul (∑ i ∈ s, x i) b = ∑ i ∈ s, rsmul (x i) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rsmul_zero_left]
  | insert a s ha ih => simp [Finset.sum_insert ha, rsmul_add_left, ih]

lemma rsmul_sum_right {ι : Type*} (s : Finset ι) (x : E) (b : ι → B) :
    rsmul x (∑ i ∈ s, b i) = ∑ i ∈ s, rsmul x (b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rsmul_zero_right]
  | insert a s ha ih => simp [Finset.sum_insert ha, rsmul_add_right, ih]

lemma continuous_rsmul : Continuous fun p : E × B => rsmul p.1 p.2 := by
  refine Metric.continuous_iff.mpr fun ⟨x, b⟩ ε hε => ?_
  let δ := min 1 (ε / (‖x‖ + ‖b‖ + 2))
  have hδpos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  refine ⟨δ, hδpos, fun ⟨x', b'⟩ hdist => ?_⟩
  have hdist' : max ‖x' - x‖ ‖b' - b‖ < δ := by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hdist
    exact hdist
  have hx : ‖x' - x‖ < δ := (le_max_left _ _).trans_lt hdist'
  have hb : ‖b' - b‖ < δ := (le_max_right _ _).trans_lt hdist'
  have hsub : rsmul x' b' - rsmul x b =
      rsmul (x' - x) (b' - b) + rsmul (x' - x) b + rsmul x (b' - b) :=
    eq_of_forall_innerR_eq B fun z => by
      simp only [innerR_sub_left, innerR_add_left, innerR_rsmul_left, star_sub, sub_mul, mul_sub]
      abel
  change dist (rsmul x' b') (rsmul x b) < ε
  rw [dist_eq_norm, hsub]
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ ε / (‖x‖ + ‖b‖ + 2) := min_le_right _ _
  calc ‖rsmul (x' - x) (b' - b) + rsmul (x' - x) b + rsmul x (b' - b)‖
      ≤ ‖rsmul (x' - x) (b' - b)‖ + ‖rsmul (x' - x) b‖ + ‖rsmul x (b' - b)‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ ‖x' - x‖ * ‖b' - b‖ + ‖x' - x‖ * ‖b‖ + ‖x‖ * ‖b' - b‖ := by
        gcongr <;> exact norm_rsmul_le ..
    _ < δ * 1 + δ * ‖b‖ + ‖x‖ * δ := by
        have h1 : ‖x' - x‖ * ‖b' - b‖ < δ * 1 := by
          calc ‖x' - x‖ * ‖b' - b‖ ≤ δ * ‖b' - b‖ := by gcongr
            _ < δ * 1 := by gcongr; exact hb.trans_le hδ1
        have h2 : ‖x' - x‖ * ‖b‖ ≤ δ * ‖b‖ := by gcongr
        have h3 : ‖x‖ * ‖b' - b‖ ≤ ‖x‖ * δ := by gcongr
        linarith
    _ = δ * (‖x‖ + ‖b‖ + 1) := by ring
    _ ≤ (ε / (‖x‖ + ‖b‖ + 2)) * (‖x‖ + ‖b‖ + 1) := by gcongr
    _ < (ε / (‖x‖ + ‖b‖ + 2)) * (‖x‖ + ‖b‖ + 2) := by gcongr; linarith
    _ = ε := div_mul_cancel₀ ε (by positivity)

/-- Canonical approximate-unit factorization inside any Hilbert C*-module:
for every `x : E`, `x = lim_{k → ∞} x ⬝ c_k` where `c_k = f_k(⟨x, x⟩) ∈ B` with
`f_k(t) = t / (t + 1 / (k + 1))`. -/
lemma tendsto_rsmul_self_approx (x : E) :
    let c : ℕ → B := fun k =>
      cfcₙ (fun t : ℝ => t / (t + ((k + 1 : ℕ) : ℝ)⁻¹)) (innerR B x x)
    Filter.Tendsto (fun k => rsmul x (c k)) Filter.atTop (nhds x) := by
  intro c
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (ε ^ 2))
  refine ⟨N, fun k hk => ?_⟩
  set δ : ℝ := ((k + 1 : ℕ) : ℝ)⁻¹
  have hδpos : 0 < δ := by positivity
  have ha_nn : 0 ≤ innerR B x x := innerR_self_nonneg x
  set a : B := innerR B x x
  set f : ℝ → ℝ := fun t => t / (t + δ)
  have hf_cont : ContinuousOn f (quasispectrum ℝ a) := by
    intro t ht
    have htnn : 0 ≤ t := quasispectrum_nonneg_of_nonneg a ha_nn t ht
    have hden : t + δ ≠ 0 := by linarith
    exact (continuousAt_id.div (continuousAt_id.add continuousAt_const) hden).continuousWithinAt
  have hck_nn : 0 ≤ c k := cfcₙ_nonneg fun t ht =>
    div_nonneg (quasispectrum_nonneg_of_nonneg a ha_nn t ht)
      (by linarith [quasispectrum_nonneg_of_nonneg a ha_nn t ht])
  have hck_sa : star (c k) = c k := hck_nn.isSelfAdjoint.star_eq
  have hinner : innerR B (x - rsmul x (c k)) (x - rsmul x (c k)) =
      cfcₙ (fun t : ℝ => t * (1 - f t) ^ 2) a := by
    have h1 : innerR B (x - rsmul x (c k)) (x - rsmul x (c k)) =
        a - a * c k - c k * a + c k * a * c k := by
      simp only [innerR_sub_left, innerR_sub_right, innerR_rsmul_left, innerR_rsmul_right,
        hck_sa, a, sub_mul]
      abel
    rw [h1]
    have hid : cfcₙ (id : ℝ → ℝ) a = a := cfcₙ_id ℝ a
    have hf0 : f 0 = 0 := by simp [f]
    have hcfcmul : cfcₙ f a * a = cfcₙ (fun t : ℝ => f t * t) a := by
      conv_lhs => arg 2; rw [← hid]
      exact (cfcₙ_mul f id a hf_cont hf0 continuousOn_id rfl).symm
    have hmulcfc : a * cfcₙ f a = cfcₙ (fun t : ℝ => t * f t) a := by
      conv_lhs => arg 1; rw [← hid]
      exact (cfcₙ_mul id f a continuousOn_id rfl hf_cont hf0).symm
    have htrpl : cfcₙ f a * a * cfcₙ f a = cfcₙ (fun t : ℝ => f t * t * f t) a := by
      rw [hcfcmul]
      exact (cfcₙ_mul (fun t => f t * t) f a (hf_cont.mul continuousOn_id) (by simp [hf0])
        hf_cont hf0).symm
    rw [show c k = cfcₙ f a from rfl, htrpl, hmulcfc, hcfcmul]
    have hsum : cfcₙ (fun t => t - t * f t - f t * t + f t * t * f t) a =
        a - cfcₙ (fun t => t * f t) a - cfcₙ (fun t => f t * t) a +
          cfcₙ (fun t => f t * t * f t) a := by
      rw [cfcₙ_add (fun t => t - t * f t - f t * t) (fun t => f t * t * f t) a
            ((continuousOn_id.sub (continuousOn_id.mul hf_cont)).sub (hf_cont.mul continuousOn_id))
            (by simp [hf0])
            ((hf_cont.mul continuousOn_id).mul hf_cont) (by simp [hf0]),
          cfcₙ_sub (fun t => t - t * f t) (fun t => f t * t) a
            (continuousOn_id.sub (continuousOn_id.mul hf_cont)) (by simp [hf0])
            (hf_cont.mul continuousOn_id) (by simp [hf0]),
          cfcₙ_sub (fun t : ℝ => t) (fun t => t * f t) a continuousOn_id rfl
            (continuousOn_id.mul hf_cont) (by simp [hf0]),
          show cfcₙ (fun t : ℝ => t) a = a from hid]
    rw [← hsum]
    exact cfcₙ_congr fun t _ => by ring
  have hbound : ‖innerR B (x - rsmul x (c k)) (x - rsmul x (c k))‖ ≤ δ := by
    rw [hinner]
    refine norm_cfcₙ_le fun t ht => ?_
    have htnn : 0 ≤ t := quasispectrum_nonneg_of_nonneg a ha_nn t ht
    have hden : 0 < t + δ := by linarith
    have heq : t * (1 - f t) ^ 2 = t * δ ^ 2 / (t + δ) ^ 2 := by
      simp only [f]; field_simp; ring
    rw [heq, Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg t, sq_nonneg δ]
  have hsq : ‖rsmul x (c k) - x‖ ^ 2 ≤ δ := by
    rw [norm_sub_rev, norm_sq_eq_norm_innerR_self (B := B)]
    exact hbound
  have hδ_lt : δ < ε ^ 2 := by
    have hk1 : (1 : ℝ) / ε ^ 2 < ((k + 1 : ℕ) : ℝ) := by
      calc 1 / ε ^ 2 < (N : ℝ) := hN
        _ ≤ (k : ℝ) := Nat.cast_le.mpr hk
        _ < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    rw [show δ = 1 / ((k + 1 : ℕ) : ℝ) by simp [δ, one_div]]
    exact (div_lt_iff₀ (by positivity)).mpr <| by
      have := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hk1
      linarith
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (rsmul x (c k) - x)]

end RightModule2

/-! ### Adjointable operators `ℒ_B(E, F)` -/

section Adjointable

variable (B : Type*) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
variable (E F G : Type*)
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
variable [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F]
variable [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Bᵐᵒᵖ G] [CStarModule Bᵐᵒᵖ G]

/-- An adjointable operator between right Hilbert `B`-modules `E` and `F`.
Linearity over `ℂ`, right `B`-linearity, uniqueness of the adjoint, and boundedness
follow automatically from `inner_map_left` (Lance Prop. 1.2). -/
structure Adjointable where
  toFun : E → F
  adjointFun : F → E
  inner_map_left : ∀ x y, innerR B (toFun x) y = innerR B x (adjointFun y)

namespace Adjointable

variable {B E F G}

instance : CoeFun (Adjointable B E F) fun _ => E → F := ⟨Adjointable.toFun⟩

lemma inner_map_right (T : Adjointable B E F) (y : F) (x : E) :
    innerR B y (T x) = innerR B (T.adjointFun y) x := by
  have h := congrArg star (T.inner_map_left x y)
  simpa [star_innerR] using h

@[ext]
lemma ext {S T : Adjointable B E F} (h : ∀ x, S x = T x) : S = T := by
  have hfun : S.toFun = T.toFun := funext h
  have hadj : S.adjointFun = T.adjointFun := funext fun y =>
    innerR_eq_of_innerR_right B fun x => by
      rw [← S.inner_map_left, ← T.inner_map_left, h x]
  cases S; cases T; congr

lemma adjointFun_unique {T : Adjointable B E F} {S : F → E}
    (h : ∀ x y, innerR B (T x) y = innerR B x (S y)) : S = T.adjointFun :=
  funext fun y => innerR_eq_of_innerR_right B fun x => by
    rw [← h x y, T.inner_map_left x y]

@[simp] lemma map_add (T : Adjointable B E F) (x y : E) : T (x + y) = T x + T y :=
  eq_of_forall_innerR_eq B fun z => by
    rw [T.inner_map_left, innerR_add_left, innerR_add_left, T.inner_map_left, T.inner_map_left]

@[simp] lemma map_zero (T : Adjointable B E F) : T 0 = 0 :=
  eq_of_forall_innerR_eq B fun z => by rw [T.inner_map_left, innerR_zero_left, innerR_zero_left]

@[simp] lemma map_neg (T : Adjointable B E F) (x : E) : T (-x) = -T x :=
  eq_of_forall_innerR_eq B fun z => by
    rw [T.inner_map_left, innerR_neg_left, innerR_neg_left, T.inner_map_left]

@[simp] lemma map_sub (T : Adjointable B E F) (x y : E) : T (x - y) = T x - T y :=
  eq_of_forall_innerR_eq B fun z => by
    rw [T.inner_map_left, innerR_sub_left, innerR_sub_left, T.inner_map_left, T.inner_map_left]

@[simp] lemma map_smul (T : Adjointable B E F) (c : ℂ) (x : E) : T (c • x) = c • T x :=
  eq_of_forall_innerR_eq B fun z => by
    rw [T.inner_map_left, innerR_smul_left, innerR_smul_left, T.inner_map_left]

@[simp] lemma map_rsmul (T : Adjointable B E F) (x : E) (b : B) :
    T (rsmul x b) = rsmul (T x) b :=
  eq_of_forall_innerR_eq B fun z => by
    rw [T.inner_map_left, innerR_rsmul_left, innerR_rsmul_left, T.inner_map_left]

/-- The underlying `ℂ`-linear map of an adjointable operator. -/
def toLinearMap (T : Adjointable B E F) : E →ₗ[ℂ] F where
  toFun := T.toFun
  map_add' := T.map_add
  map_smul' := T.map_smul

/-- Automatic continuity / boundedness of adjointable operators via the Closed Graph Theorem
(Lance Prop. 1.2). -/
noncomputable def toCLM [CompleteSpace E] [CompleteSpace F] (T : Adjointable B E F) :
    E →L[ℂ] F :=
  ContinuousLinearMap.ofSeqClosedGraph (g := T.toLinearMap) fun u x y hu hy => by
    refine eq_of_forall_innerR_eq B fun z => ?_
    have h1 : Filter.Tendsto (fun n => innerR B (T (u n)) z) Filter.atTop (nhds (innerR B y z)) :=
      (continuous_innerR (B := B)).continuousAt.tendsto.comp (hy.prodMk_nhds tendsto_const_nhds)
    have h2 : Filter.Tendsto (fun n => innerR B (u n) (T.adjointFun z)) Filter.atTop
        (nhds (innerR B x (T.adjointFun z))) :=
      (continuous_innerR (B := B)).continuousAt.tendsto.comp (hu.prodMk_nhds tendsto_const_nhds)
    simp_rw [T.inner_map_left] at h1
    exact tendsto_nhds_unique h1 ((T.inner_map_left x z).symm ▸ h2)

@[simp] lemma toCLM_apply [CompleteSpace E] [CompleteSpace F] (T : Adjointable B E F) (x : E) :
    T.toCLM x = T x :=
  congrFun (ContinuousLinearMap.coeFn_ofSeqClosedGraph _) x

lemma toCLM_injective [CompleteSpace E] [CompleteSpace F] :
    Function.Injective (toCLM (B := B) (E := E) (F := F)) := fun _ _ h =>
  ext fun x => by simpa [toCLM_apply] using congrArg (fun f : E →L[ℂ] F => f x) h

/-- Adjoint of an adjointable operator. -/
def adj (T : Adjointable B E F) : Adjointable B F E where
  toFun := T.adjointFun
  adjointFun := T.toFun
  inner_map_left x y := (T.inner_map_right x y).symm

@[simp] lemma adj_apply (T : Adjointable B E F) (y : F) : T.adj y = T.adjointFun y := rfl
@[simp] lemma adj_adj (T : Adjointable B E F) : T.adj.adj = T := by cases T; rfl

/-- Composition of adjointable operators. -/
def comp (S : Adjointable B F G) (T : Adjointable B E F) : Adjointable B E G where
  toFun x := S (T x)
  adjointFun z := T.adj (S.adj z)
  inner_map_left x z := by rw [S.inner_map_left, T.inner_map_left]; rfl

@[simp] lemma comp_apply (S : Adjointable B F G) (T : Adjointable B E F) (x : E) :
    S.comp T x = S (T x) := rfl

@[simp] lemma adj_comp (S : Adjointable B F G) (T : Adjointable B E F) :
    (S.comp T).adj = T.adj.comp S.adj :=
  ext fun _ => rfl

/-- Identity adjointable operator. -/
def id (B : Type*) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] :
    Adjointable B E E where
  toFun x := x
  adjointFun x := x
  inner_map_left _ _ := rfl

@[simp] lemma id_apply (x : E) : Adjointable.id B E x = x := rfl
@[simp] lemma adj_id : (Adjointable.id B E).adj = Adjointable.id B E := rfl

instance : Zero (Adjointable B E F) where
  zero := ⟨0, 0, fun _ _ => by simp⟩

instance : Add (Adjointable B E F) where
  add S T := ⟨fun x => S x + T x, fun y => S.adj y + T.adj y, fun x y => by
    rw [innerR_add_left, innerR_add_right, S.inner_map_left, T.inner_map_left]; rfl⟩

instance : Neg (Adjointable B E F) where
  neg T := ⟨fun x => -T x, fun y => -T.adj y, fun x y => by
    rw [innerR_neg_left, innerR_neg_right, T.inner_map_left]; rfl⟩

instance : Sub (Adjointable B E F) where
  sub S T := ⟨fun x => S x - T x, fun y => S.adj y - T.adj y, fun x y => by
    rw [innerR_sub_left, innerR_sub_right, S.inner_map_left, T.inner_map_left]; rfl⟩

instance : SMul ℂ (Adjointable B E F) where
  smul c T := ⟨fun x => c • T x, fun y => star c • T.adj y, fun x y => by
    rw [innerR_smul_left, innerR_smul_right, T.inner_map_left]; rfl⟩

noncomputable instance : SMul ℝ (Adjointable B E F) where
  smul r T := ⟨fun x => r • T x, fun y => r • T.adj y, fun x y => by
    change innerR B ((r : ℂ) • T x) y = innerR B x ((r : ℂ) • T.adj y)
    rw [innerR_smul_left, innerR_smul_right, T.inner_map_left, Complex.star_def, Complex.conj_ofReal]
    rfl⟩

@[simp] lemma zero_apply (x : E) : (0 : Adjointable B E F) x = 0 := rfl
@[simp] lemma add_apply (S T : Adjointable B E F) (x : E) : (S + T) x = S x + T x := rfl
@[simp] lemma neg_apply (T : Adjointable B E F) (x : E) : (-T) x = -T x := rfl
@[simp] lemma sub_apply (S T : Adjointable B E F) (x : E) : (S - T) x = S x - T x := rfl
@[simp] lemma smul_apply (c : ℂ) (T : Adjointable B E F) (x : E) : (c • T) x = c • T x := rfl
@[simp] lemma adj_zero : (0 : Adjointable B E F).adj = 0 := ext fun _ => rfl
@[simp] lemma adj_add (S T : Adjointable B E F) : (S + T).adj = S.adj + T.adj := ext fun _ => rfl
@[simp] lemma adj_neg (T : Adjointable B E F) : (-T).adj = -T.adj := ext fun _ => rfl
@[simp] lemma adj_sub (S T : Adjointable B E F) : (S - T).adj = S.adj - T.adj := ext fun _ => rfl
@[simp] lemma adj_smul (c : ℂ) (T : Adjointable B E F) : (c • T).adj = star c • T.adj :=
  ext fun _ => rfl

instance : AddCommGroup (Adjointable B E F) where
  add_assoc _ _ _ := ext fun _ => add_assoc _ _ _
  zero_add _ := ext fun _ => zero_add _
  add_zero _ := ext fun _ => add_zero _
  neg_add_cancel _ := ext fun _ => neg_add_cancel _
  add_comm _ _ := ext fun _ => add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ => sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℂ (Adjointable B E F) where
  one_smul _ := ext fun _ => one_smul _ _
  mul_smul _ _ _ := ext fun _ => mul_smul _ _ _
  smul_zero _ := ext fun _ => smul_zero _
  smul_add _ _ _ := ext fun _ => smul_add _ _ _
  add_smul _ _ _ := ext fun _ => add_smul _ _ _
  zero_smul _ := ext fun _ => zero_smul _ _

@[simp] lemma toCLM_zero [CompleteSpace E] [CompleteSpace F] :
    (0 : Adjointable B E F).toCLM = 0 := ContinuousLinearMap.ext fun x => by simp [toCLM_apply]

@[simp] lemma toCLM_add [CompleteSpace E] [CompleteSpace F] (S T : Adjointable B E F) :
    (S + T).toCLM = S.toCLM + T.toCLM := ContinuousLinearMap.ext fun x => by simp [toCLM_apply]

@[simp] lemma toCLM_neg [CompleteSpace E] [CompleteSpace F] (T : Adjointable B E F) :
    (-T).toCLM = -T.toCLM := ContinuousLinearMap.ext fun x => by simp [toCLM_apply]

@[simp] lemma toCLM_sub [CompleteSpace E] [CompleteSpace F] (S T : Adjointable B E F) :
    (S - T).toCLM = S.toCLM - T.toCLM := ContinuousLinearMap.ext fun x => by simp [toCLM_apply]

@[simp] lemma toCLM_smul [CompleteSpace E] [CompleteSpace F] (c : ℂ) (T : Adjointable B E F) :
    (c • T).toCLM = c • T.toCLM := ContinuousLinearMap.ext fun x => by simp [toCLM_apply]

@[simp] lemma toCLM_comp [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]
    (S : Adjointable B F G) (T : Adjointable B E F) :
    (S.comp T).toCLM = S.toCLM.comp T.toCLM :=
  ContinuousLinearMap.ext fun x => by simp [toCLM_apply]

@[simp] lemma toCLM_id [CompleteSpace E] :
    (Adjointable.id B E).toCLM = ContinuousLinearMap.id ℂ E :=
  ContinuousLinearMap.ext fun x => by simp [toCLM_apply]

section Normed

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]

noncomputable instance : NormedAddCommGroup (Adjointable B E F) :=
  NormedAddCommGroup.induced (Adjointable B E F) (E →L[ℂ] F)
    (AddMonoidHom.mk' toCLM toCLM_add) toCLM_injective

lemma norm_def (T : Adjointable B E F) : ‖T‖ = ‖T.toCLM‖ := rfl

lemma opNorm_apply_le (T : Adjointable B E F) (x : E) : ‖T x‖ ≤ ‖T‖ * ‖x‖ := by
  simpa [norm_def, toCLM_apply] using T.toCLM.le_opNorm x

lemma norm_le_iff {T : Adjointable B E F} {c : ℝ} (hc : 0 ≤ c) :
    ‖T‖ ≤ c ↔ ∀ x : E, ‖T x‖ ≤ c * ‖x‖ := by
  simpa [norm_def, toCLM_apply] using ContinuousLinearMap.opNorm_le_iff hc (f := T.toCLM)

lemma norm_comp_le (S : Adjointable B F G) (T : Adjointable B E F) :
    ‖S.comp T‖ ≤ ‖S‖ * ‖T‖ := by
  simpa [norm_def, toCLM_comp] using ContinuousLinearMap.opNorm_comp_le S.toCLM T.toCLM

lemma norm_sq_le_norm_adj_comp_self (T : Adjointable B E F) :
    ‖T‖ ^ 2 ≤ ‖T.adj.comp T‖ := by
  have h : ‖T‖ ≤ √‖T.adj.comp T‖ := (norm_le_iff (Real.sqrt_nonneg _)).mpr fun x => by
    have hsq : ‖T x‖ ^ 2 ≤ ‖T.adj.comp T‖ * ‖x‖ ^ 2 := by
      calc ‖T x‖ ^ 2 = ‖innerR B (T x) (T x)‖ := norm_sq_eq_norm_innerR_self _
        _ = ‖innerR B x (T.adj (T x))‖ := by rw [T.inner_map_left]; rfl
        _ ≤ ‖x‖ * ‖T.adj (T x)‖ := norm_innerR_le _ _
        _ ≤ ‖x‖ * (‖T.adj.comp T‖ * ‖x‖) := by gcongr; exact opNorm_apply_le (T.adj.comp T) x
        _ = ‖T.adj.comp T‖ * ‖x‖ ^ 2 := by ring
    have hrhs : √‖T.adj.comp T‖ * ‖x‖ = √(‖T.adj.comp T‖ * ‖x‖ ^ 2) := by
      calc √‖T.adj.comp T‖ * ‖x‖
          = √‖T.adj.comp T‖ * √(‖x‖ ^ 2) := by rw [Real.sqrt_sq (norm_nonneg x)]
        _ = √(‖T.adj.comp T‖ * ‖x‖ ^ 2) := (Real.sqrt_mul (norm_nonneg (T.adj.comp T)) _).symm
    rw [hrhs, ← Real.sqrt_sq (norm_nonneg (T x))]
    exact Real.sqrt_le_sqrt hsq
  calc ‖T‖ ^ 2 ≤ (√‖T.adj.comp T‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg T) h 2
    _ = ‖T.adj.comp T‖ := Real.sq_sqrt (norm_nonneg (T.adj.comp T))

lemma norm_adj_le (T : Adjointable B E F) : ‖T.adj‖ ≤ ‖T‖ := by
  by_cases h0 : ‖T.adj‖ = 0
  · rw [h0]; exact norm_nonneg T
  · have hpos : 0 < ‖T.adj‖ := lt_of_le_of_ne (norm_nonneg T.adj) (Ne.symm h0)
    have hsq : ‖T.adj‖ ^ 2 ≤ ‖T‖ * ‖T.adj‖ := by
      calc ‖T.adj‖ ^ 2 ≤ ‖T.adj.adj.comp T.adj‖ := norm_sq_le_norm_adj_comp_self T.adj
        _ = ‖T.comp T.adj‖ := by rw [adj_adj]
        _ ≤ ‖T‖ * ‖T.adj‖ := norm_comp_le T T.adj
    nlinarith

@[simp] lemma norm_adj (T : Adjointable B E F) : ‖T.adj‖ = ‖T‖ :=
  le_antisymm (norm_adj_le T) (by simpa [adj_adj] using norm_adj_le T.adj)

/-- The C*-identity for adjointable operators: `‖T* T‖ = ‖T‖ * ‖T‖`. -/
@[simp] theorem norm_adj_comp_self (T : Adjointable B E F) :
    ‖T.adj.comp T‖ = ‖T‖ * ‖T‖ := by
  refine le_antisymm ?_ ?_
  · calc ‖T.adj.comp T‖ ≤ ‖T.adj‖ * ‖T‖ := norm_comp_le T.adj T
      _ = ‖T‖ * ‖T‖ := by rw [norm_adj]
  · simpa [sq] using norm_sq_le_norm_adj_comp_self T

noncomputable instance : NormedSpace ℂ (Adjointable B E F) :=
  { (inferInstance : Module ℂ (Adjointable B E F)) with
    norm_smul_le := fun c T => by simpa [norm_def, toCLM_smul] using norm_smul_le c T.toCLM }

instance : CompleteSpace (Adjointable B E F) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hu_clm : CauchySeq (fun n => (u n).toCLM) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn => by
      rw [dist_eq_norm]
      have := hN m hm n hn; rwa [dist_eq_norm, norm_def, toCLM_sub] at this⟩
  obtain ⟨T, hT⟩ := cauchySeq_tendsto_of_complete hu_clm
  have hu_adj : CauchySeq (fun n => (u n).adj.toCLM) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have hsub : ‖(u m).adj.toCLM - (u n).adj.toCLM‖ = ‖(u m).toCLM - (u n).toCLM‖ := by
      simpa [norm_def, toCLM_sub, adj_sub] using norm_adj (u m - u n)
    rw [dist_eq_norm, hsub]
    have := hN m hm n hn; rwa [dist_eq_norm, norm_def, toCLM_sub] at this
  obtain ⟨S, hS⟩ := cauchySeq_tendsto_of_complete hu_adj
  let A : Adjointable B E F :=
    { toFun := T
      adjointFun := S
      inner_map_left := fun x y => by
        have hTx : Filter.Tendsto (fun n => (u n) x) Filter.atTop (nhds (T x)) := by
          have := (ContinuousLinearMap.apply ℂ F x).continuous.continuousAt.tendsto.comp hT
          exact this.congr fun n => toCLM_apply (u n) x
        have hSy : Filter.Tendsto (fun n => (u n).adj y) Filter.atTop (nhds (S y)) := by
          have := (ContinuousLinearMap.apply ℂ E y).continuous.continuousAt.tendsto.comp hS
          exact this.congr fun n => toCLM_apply (u n).adj y
        have h1 : Filter.Tendsto (fun n => innerR B ((u n) x) y) Filter.atTop
            (nhds (innerR B (T x) y)) :=
          (continuous_innerR (B := B)).continuousAt.tendsto.comp (hTx.prodMk_nhds tendsto_const_nhds)
        have h2 : Filter.Tendsto (fun n => innerR B x ((u n).adj y)) Filter.atTop
            (nhds (innerR B x (S y))) :=
          (continuous_innerR (B := B)).continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hSy)
        simp_rw [(u _).inner_map_left] at h1
        exact tendsto_nhds_unique h1 (by simpa [adj_apply] using h2) }
  have hA : A.toCLM = T := ContinuousLinearMap.ext fun x => by simp [A, toCLM_apply]
  refine ⟨A, ?_⟩
  rw [Metric.tendsto_atTop] at hT ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hT ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm, norm_def, toCLM_sub, hA]; simpa [dist_eq_norm] using hN n hn

lemma norm_id_le_one : ‖Adjointable.id B E‖ ≤ 1 :=
  (norm_le_iff zero_le_one).mpr fun x => by simp

lemma continuous_comp :
    Continuous fun p : Adjointable B F G × Adjointable B E F => p.1.comp p.2 := by
  have hcont : Continuous (fun p : (F →L[ℂ] G) × (E →L[ℂ] F) => p.1.comp p.2) :=
    (ContinuousLinearMap.compL ℂ E F G).continuous₂
  have hisom_G : Isometry (toCLM (B := B) (E := E) (F := G)) :=
    Isometry.of_dist_eq fun S T => by simp [dist_eq_norm, norm_def, toCLM_sub]
  have hisom_FG : Isometry (toCLM (B := B) (E := F) (F := G)) :=
    Isometry.of_dist_eq fun S T => by simp [dist_eq_norm, norm_def, toCLM_sub]
  have hisom_EF : Isometry (toCLM (B := B) (E := E) (F := F)) :=
    Isometry.of_dist_eq fun S T => by simp [dist_eq_norm, norm_def, toCLM_sub]
  rw [hisom_G.isUniformInducing.isInducing.continuous_iff]
  change Continuous fun p : Adjointable B F G × Adjointable B E F => p.1.toCLM.comp p.2.toCLM
  exact hcont.comp (hisom_FG.continuous.prodMap hisom_EF.continuous)

lemma continuous_adj : Continuous (adj (B := B) (E := E) (F := F)) :=
  (Isometry.of_dist_eq fun S T => by
    simp [dist_eq_norm, ← adj_sub, norm_adj]).continuous

end Normed

section EndAlgebra

variable [CompleteSpace E]

instance : One (Adjointable B E E) := ⟨Adjointable.id B E⟩
instance : Mul (Adjointable B E E) := ⟨Adjointable.comp⟩
instance : Star (Adjointable B E E) := ⟨Adjointable.adj⟩

omit [CompleteSpace E] in
@[simp] lemma one_apply (x : E) : (1 : Adjointable B E E) x = x := rfl
omit [CompleteSpace E] in
@[simp] lemma mul_apply (S T : Adjointable B E E) (x : E) : (S * T) x = S (T x) := rfl
omit [CompleteSpace E] in
@[simp] lemma star_apply (T : Adjointable B E E) (x : E) : (star T) x = T.adj x := rfl
@[simp] lemma toCLM_one : (1 : Adjointable B E E).toCLM = 1 := toCLM_id
@[simp] lemma toCLM_mul (S T : Adjointable B E E) : (S * T).toCLM = S.toCLM * T.toCLM := toCLM_comp S T

instance : Ring (Adjointable B E E) :=
  { (inferInstance : AddCommGroup (Adjointable B E E)) with
    mul_assoc := fun _ _ _ => ext fun _ => rfl
    one_mul := fun _ => ext fun _ => rfl
    mul_one := fun _ => ext fun _ => rfl
    left_distrib := fun _ _ _ => ext fun _ => map_add _ _ _
    right_distrib := fun _ _ _ => ext fun _ => rfl
    zero_mul := fun _ => ext fun _ => rfl
    mul_zero := fun _ => ext fun _ => map_zero _ }

instance : Algebra ℂ (Adjointable B E E) where
  algebraMap :=
    { toFun := fun c => c • (1 : Adjointable B E E)
      map_one' := one_smul _ _
      map_mul' := fun c d => ext fun x => by
        change (c * d) • x = c • (d • x)
        exact mul_smul c d x
      map_zero' := zero_smul _ _
      map_add' := fun c d => add_smul c d _ }
  commutes' c T := ext fun x => by
    change c • T x = T (c • x)
    exact (T.map_smul c x).symm
  smul_def' c T := ext fun x => rfl

instance : StarRing (Adjointable B E E) where
  star_involutive := adj_adj
  star_mul := adj_comp
  star_add := adj_add

instance : StarModule ℂ (Adjointable B E E) where
  star_smul := adj_smul

noncomputable instance : NormedRing (Adjointable B E E) where
  norm_mul_le := norm_comp_le
  dist_eq := fun x y => by rw [dist_eq_norm, ← norm_neg]; congr 1; abel

noncomputable instance : NormedAlgebra ℂ (Adjointable B E E) :=
  { (inferInstance : Algebra ℂ (Adjointable B E E)) with
    norm_smul_le := norm_smul_le }

noncomputable instance : CStarRing (Adjointable B E E) where
  norm_mul_self_le T := (norm_adj_comp_self T).symm.le

/-- `Adjointable B E E` (`ℒ_B(E)`) is a unital C*-algebra (Lance Ch. 1). -/
noncomputable instance : CStarAlgebra (Adjointable B E E) where

/-- Spectral partial order on `Adjointable B E E`. -/
noncomputable instance : PartialOrder (Adjointable B E E) := CStarAlgebra.spectralOrder _

instance : StarOrderedRing (Adjointable B E E) := CStarAlgebra.spectralOrderedRing _



/-- Every positive operator `T ∈ ℒ_B(E)` satisfies `0 ≤ ⟨x, T x⟩_B` for all `x : E`. -/
lemma innerR_nonneg_of_nonneg {T : Adjointable B E E} (hT : 0 ≤ T) (x : E) :
    0 ≤ innerR B x (T x) := by
  obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hT
  have heq : innerR B x ((star S * S) x) = innerR B (S x) (S x) := by
    change innerR B x (S.adj.toFun (S x)) = innerR B (S x) (S x)
    exact S.adj.inner_map_right x (S x)
  rw [heq]
  exact innerR_self_nonneg (S x)

end EndAlgebra

end Adjointable

end Adjointable

/-! ### Unitary equivalences of right Hilbert C*-modules -/

/-- A unitary isomorphism `E ≃_u F` between right Hilbert `B`-modules. -/
structure AdjointableEquiv (B : Type*) [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F] where
  toAdjointable : Adjointable B E F
  adj_comp_self : toAdjointable.adj.comp toAdjointable = Adjointable.id B E
  self_comp_adj : toAdjointable.comp toAdjointable.adj = Adjointable.id B F

namespace AdjointableEquiv

variable {B E F G : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
variable [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F]
variable [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Bᵐᵒᵖ G] [CStarModule Bᵐᵒᵖ G]

instance : CoeFun (AdjointableEquiv B E F) fun _ => E → F := ⟨fun U => U.toAdjointable⟩

def refl (B E : Type*) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] :
    AdjointableEquiv B E E :=
  ⟨Adjointable.id B E, rfl, rfl⟩

def symm (U : AdjointableEquiv B E F) : AdjointableEquiv B F E :=
  ⟨U.toAdjointable.adj, U.self_comp_adj, U.adj_comp_self⟩

def trans (U : AdjointableEquiv B E F) (V : AdjointableEquiv B F G) :
    AdjointableEquiv B E G where
  toAdjointable := V.toAdjointable.comp U.toAdjointable
  adj_comp_self := Adjointable.ext fun x => by
    change U.toAdjointable.adj (V.toAdjointable.adj (V.toAdjointable (U.toAdjointable x))) = x
    have hV := congrArg (fun T : Adjointable B F F => T (U.toAdjointable x)) V.adj_comp_self
    have hU := congrArg (fun T : Adjointable B E E => T x) U.adj_comp_self
    simpa [Adjointable.comp_apply] using (congrArg U.toAdjointable.adj hV).trans hU
  self_comp_adj := Adjointable.ext fun z => by
    change V.toAdjointable (U.toAdjointable (U.toAdjointable.adj (V.toAdjointable.adj z))) = z
    have hU := congrArg (fun T : Adjointable B F F => T (V.toAdjointable.adj z)) U.self_comp_adj
    have hV := congrArg (fun T : Adjointable B G G => T z) V.self_comp_adj
    simpa [Adjointable.comp_apply] using (congrArg V.toAdjointable hU).trans hV

lemma inner_map_map (U : AdjointableEquiv B E F) (x y : E) :
    innerR B (U x) (U y) = innerR B x y := by
  rw [U.toAdjointable.inner_map_left]
  have h := congrArg (fun T : Adjointable B E E => T y) U.adj_comp_self
  simpa [Adjointable.comp_apply] using congrArg (innerR B x) h

lemma norm_map (U : AdjointableEquiv B E F) (x : E) : ‖U x‖ = ‖x‖ := by
  conv_lhs => rw [norm_eq_sqrt_norm_innerR_self (B := B)]
  conv_rhs => rw [norm_eq_sqrt_norm_innerR_self (B := B)]
  rw [U.inner_map_map]

lemma left_inv (U : AdjointableEquiv B E F) (x : E) : U.symm (U x) = x :=
  congrArg (fun T : Adjointable B E E => T x) U.adj_comp_self

lemma right_inv (U : AdjointableEquiv B E F) (y : F) : U (U.symm y) = y :=
  congrArg (fun T : Adjointable B F F => T y) U.self_comp_adj

/-- Conjugation by a unitary equivalence as a unital `⋆`-algebra isomorphism `ℒ_B(E) ≃⋆ₐ[ℂ] ℒ_B(F)`. -/
def conjStarAlgEquiv [CompleteSpace E] [CompleteSpace F] (U : AdjointableEquiv B E F) :
    Adjointable B E E ≃⋆ₐ[ℂ] Adjointable B F F where
  toFun T := (U.toAdjointable.comp T).comp U.toAdjointable.adj
  invFun S := (U.toAdjointable.adj.comp S).comp U.toAdjointable
  left_inv T := Adjointable.ext fun x => by
    change U.symm (U (T (U.symm (U x)))) = T x
    simp [U.left_inv]
  right_inv S := Adjointable.ext fun y => by
    change U (U.symm (S (U (U.symm y)))) = S y
    simp [U.right_inv]
  map_mul' S T := Adjointable.ext fun y => by
    change U (S (T (U.symm y))) = U (S (U.symm (U (T (U.symm y)))))
    rw [U.left_inv]
  map_add' S T := Adjointable.ext fun y => by simp
  map_smul' c T := Adjointable.ext fun y => by simp
  map_star' T := Adjointable.ext fun y => rfl

end AdjointableEquiv

/-! ### Direct sum helper `WithCStarModule (Bᵐᵒᵖ) (E × F)` -/

section DirectSum

variable {B E₁ E₂ F₁ F₂ : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
variable [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Bᵐᵒᵖ E₁] [CStarModule Bᵐᵒᵖ E₁]
variable [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul Bᵐᵒᵖ E₂] [CStarModule Bᵐᵒᵖ E₂]
variable [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [SMul Bᵐᵒᵖ F₁] [CStarModule Bᵐᵒᵖ F₁]
variable [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [SMul Bᵐᵒᵖ F₂] [CStarModule Bᵐᵒᵖ F₂]

/-- Direct sum of Hilbert C*-modules, reusing Mathlib's `WithCStarModule`. -/
abbrev DirectSumMod (B : Type*) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (E₁ E₂ : Type*) := WithCStarModule (Bᵐᵒᵖ) (E₁ × E₂)

/-- Construct an adjointable operator from a 2×2 block matrix on `DirectSumMod B E₁ E₂ → DirectSumMod B F₁ F₂`. -/
def blockOp (a : Adjointable B E₁ F₁) (b : Adjointable B E₂ F₁)
    (c : Adjointable B E₁ F₂) (d : Adjointable B E₂ F₂) :
    Adjointable B (DirectSumMod B E₁ E₂) (DirectSumMod B F₁ F₂) where
  toFun p := (WithCStarModule.equiv Bᵐᵒᵖ (F₁ × F₂)).symm (a p.fst + b p.snd, c p.fst + d p.snd)
  adjointFun q := (WithCStarModule.equiv Bᵐᵒᵖ (E₁ × E₂)).symm
    (a.adj q.fst + c.adj q.snd, b.adj q.fst + d.adj q.snd)
  inner_map_left p q := by
    simp only [innerR, WithCStarModule.prod_inner, WithCStarModule.equiv_symm_fst,
      WithCStarModule.equiv_symm_snd, MulOpposite.unop_add]
    simp only [innerR_add_left, innerR_add_right, a.inner_map_left, b.inner_map_left,
      c.inner_map_left, d.inner_map_left, Adjointable.adj_apply]
    abel

/-- Block-diagonal direct sum `S ⊕ T` of adjointable operators. -/
def diagOp (S : Adjointable B E₁ F₁) (T : Adjointable B E₂ F₂) :
    Adjointable B (DirectSumMod B E₁ E₂) (DirectSumMod B F₁ F₂) :=
  blockOp S 0 0 T

/-- First-summand inclusion `E₁ → DirectSumMod B E₁ E₂`. -/
def inlOp (B E₁ E₂ : Type*) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Bᵐᵒᵖ E₁] [CStarModule Bᵐᵒᵖ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul Bᵐᵒᵖ E₂] [CStarModule Bᵐᵒᵖ E₂] :
    Adjointable B E₁ (DirectSumMod B E₁ E₂) where
  toFun x := (WithCStarModule.equiv Bᵐᵒᵖ (E₁ × E₂)).symm (x, 0)
  adjointFun p := p.fst
  inner_map_left x p := by simp [innerR, WithCStarModule.prod_inner]

/-- Second-summand inclusion `E₂ → DirectSumMod B E₁ E₂`. -/
def inrOp (B E₁ E₂ : Type*) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Bᵐᵒᵖ E₁] [CStarModule Bᵐᵒᵖ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul Bᵐᵒᵖ E₂] [CStarModule Bᵐᵒᵖ E₂] :
    Adjointable B E₂ (DirectSumMod B E₁ E₂) where
  toFun y := (WithCStarModule.equiv Bᵐᵒᵖ (E₁ × E₂)).symm (0, y)
  adjointFun p := p.snd
  inner_map_left y p := by simp [innerR, WithCStarModule.prod_inner]

lemma innerR_map_le_norm_sq_smul [CompleteSpace E₁] [CompleteSpace F₁]
    (T : Adjointable B E₁ F₁) (x : E₁) :
    innerR B (T x) (T x) ≤ ‖T‖ ^ 2 • innerR B x x := by
  let S : Adjointable B (DirectSumMod B E₁ F₁) (DirectSumMod B E₁ F₁) := blockOp 0 0 T 0
  have hS_norm : ‖S‖ = ‖T‖ := by
    refine le_antisymm ?_ ?_
    · refine (Adjointable.norm_le_iff (norm_nonneg T)).mpr fun p => ?_
      have hsq : ‖S p‖ ^ 2 ≤ (‖T‖ * ‖p‖) ^ 2 := by
        rw [norm_sq_eq_norm_innerR_self (B := B)]
        have hp_le : ‖p.fst‖ ≤ ‖p‖ :=
          (le_max_left _ _).trans (WithCStarModule.max_le_prod_norm p)
        calc ‖innerR B (S p) (S p)‖
            = ‖innerR B (T p.fst) (T p.fst)‖ := by
                simp [S, blockOp, innerR, WithCStarModule.prod_inner]
          _ = ‖T p.fst‖ ^ 2 := (norm_sq_eq_norm_innerR_self _).symm
          _ ≤ (‖T‖ * ‖p.fst‖) ^ 2 := by gcongr; exact Adjointable.opNorm_apply_le T p.fst
          _ ≤ (‖T‖ * ‖p‖) ^ 2 := by gcongr
      nlinarith [norm_nonneg (S p), mul_nonneg (norm_nonneg T) (norm_nonneg p)]
    · refine (Adjointable.norm_le_iff (norm_nonneg S)).mpr fun y => ?_
      have h1 := Adjointable.opNorm_apply_le S (inlOp B E₁ F₁ y)
      have hn1 : ‖S (inlOp B E₁ F₁ y)‖ = ‖T y‖ := by
        conv_lhs => rw [norm_eq_sqrt_norm_innerR_self (B := B)]
        conv_rhs => rw [norm_eq_sqrt_norm_innerR_self (B := B)]
        simp [S, blockOp, inlOp, innerR, WithCStarModule.prod_inner]
      have hn2 : ‖inlOp B E₁ F₁ y‖ = ‖y‖ := by
        conv_lhs => rw [norm_eq_sqrt_norm_innerR_self (B := B)]
        conv_rhs => rw [norm_eq_sqrt_norm_innerR_self (B := B)]
        simp [inlOp, innerR, WithCStarModule.prod_inner]
      rwa [hn1, hn2] at h1
  have hS_le : star S * S ≤ ((‖S‖ ^ 2 : ℝ) : ℂ) •
      (1 : Adjointable B (DirectSumMod B E₁ F₁) (DirectSumMod B E₁ F₁)) := by
    by_cases h0 : ‖S‖ = 0
    · have hS0 : S = 0 := norm_eq_zero.mp h0
      rw [hS0]; simp
    · have hpos : 0 < ‖S‖ := lt_of_le_of_ne (norm_nonneg S) (Ne.symm h0)
      let S' : Adjointable B (DirectSumMod B E₁ F₁) (DirectSumMod B E₁ F₁) := ((‖S‖⁻¹ : ℝ) : ℂ) • S
      have hS'_norm : ‖S'‖ ≤ 1 := le_of_eq <| by
        calc ‖S'‖ = ‖((‖S‖⁻¹ : ℝ) : ℂ)‖ * ‖S‖ := norm_smul _ _
          _ = ‖S‖⁻¹ * ‖S‖ := by rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
          _ = 1 := inv_mul_cancel₀ h0
      have hA_norm : ‖star S' * S'‖ ≤ 1 := by
        rw [CStarRing.norm_star_mul_self]
        nlinarith [norm_nonneg S']
      have hA_le : star S' * S' ≤ 1 :=
        (CStarAlgebra.norm_le_one_iff_of_nonneg (star S' * S') (star_mul_self_nonneg S')).mp hA_norm
      have hpos_sub : 0 ≤ (1 : Adjointable B (DirectSumMod B E₁ F₁) (DirectSumMod B E₁ F₁)) - star S' * S' :=
        sub_nonneg.mpr hA_le
      have hscaled : 0 ≤ ((‖S‖ ^ 2 : ℝ) : ℂ) •
          ((1 : Adjointable B (DirectSumMod B E₁ F₁) (DirectSumMod B E₁ F₁)) - star S' * S') := by
        obtain ⟨W, hW⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hpos_sub
        rw [hW]
        have heq : ((‖S‖ ^ 2 : ℝ) : ℂ) • (star W * W) = star ((‖S‖ : ℂ) • W) * ((‖S‖ : ℂ) • W) := by
          rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_smul_comm, ← Complex.ofReal_mul, ← sq]
        rw [heq]; exact star_mul_self_nonneg _
      have heq : ((‖S‖ ^ 2 : ℝ) : ℂ) •
            ((1 : Adjointable B (DirectSumMod B E₁ F₁) (DirectSumMod B E₁ F₁)) - star S' * S') =
          ((‖S‖ ^ 2 : ℝ) : ℂ) • (1 : Adjointable B (DirectSumMod B E₁ F₁) (DirectSumMod B E₁ F₁)) - star S * S := by
        apply Adjointable.ext; intro z
        change ((‖S‖ ^ 2 : ℝ) : ℂ) • (z - star S' (S' z)) = ((‖S‖ ^ 2 : ℝ) : ℂ) • z - star S (S z)
        have hSS : star S' (S' z) = (((‖S‖ ^ 2)⁻¹ : ℝ) : ℂ) • star S (S z) := by
          change ((star ((‖S‖⁻¹ : ℝ) : ℂ) • star S) (((‖S‖⁻¹ : ℝ) : ℂ) • S z)) = _
          rw [Adjointable.smul_apply, (star S).map_smul, smul_smul]
          congr 1; push_cast; simp [sq]
        rw [smul_sub, hSS, smul_smul,
          show ((‖S‖ ^ 2 : ℝ) : ℂ) * (((‖S‖ ^ 2)⁻¹ : ℝ) : ℂ) = 1 by push_cast; field_simp [h0],
          one_smul]
      rw [heq] at hscaled
      exact sub_nonneg.mp hscaled
  have hpos : 0 ≤ ((‖S‖ ^ 2 : ℝ) : ℂ) • (1 : Adjointable B (DirectSumMod B E₁ F₁) (DirectSumMod B E₁ F₁)) -
      star S * S := sub_nonneg.mpr hS_le
  have h := Adjointable.innerR_nonneg_of_nonneg hpos (inlOp B E₁ F₁ x)
  rw [hS_norm] at h
  let D : Adjointable B (DirectSumMod B E₁ F₁) (DirectSumMod B E₁ F₁) :=
    ((‖T‖ ^ 2 : ℝ) : ℂ) • (1 : Adjointable B (DirectSumMod B E₁ F₁) (DirectSumMod B E₁ F₁)) - star S * S
  have heq : innerR B (inlOp B E₁ F₁ x) (D (inlOp B E₁ F₁ x)) =
      ‖T‖ ^ 2 • innerR B x x - innerR B (T x) (T x) := by
    have hD : D (inlOp B E₁ F₁ x) =
        ((‖T‖ ^ 2 : ℝ) : ℂ) • inlOp B E₁ F₁ x - S.adj (S (inlOp B E₁ F₁ x)) := rfl
    have hSS : innerR B (inlOp B E₁ F₁ x) (S.adj (S (inlOp B E₁ F₁ x))) =
        innerR B (S (inlOp B E₁ F₁ x)) (S (inlOp B E₁ F₁ x)) :=
      (S.inner_map_left (inlOp B E₁ F₁ x) (S (inlOp B E₁ F₁ x))).symm
    rw [hD, innerR_sub_right, innerR_smul_right, hSS, Complex.coe_smul]
    simp [S, blockOp, inlOp, innerR, WithCStarModule.prod_inner]
  rw [heq] at h
  exact sub_nonneg.mp h

end DirectSum

/-! ### Standard finite and countably generated Hilbert `B`-modules -/

section StandardModules

variable (B : Type*) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- The standard finite right Hilbert `B`-module `Bⁿ`. -/
abbrev StdFinite (n : ℕ) (B : Type*) [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] := WithCStarModule (Bᵐᵒᵖ) (Fin n → Bᵐᵒᵖ)

/-- Helper: Cauchy–Schwarz for finite sums of elements in a C*-algebra. -/
lemma norm_sum_star_mul_le {ι : Type*} (s : Finset ι) (f g : ι → B) :
    ‖∑ i ∈ s, star (f i) * g i‖ ≤
      √‖∑ i ∈ s, star (f i) * f i‖ * √‖∑ i ∈ s, star (g i) * g i‖ := by
  let x : StdFinite s.card B :=
    (WithCStarModule.equiv Bᵐᵒᵖ (Fin s.card → Bᵐᵒᵖ)).symm fun i =>
      MulOpposite.op (f (s.equivFin.symm i))
  let y : StdFinite s.card B :=
    (WithCStarModule.equiv Bᵐᵒᵖ (Fin s.card → Bᵐᵒᵖ)).symm fun i =>
      MulOpposite.op (g (s.equivFin.symm i))
  have h := norm_innerR_le (B := B) x y
  have hgen : ∀ u v : ι → B,
      innerR B ((WithCStarModule.equiv Bᵐᵒᵖ (Fin s.card → Bᵐᵒᵖ)).symm fun i =>
          MulOpposite.op (u (s.equivFin.symm i)))
        ((WithCStarModule.equiv Bᵐᵒᵖ (Fin s.card → Bᵐᵒᵖ)).symm fun i =>
          MulOpposite.op (v (s.equivFin.symm i))) = ∑ i ∈ s, star (u i) * v i := fun u v => by
    rw [show innerR B
        ((WithCStarModule.equiv Bᵐᵒᵖ (Fin s.card → Bᵐᵒᵖ)).symm
          fun i => MulOpposite.op (u (s.equivFin.symm i)))
        ((WithCStarModule.equiv Bᵐᵒᵖ (Fin s.card → Bᵐᵒᵖ)).symm
          fun i => MulOpposite.op (v (s.equivFin.symm i))) =
        ∑ i : Fin s.card, star (u (s.equivFin.symm i)) * v (s.equivFin.symm i) by
      simp [innerR, WithCStarModule.pi_inner, WithCStarModule.inner_def, Finset.unop_sum]]
    rw [s.equivFin.symm.sum_comp (fun i : s => star (u i.1) * v i.1)]
    exact Finset.sum_attach s (fun i => star (u i) * v i)
  have hxy : innerR B x y = ∑ i ∈ s, star (f i) * g i := hgen f g
  have hxx : innerR B x x = ∑ i ∈ s, star (f i) * f i := hgen f f
  have hyy : innerR B y y = ∑ i ∈ s, star (g i) * g i := hgen g g
  rw [hxy] at h
  rw [norm_eq_sqrt_norm_innerR_self (B := B) x, norm_eq_sqrt_norm_innerR_self (B := B) y,
    hxx, hyy] at h
  exact h

/-- Triangle inequality for finite sums `∑ i ∈ s, f i^* f i`. -/
lemma sqrt_norm_sum_star_add_le {ι : Type*} (s : Finset ι) (f g : ι → B) :
    √‖∑ i ∈ s, star (f i + g i) * (f i + g i)‖ ≤
      √‖∑ i ∈ s, star (f i) * f i‖ + √‖∑ i ∈ s, star (g i) * g i‖ := by
  let x : StdFinite s.card B :=
    (WithCStarModule.equiv Bᵐᵒᵖ (Fin s.card → Bᵐᵒᵖ)).symm fun i =>
      MulOpposite.op (f (s.equivFin.symm i))
  let y : StdFinite s.card B :=
    (WithCStarModule.equiv Bᵐᵒᵖ (Fin s.card → Bᵐᵒᵖ)).symm fun i =>
      MulOpposite.op (g (s.equivFin.symm i))
  have h := norm_add_le x y
  have hnorm : ∀ u : ι → B,
      ‖(WithCStarModule.equiv Bᵐᵒᵖ (Fin s.card → Bᵐᵒᵖ)).symm (fun i =>
        MulOpposite.op (u (s.equivFin.symm i)))‖ = √‖∑ i ∈ s, star (u i) * u i‖ := fun u => by
    rw [norm_eq_sqrt_norm_innerR_self (B := B)]
    congr 2
    rw [show innerR B
        ((WithCStarModule.equiv Bᵐᵒᵖ (Fin s.card → Bᵐᵒᵖ)).symm
          fun i => MulOpposite.op (u (s.equivFin.symm i)))
        ((WithCStarModule.equiv Bᵐᵒᵖ (Fin s.card → Bᵐᵒᵖ)).symm
          fun i => MulOpposite.op (u (s.equivFin.symm i))) =
        ∑ i : Fin s.card, star (u (s.equivFin.symm i)) * u (s.equivFin.symm i) by
      simp [innerR, WithCStarModule.pi_inner, WithCStarModule.inner_def, Finset.unop_sum]]
    rw [s.equivFin.symm.sum_comp (fun i : s => star (u i.1) * u i.1)]
    exact Finset.sum_attach s (fun i => star (u i) * u i)
  have hsum : x + y = (WithCStarModule.equiv Bᵐᵒᵖ (Fin s.card → Bᵐᵒᵖ)).symm
      (fun i => MulOpposite.op (f (s.equivFin.symm i) + g (s.equivFin.symm i))) := by
    ext i; simp [x, y]
  rw [hsum, hnorm (fun i => f i + g i), hnorm f, hnorm g] at h
  exact h

/-- The standard right Hilbert `B`-module (countably generated when `B` is σ-unital)
`ℋ_B = ℓ²(ℕ, B) = { f : ℕ → B | Summable (fun n => star (f n) * f n) }` (Lance Ch. 1). -/
structure StdHilbert where
  seq : ℕ → B
  summable_inner : Summable fun n => star (seq n) * seq n

namespace StdHilbert

variable {B}

omit [PartialOrder B] [StarOrderedRing B] in
@[ext]
lemma ext {x y : StdHilbert B} (h : ∀ n, x.seq n = y.seq n) : x = y := by
  cases x; cases y; congr; exact funext h

lemma summable_inner_pair (x y : StdHilbert B) :
    Summable fun n => star (x.seq n) * y.seq n := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  obtain ⟨s₁, hs₁⟩ := (summable_iff_vanishing_norm.mp x.summable_inner) ε hε
  obtain ⟨s₂, hs₂⟩ := (summable_iff_vanishing_norm.mp y.summable_inner) ε hε
  classical
  refine ⟨s₁ ∪ s₂, fun t ht => ?_⟩
  have h1 : ‖∑ n ∈ t, star (x.seq n) * x.seq n‖ < ε :=
    hs₁ t (Disjoint.mono_right Finset.subset_union_left ht)
  have h2 : ‖∑ n ∈ t, star (y.seq n) * y.seq n‖ < ε :=
    hs₂ t (Disjoint.mono_right Finset.subset_union_right ht)
  calc ‖∑ n ∈ t, star (x.seq n) * y.seq n‖
      ≤ √‖∑ n ∈ t, star (x.seq n) * x.seq n‖ * √‖∑ n ∈ t, star (y.seq n) * y.seq n‖ :=
        norm_sum_star_mul_le B t x.seq y.seq
    _ < √ε * √ε :=
        mul_lt_mul'' (Real.sqrt_lt_sqrt (norm_nonneg _) h1)
          (Real.sqrt_lt_sqrt (norm_nonneg _) h2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = ε := Real.mul_self_sqrt hε.le

lemma summable_inner_add (x y : StdHilbert B) :
    Summable fun n => star (x.seq n + y.seq n) * (x.seq n + y.seq n) := by
  refine (((x.summable_inner.add (summable_inner_pair x y)).add
    ((summable_inner_pair y x).add y.summable_inner))).congr fun n => ?_
  simp only [star_add, add_mul, mul_add]; abel

omit [PartialOrder B] [StarOrderedRing B] in
lemma summable_inner_neg (x : StdHilbert B) :
    Summable fun n => star (-x.seq n) * (-x.seq n) := by
  simpa using x.summable_inner

omit [PartialOrder B] [StarOrderedRing B] in
lemma summable_inner_smul (c : ℂ) (x : StdHilbert B) :
    Summable fun n => star (c • x.seq n) * (c • x.seq n) := by
  refine (x.summable_inner.const_smul (star c * c)).congr fun n => ?_
  simp [star_smul, smul_mul_smul_comm]

omit [PartialOrder B] [StarOrderedRing B] in
lemma summable_inner_rsmul (x : StdHilbert B) (b : B) :
    Summable fun n => star (x.seq n * b) * (x.seq n * b) := by
  refine ((x.summable_inner.mul_left (star b)).mul_right b).congr fun n => ?_
  simp [star_mul, mul_assoc]

instance : Zero (StdHilbert B) := ⟨⟨0, by simp [summable_zero]⟩⟩
instance : Add (StdHilbert B) := ⟨fun x y => ⟨x.seq + y.seq, summable_inner_add x y⟩⟩
instance : Neg (StdHilbert B) := ⟨fun x => ⟨-x.seq, summable_inner_neg x⟩⟩
instance : Sub (StdHilbert B) := ⟨fun x y => ⟨x.seq - y.seq,
  (summable_inner_add x (-y)).congr fun n => by
    change star (x.seq n + -y.seq n) * (x.seq n + -y.seq n) =
      star (x.seq n - y.seq n) * (x.seq n - y.seq n)
    simp [sub_eq_add_neg]⟩⟩
instance : SMul ℂ (StdHilbert B) := ⟨fun c x => ⟨c • x.seq, summable_inner_smul c x⟩⟩
instance : SMul Bᵐᵒᵖ (StdHilbert B) :=
  ⟨fun b x => ⟨fun n => x.seq n * b.unop, summable_inner_rsmul x b.unop⟩⟩

omit [PartialOrder B] [StarOrderedRing B] in
@[simp] lemma zero_seq (n : ℕ) : (0 : StdHilbert B).seq n = 0 := rfl
@[simp] lemma add_seq (x y : StdHilbert B) (n : ℕ) : (x + y).seq n = x.seq n + y.seq n := rfl
omit [PartialOrder B] [StarOrderedRing B] in
@[simp] lemma neg_seq (x : StdHilbert B) (n : ℕ) : (-x).seq n = -x.seq n := rfl
@[simp] lemma sub_seq (x y : StdHilbert B) (n : ℕ) : (x - y).seq n = x.seq n - y.seq n := rfl
omit [PartialOrder B] [StarOrderedRing B] in
@[simp] lemma smul_seq (c : ℂ) (x : StdHilbert B) (n : ℕ) : (c • x).seq n = c • x.seq n := rfl
omit [PartialOrder B] [StarOrderedRing B] in
@[simp] lemma rsmul_seq (x : StdHilbert B) (b : B) (n : ℕ) : (rsmul x b).seq n = x.seq n * b := rfl

instance : AddCommGroup (StdHilbert B) where
  add_assoc _ _ _ := ext fun _ => add_assoc _ _ _
  zero_add _ := ext fun _ => zero_add _
  add_zero _ := ext fun _ => add_zero _
  neg_add_cancel _ := ext fun _ => neg_add_cancel _
  add_comm _ _ := ext fun _ => add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ => sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℂ (StdHilbert B) where
  one_smul _ := ext fun _ => one_smul _ _
  mul_smul _ _ _ := ext fun _ => mul_smul _ _ _
  smul_zero _ := ext fun _ => smul_zero _
  smul_add _ _ _ := ext fun _ => smul_add _ _ _
  add_smul _ _ _ := ext fun _ => add_smul _ _ _
  zero_smul _ := ext fun _ => zero_smul _ _

noncomputable instance : Inner Bᵐᵒᵖ (StdHilbert B) where
  inner x y := MulOpposite.op (∑' n, star (x.seq n) * y.seq n)

noncomputable instance : Norm (StdHilbert B) := CStarModule.norm Bᵐᵒᵖ

omit [PartialOrder B] [StarOrderedRing B] in
lemma inner_eq (x y : StdHilbert B) :
    inner Bᵐᵒᵖ x y = MulOpposite.op (∑' n, star (x.seq n) * y.seq n) := rfl

noncomputable instance : CStarModule Bᵐᵒᵖ (StdHilbert B) where
  inner_add_right {x y z} := by
    apply MulOpposite.unop_injective
    change (∑' n, star (x.seq n) * (y.seq n + z.seq n)) =
      (∑' n, star (x.seq n) * y.seq n) + (∑' n, star (x.seq n) * z.seq n)
    simp_rw [mul_add]
    exact (summable_inner_pair x y).tsum_add (summable_inner_pair x z)
  inner_self_nonneg {x} := by
    change 0 ≤ ∑' n, star (x.seq n) * x.seq n
    have hcl : IsClosed {b : B | 0 ≤ b} := CStarAlgebra.isClosed_nonneg
    exact hcl.mem_of_tendsto x.summable_inner.hasSum.tendsto_sum_nat
      (Filter.Eventually.of_forall fun N =>
        Finset.sum_nonneg fun n _ => star_mul_self_nonneg (x.seq n))
  inner_self {x} := by
    constructor
    · intro h
      have h0 : ∑' n, star (x.seq n) * x.seq n = 0 := congrArg MulOpposite.unop h
      apply ext; intro k
      have hle : star (x.seq k) * x.seq k ≤ ∑' n, star (x.seq n) * x.seq n := by
        have hcl : IsClosed {b : B | star (x.seq k) * x.seq k ≤ b} := by
          have : {b : B | star (x.seq k) * x.seq k ≤ b} =
              (fun b => b - star (x.seq k) * x.seq k) ⁻¹' {b : B | 0 ≤ b} := by
            ext b; simp [sub_nonneg]
          rw [this]
          exact (CStarAlgebra.isClosed_nonneg).preimage (continuous_id.sub continuous_const)
        exact hcl.mem_of_tendsto x.summable_inner.hasSum.tendsto_sum_nat <|
          Filter.eventually_atTop.mpr ⟨k + 1, fun N hN =>
            Finset.single_le_sum (fun n _ => star_mul_self_nonneg (x.seq n))
              (Finset.mem_range.mpr (by omega))⟩
      rw [h0] at hle
      exact star_mul_self_eq_zero.mp (le_antisymm hle (star_mul_self_nonneg _))
    · intro h; subst h
      apply MulOpposite.unop_injective
      change ∑' n : ℕ, star (0 : B) * 0 = 0
      simp
  inner_op_smul_right {b x y} := by
    apply MulOpposite.unop_injective
    change (∑' n, star (x.seq n) * (y.seq n * b.unop)) =
      (∑' n, star (x.seq n) * y.seq n) * b.unop
    simp_rw [← mul_assoc]
    exact ((summable_inner_pair x y).hasSum.mul_right b.unop).tsum_eq
  inner_smul_right_complex {c x y} := by
    apply MulOpposite.unop_injective
    change (∑' n, star (x.seq n) * (c • y.seq n)) =
      c • (∑' n, star (x.seq n) * y.seq n)
    simp_rw [mul_smul_comm]
    exact ((summable_inner_pair x y).hasSum.const_smul c).tsum_eq
  star_inner x y := by
    apply MulOpposite.unop_injective
    change star (∑' n, star (x.seq n) * y.seq n) = ∑' n, star (y.seq n) * x.seq n
    have hs : HasSum (fun n => star (star (x.seq n) * y.seq n))
        (star (∑' n, star (x.seq n) * y.seq n)) :=
      (summable_inner_pair x y).hasSum.map (starAddEquiv : B ≃+ B) continuous_star
    have hfun : (fun n => star (star (x.seq n) * y.seq n)) =
        fun n => star (y.seq n) * x.seq n := funext fun n => by simp [star_mul]
    rw [hfun] at hs
    exact hs.tsum_eq.symm
  norm_eq_sqrt_norm_inner_self _ := rfl

noncomputable instance : NormedAddCommGroup (StdHilbert B) :=
  CStarModule.normedAddCommGroup Bᵐᵒᵖ

noncomputable instance : NormedSpace ℂ (StdHilbert B) :=
  NormedSpace.ofCore (CStarModule.normedSpaceCore Bᵐᵒᵖ)

lemma innerR_eq (x y : StdHilbert B) :
    innerR B x y = ∑' n, star (x.seq n) * y.seq n := rfl

lemma norm_seq_le_norm (x : StdHilbert B) (k : ℕ) : ‖x.seq k‖ ≤ ‖x‖ := by
  have hsq : ‖x.seq k‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    conv_rhs => rw [norm_sq_eq_norm_innerR_self (B := B) x, innerR_eq]
    have hle : star (x.seq k) * x.seq k ≤ ∑' n, star (x.seq n) * x.seq n := by
      have hcl : IsClosed {b : B | star (x.seq k) * x.seq k ≤ b} := by
        have : {b : B | star (x.seq k) * x.seq k ≤ b} =
            (fun b => b - star (x.seq k) * x.seq k) ⁻¹' {b : B | 0 ≤ b} := by
          ext b; simp [sub_nonneg]
        rw [this]
        exact (CStarAlgebra.isClosed_nonneg).preimage (continuous_id.sub continuous_const)
      exact hcl.mem_of_tendsto x.summable_inner.hasSum.tendsto_sum_nat <|
        Filter.eventually_atTop.mpr ⟨k + 1, fun N hN =>
          Finset.single_le_sum (fun n _ => star_mul_self_nonneg (x.seq n))
            (Finset.mem_range.mpr (by omega))⟩
    calc ‖x.seq k‖ ^ 2 = ‖star (x.seq k) * x.seq k‖ := by rw [CStarRing.norm_star_mul_self, sq]
      _ ≤ ‖∑' n, star (x.seq n) * x.seq n‖ :=
          CStarAlgebra.norm_le_norm_of_le_of_nonneg hle (star_mul_self_nonneg _)
  nlinarith [norm_nonneg (x.seq k), norm_nonneg x]

lemma norm_finset_sum_le (x : StdHilbert B) (s : Finset ℕ) :
    √‖∑ n ∈ s, star (x.seq n) * x.seq n‖ ≤ ‖x‖ := by
  conv_rhs => rw [norm_eq_sqrt_norm_innerR_self (B := B) x, innerR_eq]
  apply Real.sqrt_le_sqrt
  have hnn : 0 ≤ ∑ n ∈ s, star (x.seq n) * x.seq n :=
    Finset.sum_nonneg fun n _ => star_mul_self_nonneg (x.seq n)
  have hle : ∑ n ∈ s, star (x.seq n) * x.seq n ≤ ∑' n, star (x.seq n) * x.seq n := by
    have hcl : IsClosed {b : B | ∑ n ∈ s, star (x.seq n) * x.seq n ≤ b} := by
      have : {b : B | ∑ n ∈ s, star (x.seq n) * x.seq n ≤ b} =
          (fun b => b - ∑ n ∈ s, star (x.seq n) * x.seq n) ⁻¹' {b : B | 0 ≤ b} := by
        ext b; simp [sub_nonneg]
      rw [this]
      exact (CStarAlgebra.isClosed_nonneg).preimage (continuous_id.sub continuous_const)
    exact hcl.mem_of_tendsto x.summable_inner.hasSum.tendsto_sum_nat <|
      Filter.eventually_atTop.mpr ⟨(s.sup id) + 1, fun N hN =>
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun n hn => Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := id) hn) (by omega)))
          fun n _ _ => star_mul_self_nonneg (x.seq n)⟩
  exact CStarAlgebra.norm_le_norm_of_le_of_nonneg hle hnn

instance : CompleteSpace (StdHilbert B) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hcoord : ∀ n : ℕ, CauchySeq fun k => (u k).seq n := fun n => by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun k hk m hm => ?_⟩
    rw [dist_eq_norm]; exact (norm_seq_le_norm (u k - u m) n).trans_lt (by simpa [dist_eq_norm] using hN k hk m hm)
  choose g hg using fun n => cauchySeq_tendsto_of_complete (hcoord n)
  have htail_fin : ∀ (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ k ≥ N, ∀ s : Finset ℕ,
      √‖∑ n ∈ s, star ((u k).seq n - g n) * ((u k).seq n - g n)‖ ≤ ε := by
    intro ε hε
    rw [Metric.cauchySeq_iff] at hu
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun k hk s => ?_⟩
    have htend : Filter.Tendsto
        (fun m => √‖∑ n ∈ s, star ((u k).seq n - (u m).seq n) * ((u k).seq n - (u m).seq n)‖)
        Filter.atTop (nhds (√‖∑ n ∈ s, star ((u k).seq n - g n) * ((u k).seq n - g n)‖)) := by
      refine Real.continuous_sqrt.continuousAt.tendsto.comp <|
        continuous_norm.continuousAt.tendsto.comp ?_
      exact tendsto_finsetSum s fun n _ =>
        ((continuous_const.sub continuous_id).star.mul
          (continuous_const.sub continuous_id)).continuousAt.tendsto.comp (hg n)
    refine le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨N, fun m hm => ?_⟩)
    have hle := (norm_finset_sum_le (u k - u m) s).trans (by simpa [dist_eq_norm] using (hN k hk m hm).le); exact hle
  have hg_sum : Summable fun n => star (g n) * g n := by
    rw [summable_iff_vanishing_norm]
    intro ε hε
    have hε2 : 0 < √ε / 2 := by positivity
    obtain ⟨N, hN⟩ := htail_fin (√ε / 2) hε2
    obtain ⟨s₀, hs₀⟩ := (summable_iff_vanishing_norm.mp (u N).summable_inner) ((√ε / 2) ^ 2)
      (sq_pos_of_pos hε2)
    refine ⟨s₀, fun t ht => ?_⟩
    have h1 := hN N le_rfl t
    have h2 : √‖∑ n ∈ t, star ((u N).seq n) * (u N).seq n‖ < √ε / 2 := by
      have := hs₀ t ht
      rw [← Real.sqrt_sq hε2.le]
      exact Real.sqrt_lt_sqrt (norm_nonneg _) this
    have htri := sqrt_norm_sum_star_add_le B t (fun n => g n - (u N).seq n) (fun n => (u N).seq n)
    simp_rw [sub_add_cancel] at htri
    have hrev : (∑ n ∈ t, star (g n - (u N).seq n) * (g n - (u N).seq n)) =
        ∑ n ∈ t, star ((u N).seq n - g n) * ((u N).seq n - g n) :=
      Finset.sum_congr rfl fun n _ => by
        have : g n - (u N).seq n = -((u N).seq n - g n) := by abel
        rw [this, star_neg, neg_mul_neg]
    rw [hrev] at htri
    have hlt : √‖∑ n ∈ t, star (g n) * g n‖ < √ε := by linarith
    have hsq : (√‖∑ n ∈ t, star (g n) * g n‖) ^ 2 < (√ε) ^ 2 := by gcongr
    rwa [Real.sq_sqrt (norm_nonneg _), Real.sq_sqrt hε.le] at hsq
  let y : StdHilbert B := ⟨g, hg_sum⟩
  refine ⟨y, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := htail_fin (ε / 2) (by linarith)
  refine ⟨N, fun k hk => ?_⟩
  rw [dist_eq_norm, norm_eq_sqrt_norm_innerR_self (B := B), innerR_eq]
  have hle : √‖∑' n, star ((u k - y).seq n) * (u k - y).seq n‖ ≤ ε / 2 := by
    refine le_of_tendsto (Real.continuous_sqrt.continuousAt.tendsto.comp
      (continuous_norm.continuousAt.tendsto.comp (u k - y).summable_inner.hasSum.tendsto_sum_nat))
      (Filter.Eventually.of_forall fun M => hN k hk (Finset.range M))
  linarith

/-- Single-coordinate adjointable embedding `e_k : Bᵐᵒᵖ → ℋ_B`. -/
noncomputable def stdSingle (B : Type*) [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (k : ℕ) : Adjointable B Bᵐᵒᵖ (StdHilbert B) where
  toFun b := ⟨fun n => if n = k then b.unop else 0, by
    refine summable_of_ne_finset_zero (s := {k}) fun n hn => ?_
    simp only [Finset.mem_singleton] at hn; simp [hn]⟩
  adjointFun x := MulOpposite.op (x.seq k)
  inner_map_left b x := by
    rw [innerR_eq]
    rw [tsum_eq_single k (fun n hn => by simp [hn])]
    simp [innerR, WithCStarModule.inner_def]

lemma stdSingle_apply_seq (k : ℕ) (b : Bᵐᵒᵖ) (n : ℕ) :
    (stdSingle B k b).seq n = if n = k then b.unop else 0 := rfl

lemma stdSingle_adj_apply (k : ℕ) (x : StdHilbert B) :
    (stdSingle B k).adj x = MulOpposite.op (x.seq k) := rfl

/-- Orthogonal projection `P_n : ℋ_B → ℋ_B` onto the first `n` coordinates. -/
noncomputable def stdProj (B : Type*) [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (n : ℕ) : Adjointable B (StdHilbert B) (StdHilbert B) where
  toFun x := ⟨fun k => if k < n then x.seq k else 0,
    summable_of_ne_finset_zero (s := Finset.range n) fun k hk => by
      simp only [Finset.mem_range] at hk; simp [hk]⟩
  adjointFun x := ⟨fun k => if k < n then x.seq k else 0,
    summable_of_ne_finset_zero (s := Finset.range n) fun k hk => by
      simp only [Finset.mem_range] at hk; simp [hk]⟩
  inner_map_left x y := by
    rw [innerR_eq, innerR_eq]
    congr 1; funext k
    by_cases hk : k < n <;> simp [hk]

lemma stdProj_isStarProjection (n : ℕ) : IsStarProjection (stdProj B n) := by
  refine ⟨Adjointable.ext fun x => ext fun k => ?_, Adjointable.ext fun x => ext fun k => rfl⟩
  change (if k < n then (if k < n then x.seq k else 0) else 0) = if k < n then x.seq k else 0
  split_ifs <;> rfl

lemma norm_stdProj_le_one (n : ℕ) : ‖stdProj B n‖ ≤ 1 :=
  (Adjointable.norm_le_iff zero_le_one).mpr fun x => by
    rw [one_mul]
    conv_lhs => rw [norm_eq_sqrt_norm_innerR_self (B := B), innerR_eq]
    conv_rhs => rw [norm_eq_sqrt_norm_innerR_self (B := B), innerR_eq]
    apply Real.sqrt_le_sqrt
    have hle : ∑' k, star ((stdProj B n x).seq k) * (stdProj B n x).seq k ≤
        ∑' k, star (x.seq k) * x.seq k := by
      have hsub : Summable fun k => star (x.seq k) * x.seq k -
          star ((stdProj B n x).seq k) * (stdProj B n x).seq k :=
        x.summable_inner.sub (stdProj B n x).summable_inner
      have hnn : 0 ≤ ∑' k, (star (x.seq k) * x.seq k -
          star ((stdProj B n x).seq k) * (stdProj B n x).seq k) :=
        (CStarAlgebra.isClosed_nonneg).mem_of_tendsto hsub.hasSum.tendsto_sum_nat
          (Filter.Eventually.of_forall fun M => Finset.sum_nonneg fun k _ => by
            change 0 ≤ star (x.seq k) * x.seq k -
              star (if k < n then x.seq k else 0) * (if k < n then x.seq k else 0)
            by_cases hk : k < n
            · simp [hk]
            · simp [hk, star_mul_self_nonneg])
      rw [x.summable_inner.tsum_sub (stdProj B n x).summable_inner] at hnn
      exact sub_nonneg.mp hnn
    exact CStarAlgebra.norm_le_norm_of_le_of_nonneg hle (innerR_self_nonneg (B := B) (stdProj B n x))

lemma tendsto_stdProj_apply (x : StdHilbert B) :
    Filter.Tendsto (fun n => stdProj B n x) Filter.atTop (nhds x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  obtain ⟨s, hs⟩ := (summable_iff_vanishing_norm.mp x.summable_inner) ((ε / 2) ^ 2)
    (sq_pos_of_pos hε2)
  refine ⟨(s.sup id) + 1, fun n hn => ?_⟩
  rw [dist_eq_norm, norm_eq_sqrt_norm_innerR_self (B := B), innerR_eq]
  have htsum_eq : (∑' k, star ((stdProj B n x - x).seq k) * (stdProj B n x - x).seq k) =
      ∑' k, if k < n then 0 else star (x.seq k) * x.seq k := by
    congr 1; funext k
    change star ((if k < n then x.seq k else 0) - x.seq k) *
      ((if k < n then x.seq k else 0) - x.seq k) = _
    by_cases hk : k < n <;> simp [hk]
  have hle : √‖∑' k, if k < n then 0 else star (x.seq k) * x.seq k‖ ≤ ε / 2 := by
    have hsm : Summable fun k => if k < n then (0 : B) else star (x.seq k) * x.seq k :=
      (stdProj B n x - x).summable_inner.congr fun k => by
        change star ((if k < n then x.seq k else 0) - x.seq k) *
          ((if k < n then x.seq k else 0) - x.seq k) = _
        by_cases hk : k < n <;> simp [hk]
    refine le_of_tendsto (Real.continuous_sqrt.continuousAt.tendsto.comp
      (continuous_norm.continuousAt.tendsto.comp hsm.hasSum.tendsto_sum_nat))
      (Filter.Eventually.of_forall fun M => ?_)
    let t := (Finset.range M).filter fun k => ¬ k < n
    have hfeq : (∑ k ∈ Finset.range M, if k < n then (0 : B) else star (x.seq k) * x.seq k) =
        ∑ k ∈ t, star (x.seq k) * x.seq k := by
      rw [show t = (Finset.range M).filter (fun k => ¬ k < n) from rfl, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k < n <;> simp [hk]
    change √‖∑ k ∈ Finset.range M, if k < n then (0 : B) else star (x.seq k) * x.seq k‖ ≤ ε / 2
    rw [hfeq]
    have hdisj : Disjoint t s := Finset.disjoint_left.mpr fun k hkt hks => by
      have h1 : ¬ k < n := (Finset.mem_filter.mp hkt).2
      have h2 : k ≤ s.sup id := Finset.le_sup (f := id) hks
      omega
    exact (Real.sqrt_le_sqrt (hs t hdisj).le).trans_eq (Real.sqrt_sq hε2.le)
  rw [htsum_eq]
  linarith

/-- Isometric embedding `StdFinite n B → ℋ_B` whose range is `stdProj B n`. -/
noncomputable def stdProjRangeEmbed (B : Type*) [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (n : ℕ) :
    Adjointable B (StdFinite n B) (StdHilbert B) where
  toFun v := ⟨fun k => if h : k < n then (v ⟨k, h⟩).unop else 0,
    summable_of_ne_finset_zero (s := Finset.range n) fun k hk => by
      simp only [Finset.mem_range] at hk; simp [hk]⟩
  adjointFun x := (WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).symm fun i =>
    MulOpposite.op (x.seq i.val)
  inner_map_left v x := by
    rw [innerR_eq]
    rw [tsum_eq_sum (s := Finset.range n) fun k hk => by simp only [Finset.mem_range] at hk; simp [hk]]
    rw [Finset.sum_range]
    simp only [innerR, WithCStarModule.pi_inner, WithCStarModule.equiv_symm_pi_apply,
      WithCStarModule.inner_def, Finset.unop_sum, MulOpposite.unop_mul,
      MulOpposite.unop_star, MulOpposite.unop_op]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [i.isLt]

lemma stdProjRangeEmbed_adj_comp_self (n : ℕ) :
    (stdProjRangeEmbed B n).adj.comp (stdProjRangeEmbed B n) = Adjointable.id B (StdFinite n B) :=
  Adjointable.ext fun v => by
    ext i
    simp [stdProjRangeEmbed, Adjointable.comp_apply]

lemma stdProjRangeEmbed_self_comp_adj (n : ℕ) :
    (stdProjRangeEmbed B n).comp (stdProjRangeEmbed B n).adj = stdProj B n :=
  Adjointable.ext fun x => ext fun k => by
    change (if h : k < n then x.seq k else 0) = if k < n then x.seq k else 0
    by_cases hk : k < n <;> simp [hk]

/-- `StdHilbert B ⊕ StdHilbert B ≃_u StdHilbert B` via even/odd interleaving. -/
noncomputable def stdHilbertAddEquiv (B : Type*) [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] :
    AdjointableEquiv B (DirectSumMod B (StdHilbert B) (StdHilbert B)) (StdHilbert B) where
  toAdjointable :=
    { toFun := fun p => ⟨fun k => if k % 2 = 0 then p.fst.seq (k / 2) else p.snd.seq (k / 2), by
        have h1 : Summable fun k =>
            if k % 2 = 0 then star (p.fst.seq (k / 2)) * p.fst.seq (k / 2) else 0 := by
          have hinj : Function.Injective (fun m : ℕ => 2 * m) := fun _ _ h => by dsimp only at h; omega
          exact (hinj.summable_iff fun k hk => by
            simp only [Set.mem_range, not_exists] at hk
            have : k % 2 ≠ 0 := fun h0 => hk (k / 2) (show 2 * (k / 2) = k by omega)
            simp [this]).mp (p.fst.summable_inner.congr fun m => by
              simp [Nat.mul_mod_right])
        have h2 : Summable fun k =>
            if k % 2 = 0 then 0 else star (p.snd.seq (k / 2)) * p.snd.seq (k / 2) := by
          have hinj : Function.Injective (fun m : ℕ => 2 * m + 1) := fun _ _ h => by dsimp only at h; omega
          exact (hinj.summable_iff fun k hk => by
            simp only [Set.mem_range, not_exists] at hk
            have : k % 2 = 0 := by by_contra h0; exact hk (k / 2) (show 2 * (k / 2) + 1 = k by omega)
            simp [this]).mp (p.snd.summable_inner.congr fun m => by
              have hm : (2 * m + 1) % 2 ≠ 0 := by omega
              have hd : (2 * m + 1) / 2 = m := by omega
              simp [hd])
        exact (h1.add h2).congr fun k => by split_ifs <;> simp⟩
      adjointFun := fun x => (WithCStarModule.equiv Bᵐᵒᵖ (StdHilbert B × StdHilbert B)).symm
        (⟨fun m => x.seq (2 * m),
          x.summable_inner.comp_injective (fun _ _ h => by omega)⟩,
         ⟨fun m => x.seq (2 * m + 1),
          x.summable_inner.comp_injective (fun _ _ h => by omega)⟩)
      inner_map_left := fun p x => by
        rw [innerR_eq]
        change (∑' k, star (if k % 2 = 0 then p.fst.seq (k / 2) else p.snd.seq (k / 2)) * x.seq k) =
          (∑' m, star (p.fst.seq m) * x.seq (2 * m)) +
          (∑' m, star (p.snd.seq m) * x.seq (2 * m + 1))
        let f₁ : ℕ → B := fun k => if k % 2 = 0 then star (p.fst.seq (k / 2)) * x.seq k else 0
        let f₂ : ℕ → B := fun k => if k % 2 = 0 then 0 else star (p.snd.seq (k / 2)) * x.seq k
        have heq_f : (fun k => star (if k % 2 = 0 then p.fst.seq (k / 2) else p.snd.seq (k / 2)) * x.seq k) =
            fun k => f₁ k + f₂ k := funext fun k => by dsimp [f₁, f₂]; split_ifs <;> simp
        have h1 : HasSum f₁ (∑' m, star (p.fst.seq m) * x.seq (2 * m)) := by
          have hs := (summable_inner_pair p.fst ⟨fun m => x.seq (2 * m),
            x.summable_inner.comp_injective (fun _ _ h => by omega)⟩).hasSum
          have hinj : Function.Injective (fun m : ℕ => 2 * m) := fun _ _ h => by dsimp only at h; omega
          exact (hinj.hasSum_iff fun k hk => by
            simp only [Set.mem_range, not_exists] at hk
            have : k % 2 ≠ 0 := fun h0 => hk (k / 2) (show 2 * (k / 2) = k by omega)
            simp [f₁, this]).mp (hs.congr_fun fun m => by
              have hm : (2 * m) % 2 = 0 := by omega
              have hd : (2 * m) / 2 = m := by omega
              simp [f₁, hm, hd])
        have h2 : HasSum f₂ (∑' m, star (p.snd.seq m) * x.seq (2 * m + 1)) := by
          have hs := (summable_inner_pair p.snd ⟨fun m => x.seq (2 * m + 1),
            x.summable_inner.comp_injective (fun _ _ h => by omega)⟩).hasSum
          have hinj : Function.Injective (fun m : ℕ => 2 * m + 1) := fun _ _ h => by dsimp only at h; omega
          exact (hinj.hasSum_iff fun k hk => by
            simp only [Set.mem_range, not_exists] at hk
            have : k % 2 = 0 := by by_contra h0; exact hk (k / 2) (show 2 * (k / 2) + 1 = k by omega)
            simp [f₂, this]).mp (hs.congr_fun fun m => by
              have hm : (2 * m + 1) % 2 ≠ 0 := by omega
              have hd : (2 * m + 1) / 2 = m := by omega
              simp [f₂, hd])
        rw [heq_f, (h1.add h2).tsum_eq] }
  adj_comp_self := Adjointable.ext fun p => by
    apply (WithCStarModule.equiv Bᵐᵒᵖ (StdHilbert B × StdHilbert B)).injective
    refine Prod.ext (ext fun m => ?_) (ext fun m => ?_)
    · simp [Adjointable.comp_apply, Nat.mul_mod_right]
    · have hm : (2 * m + 1) % 2 ≠ 0 := by omega
      have hd : (2 * m + 1) / 2 = m := by omega
      simp [Adjointable.comp_apply, hd]
  self_comp_adj := Adjointable.ext fun x => StdHilbert.ext fun k => by
    change (if k % 2 = 0 then x.seq (2 * (k / 2)) else x.seq (2 * (k / 2) + 1)) = x.seq k
    split_ifs with h
    · congr 1; omega
    · congr 1; omega

end StdHilbert

/-! ### Gram matrices and positivity in `CStarMatrix` -/

section Gram

variable {B E : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]

/-- Synthesis operator `S_x : Bⁿ → E`, `v ↦ ∑_i x_i ⬝ v_i`. -/
noncomputable def synthOp {n : ℕ} (x : Fin n → E) : Adjointable B (StdFinite n B) E where
  toFun v := ∑ i : Fin n, rsmul (x i) (v i).unop
  adjointFun y := (WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).symm fun i =>
    MulOpposite.op (innerR B (x i) y)
  inner_map_left v y := by
    rw [innerR_sum_left]
    simp only [innerR_rsmul_left, innerR, WithCStarModule.pi_inner,
      WithCStarModule.equiv_symm_pi_apply, WithCStarModule.inner_def,
      Finset.unop_sum, MulOpposite.unop_mul, MulOpposite.unop_star, MulOpposite.unop_op]

/-- Canonical `⋆`-algebra homomorphism
`CStarMatrix (Fin n) (Fin n) B →⋆ₙₐ[ℂ] Adjointable B (StdFinite n B) (StdFinite n B)`
given by left matrix-vector multiplication `M ↦ (v ↦ M *ᵥ v)`. -/
noncomputable def cstarMatrixToAdjointable (B : Type*) [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (n : ℕ) :
    CStarMatrix (Fin n) (Fin n) B →⋆ₙₐ[ℂ] Adjointable B (StdFinite n B) (StdFinite n B) where
  toFun M :=
    { toFun := fun v => (WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).symm fun i =>
        MulOpposite.op (∑ j : Fin n, M i j * (v j).unop)
      adjointFun := fun w => (WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).symm fun j =>
        MulOpposite.op (∑ i : Fin n, star (M i j) * (w i).unop)
      inner_map_left := fun v w => by
        simp only [innerR, WithCStarModule.pi_inner, WithCStarModule.equiv_symm_pi_apply,
          WithCStarModule.inner_def, Finset.unop_sum, MulOpposite.unop_mul,
          MulOpposite.unop_star, MulOpposite.unop_op, star_sum, star_mul, Finset.sum_mul,
          Finset.mul_sum, mul_assoc]
        exact (Finset.sum_comm) }
  map_smul' c M := Adjointable.ext fun v => by
    ext i; simp [Finset.smul_sum, smul_mul_assoc]
  map_zero' := Adjointable.ext fun v => by ext i; simp
  map_add' M N := Adjointable.ext fun v => by
    ext i; simp [add_mul, Finset.sum_add_distrib]
  map_mul' M N := Adjointable.ext fun v => by
    ext i
    simp only [Adjointable.mul_apply, WithCStarModule.equiv_symm_pi_apply, MulOpposite.unop_op,
      CStarMatrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact congrArg MulOpposite.op Finset.sum_comm
  map_star' M := Adjointable.ext fun w => by
    ext j; simp [Adjointable.star_apply, Adjointable.adj_apply, CStarMatrix.star_apply]

lemma cstarMatrixToAdjointable_injective (n : ℕ) :
    Function.Injective (cstarMatrixToAdjointable B n) := by
  intro M N h
  have hcoord : ∀ i j : Fin n, ∀ b : B, M i j * b = N i j * b := fun i j b => by
    let v : StdFinite n B := (WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).symm
      (Pi.single j (MulOpposite.op b))
    have hv := congrArg (fun T : Adjointable B (StdFinite n B) (StdFinite n B) =>
      ((T v) i).unop) h
    simpa [cstarMatrixToAdjointable, v, Pi.single_apply] using hv
  ext i j
  have h0 : (M i j - N i j) * star (M i j - N i j) = 0 := by
    have := hcoord i j (star (M i j - N i j))
    rw [← sub_eq_zero, ← sub_mul] at this
    exact this
  exact sub_eq_zero.mp (mul_star_self_eq_zero.mp h0)

/-- The Gram matrix `(⟨x_i, x_j⟩_B)_{i,j}` is positive in `CStarMatrix (Fin n) (Fin n) B`
(Lance Lemma 4.2). -/
theorem gram_cstarMatrix_nonneg [CompleteSpace E] {n : ℕ} (x : Fin n → E) :
    0 ≤ (CStarMatrix.ofMatrix (fun i j => innerR B (x i) (x j)) :
      CStarMatrix (Fin n) (Fin n) B) := by
  let G : CStarMatrix (Fin n) (Fin n) B :=
    CStarMatrix.ofMatrix (fun i j => innerR B (x i) (x j))
  let j : CStarMatrix (Fin n) (Fin n) B →⋆ₙₐ[ℂ]
      Adjointable B (DirectSumMod B (StdFinite n B) E) (DirectSumMod B (StdFinite n B) E) :=
    { toFun := fun M => diagOp (cstarMatrixToAdjointable B n M) 0
      map_smul' := fun c M => Adjointable.ext fun p => by
        apply (WithCStarModule.equiv Bᵐᵒᵖ _).injective
        refine Prod.ext ?_ (by simp [diagOp, blockOp])
        simp [diagOp, blockOp, map_smul]
      map_zero' := Adjointable.ext fun p => by
        apply (WithCStarModule.equiv Bᵐᵒᵖ _).injective
        refine Prod.ext (by simp [diagOp, blockOp]) (by simp [diagOp, blockOp])
      map_add' := fun M N => Adjointable.ext fun p => by
        apply (WithCStarModule.equiv Bᵐᵒᵖ _).injective
        refine Prod.ext (by simp [diagOp, blockOp, map_add]) (by simp [diagOp, blockOp])
      map_mul' := fun M N => Adjointable.ext fun p => by
        apply (WithCStarModule.equiv Bᵐᵒᵖ _).injective
        refine Prod.ext (by simp [diagOp, blockOp, map_mul]) (by simp [diagOp, blockOp])
      map_star' := fun M => Adjointable.ext fun p => by
        apply (WithCStarModule.equiv Bᵐᵒᵖ _).injective
        refine Prod.ext (by simp [diagOp, blockOp, map_star]) (by simp [diagOp, blockOp]) }
  have hj_inj : Function.Injective j := fun M N h =>
    cstarMatrixToAdjointable_injective n <| Adjointable.ext fun v => by
      have hv := congrArg (fun T : Adjointable B (DirectSumMod B (StdFinite n B) E) _ =>
        (T (inlOp B (StdFinite n B) E v)).fst) h
      simpa [j, diagOp, blockOp, inlOp] using hv
  have hjG : j G = star (blockOp 0 0 (synthOp x) 0) * blockOp 0 0 (synthOp x) 0 := by
    apply Adjointable.ext; intro p
    apply (WithCStarModule.equiv Bᵐᵒᵖ _).injective
    refine Prod.ext ?_ (by simp [j, diagOp, blockOp])
    ext i
    apply MulOpposite.unop_injective
    let q := (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × E)) p
    have hlhs : ((WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × E)) ((j G).toFun p)).1 =
        (cstarMatrixToAdjointable B n G).toFun q.1 := by
      change (cstarMatrixToAdjointable B n G).toFun q.1 + (0 : Adjointable B E (StdFinite n B)).toFun q.2 = _
      simp
    let R : Adjointable B (DirectSumMod B (StdFinite n B) E) (DirectSumMod B (StdFinite n B) E) :=
      blockOp 0 0 (synthOp x) 0
    have hrhs : ((WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × E)) ((star R * R).toFun p)).1 =
        (synthOp x).adjointFun ((synthOp x).toFun q.1) := by
      change (0 : Adjointable B (StdFinite n B) (StdFinite n B)).adjointFun
          ((0 : Adjointable B (StdFinite n B) (StdFinite n B)).toFun q.1 +
            (0 : Adjointable B E (StdFinite n B)).toFun q.2) +
        (synthOp x).adjointFun ((synthOp x).toFun q.1 + (0 : Adjointable B E E).toFun q.2) = _
      have h1 : ∀ y : StdFinite n B, (0 : Adjointable B (StdFinite n B) (StdFinite n B)).adjointFun y = 0 :=
        fun _ => rfl
      simp [h1]
    rw [hlhs, hrhs]
    simp only [cstarMatrixToAdjointable, NonUnitalStarAlgHom.coe_mk', NonUnitalAlgHom.coe_mk,
      synthOp, G]
    change ∑ k : Fin n, innerR B (x i) (x k) *
        MulOpposite.unop ((WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)) q.1 k) =
      innerR B (x i) (∑ k : Fin n, rsmul (x k)
        (MulOpposite.unop ((WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)) q.1 k)))
    rw [innerR_sum_right]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [innerR_rsmul_right]
  have hpos : 0 ≤ j G := by rw [hjG]; exact star_mul_self_nonneg _
  rw [← map_zero j] at hpos; exact (NonUnitalStarAlgHom.map_le_map_iff j hj_inj).mp hpos

end Gram

end StandardModules

end TruthMines.Core.OperatorTheory.OperatorAlgebras.KKTheory
