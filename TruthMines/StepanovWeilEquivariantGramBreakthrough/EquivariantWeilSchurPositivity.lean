import TruthMines.ArtinDedekindGramBarriers.GaloisGramAndIcosahedralBarriers
import TruthMines.ArtinGRHStepanovBarriers.FixedEmbeddingAndCompositumBarriers
import TruthMines.ArtinGRHStepanovBarriers.StepanovTraceAndCorrespondenceBarriers
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Equivariant Weil–Gram Schur Sum-of-Squares Positivity and Three-Way Correspondence Duality

This module constructs the `G`-equivariant Gram / block-Schur positivity mechanism that resolves
the non-abelian Stepanov correspondence and compositum obstructions established in
`TruthMines.ArtinGRHStepanovBarriers` (`StepanovTraceAndCorrespondenceBarriers.lean` and
`FixedEmbeddingAndCompositumBarriers.lean`; cf. Rubinstein et al., *Forty-one statements and a
missing definition*, §12, pages 15–16):

1. **Unitary Matrix-Coefficient Schur Sum-of-Squares Identity**
   (`equivariant_gram_weil_form_eq_norm_sq_sum`,
    `equivariant_gram_schur_sum_of_squares`,
    `equivariant_gram_isotypic_nonneg_unconditional`):
   whenever a correspondence kernel `f(u) = ∑ s, ⟪v_s, act(u) v_s⟫_ℂ` arises from an isometric
   `G`-representation `act : Representation ℂ G E` on a complex inner-product space `E`, every
   finite-dimensional unitary matrix representation `ρ : G →* Matrix κ κ ℂ` (`(ρ g)ᴴ = ρ g⁻¹`) with
   character `χ(u) = tr(ρ u)` satisfies the exact sum-of-squares identity
   `|G| ∑_{u ∈ G} f(u) conj(χ(u)) = ∑_s ∑_{a, b} ‖∑_{h ∈ G} conj(ρ(h)_{b, a}) • act(h) v_s‖² ≥ 0`,
   with **zero** `L^∞` smallness requirement on `|f(u)|` and **zero** baseline shift `c · 1_G`.
2. **Three-Way Equivariant Weil–Schur–Artin Positivity Equivalence**
   (`equivariant_weil_schur_positivity_tfae`):
   on any finite group `G` and `sys : OrthonormalCharacterSystem G ι` satisfying Schur character
   convolution, for any real spectral weight / order vector `w : ι → ℝ` and its normalized class
   kernel `spectralClassKernel sys w u = |G|⁻¹ ∑_i d_i w_i χ_i(u)`, the following are equivalent:
   - `(a)` pointwise isotypic non-negativity `∀ i : ι, 0 ≤ w i`;
   - `(b)` positive-semidefiniteness of the `|G| × |G|` Weil correspondence operator
     `∀ c : G → ℂ, 0 ≤ (∑_{g, h ∈ G} conj(c g) * f_w(g⁻¹ h) * c h).re`;
   - `(c)` realization of `f_w(u) = ⟪v, act(u) v⟫_ℂ` as a diagonal unitary matrix coefficient
     (without any cyclicity requirement) on a finite-dimensional complex Euclidean space
     `EuclideanSpace ℂ Ω`.
3. **Simultaneous Resolution of All Three Icosahedral (`A₅`) Stepanov / Compositum Barriers**
   (`icosahedral_schur_convolution`,
    `icosahedral_equivariant_weil_positivity_tfae`,
    `icosahedral_equivariant_gram_breaks_all_three_barriers`):
   proves the complete `5 × 5` Schur character-convolution table on `alternatingGroup (Fin 5)` and
   shows that `A₅`-equivariant Weil–Gram positivity simultaneously:
   - rules out the `M₀ / 11 < ε < M₀ / 5` perturbation family of
     `a5_correspondence_all_subgroups_pos_yet_quartic_neg` (even though all nine subgroup Weil sums
     are strictly positive) while certifying explicit `A₅`-equivariant Gram kernels whose
     off-identity `L^∞` ratio `|f(u)| / f(1) = 1` exceeds the entrywise `1 / 11` threshold elevenfold;
   - refutes the unique `ord ζ_L ≤ 3` base-field-zero pole `a5RationalQuarticPole = ![1, 1, 1, -1, 0]`
     without baseline-shift pole leakage (`60 × 60` Weil quadratic form `= -60 < 0` on `χ₄`); and
   - forces non-negativity on the non-monomial `(6, 6)` sextic compositum character
     `a5SexticSexticCompositum = ![0, 1, 1, 2, 1]` (`∉ ℝ_{≥ 0}[Mon(A₅)]`), refuting its Farkas dual
     separator `a5SexticCompositumDualPole = ![2, 1, 1, -2, 1]` (`= -120 < 0` on `χ₄`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.StepanovWeilEquivariantGramBreakthrough

open TruthMines.ArtinDedekindGramBarriers
open TruthMines.ArtinGRHStepanovBarriers
open scoped BigOperators InnerProductSpace Matrix

noncomputable section

section EquivariantSchurSumOfSquares

/-- The `|G| × |G|` Hermitian Weil correspondence quadratic form
`∑_{g, h ∈ G} conj(c g) * f(g⁻¹ * h) * c h` associated to a group kernel `f : G → ℂ` and test
vector `c : G → ℂ`. -/
def weilCorrespondenceForm {G : Type*} [Group G] [Fintype G]
    (f : G → ℂ) (c : G → ℂ) : ℂ :=
  ∑ g : G, ∑ h : G, starRingEnd ℂ (c g) * f (g⁻¹ * h) * c h

/-- Multi-section `G`-equivariant Gram correspondence kernel
`f(u) = ∑_{s ∈ σ} ⟪v s, act u (v s)⟫_ℂ` attached to a representation `act : Representation ℂ G E`
on a complex inner-product space `E` and a finite family of section vectors `v : σ → E`. -/
def equivariantGramKernel {G σ E : Type*} [Group G] [Fintype σ]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (act : Representation ℂ G E) (v : σ → E) (u : G) : ℂ :=
  ∑ s : σ, ⟪v s, act u (v s)⟫_ℂ

/-- **Equivariant Gram Weil-Form Sum-of-Squares Identity**:
for any isometric `G`-representation `act : Representation ℂ G E` on a complex inner-product space
`E`, any finite section family `v : σ → E`, and any complex test vector `c : G → ℂ`, the
`|G| × |G|` Weil correspondence form of `equivariantGramKernel act v` collapses to the exact sum of
squared norms `∑_{s ∈ σ} ‖∑_{h ∈ G} c h • act h (v s)‖²`. -/
theorem equivariant_gram_weil_form_eq_norm_sq_sum {G σ E : Type*} [Group G] [Fintype G]
    [Fintype σ] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (act : Representation ℂ G E)
    (hiso : ∀ (g : G) (x y : E), ⟪act g x, act g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (v : σ → E) (c : G → ℂ) :
    weilCorrespondenceForm (equivariantGramKernel act v) c =
      ∑ s : σ, ((‖∑ h : G, c h • act h (v s)‖ ^ 2 : ℝ) : ℂ) := by
  have hshift : ∀ (s : σ) (g h : G),
      ⟪v s, act (g⁻¹ * h) (v s)⟫_ℂ = ⟪act g (v s), act h (v s)⟫_ℂ := by
    intro s g h
    rw [← hiso g (v s) (act (g⁻¹ * h) (v s)), ← Module.End.mul_apply, ← map_mul,
      mul_inv_cancel_left]
  unfold weilCorrespondenceForm equivariantGramKernel
  calc
    (∑ g : G, ∑ h : G, starRingEnd ℂ (c g) * (∑ s : σ, ⟪v s, act (g⁻¹ * h) (v s)⟫_ℂ) * c h)
        = ∑ g : G, ∑ s : σ, ∑ h : G,
            starRingEnd ℂ (c g) * (c h * ⟪act g (v s), act h (v s)⟫_ℂ) := by
          refine Finset.sum_congr rfl fun g _ => ?_
          simp_rw [hshift, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          refine Finset.sum_congr rfl fun h _ => by ring
    _ = ∑ s : σ, ∑ g : G, ∑ h : G,
            starRingEnd ℂ (c g) * (c h * ⟪act g (v s), act h (v s)⟫_ℂ) := Finset.sum_comm
    _ = ∑ s : σ, ⟪∑ g : G, c g • act g (v s), ∑ h : G, c h • act h (v s)⟫_ℂ := by
          refine Finset.sum_congr rfl fun s _ => ?_
          have hsi := sum_inner (𝕜 := ℂ) (Finset.univ : Finset G)
            (fun g => c g • act g (v s)) (∑ h : G, c h • act h (v s))
          rw [hsi]
          refine Finset.sum_congr rfl fun g _ => ?_
          have his := inner_sum (𝕜 := ℂ) (Finset.univ : Finset G)
            (fun h => c h • act h (v s)) (c g • act g (v s))
          rw [his]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [inner_smul_left, inner_smul_right]
    _ = ∑ s : σ, ((‖∑ h : G, c h • act h (v s)‖ ^ 2 : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          simp

/-- **Unitary Matrix-Coefficient Schur Sum-of-Squares Theorem**:
for any finite group `G`, isometric `G`-representation `act : Representation ℂ G E` on a complex
inner-product space `E`, finite section family `v : σ → E`, and finite-dimensional unitary matrix
representation `ρ : G →* Matrix κ κ ℂ` (`∀ g, (ρ g)ᴴ = ρ g⁻¹`), the isotypic Fourier projection of
`f = equivariantGramKernel act v` against the character `χ(u) = Matrix.trace (ρ u)` satisfies
`|G| ∑_{u ∈ G} f(u) * conj(tr(ρ u)) = ∑_s ∑_{a, b} ‖∑_{h ∈ G} conj(ρ(h)_{b, a}) • act(h)(v s)‖²`. -/
theorem equivariant_gram_schur_sum_of_squares {G σ κ E : Type*} [Group G] [Fintype G]
    [Fintype σ] [Fintype κ] [DecidableEq κ]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (act : Representation ℂ G E)
    (hiso : ∀ (g : G) (x y : E), ⟪act g x, act g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (v : σ → E)
    (ρ : G →* Matrix κ κ ℂ)
    (hunit : ∀ g : G, (ρ g).conjTranspose = ρ g⁻¹) :
    (Fintype.card G : ℂ) *
        (∑ u : G, equivariantGramKernel act v u * starRingEnd ℂ (Matrix.trace (ρ u))) =
      ∑ s : σ, ∑ a : κ, ∑ b : κ,
        ((‖∑ h : G, starRingEnd ℂ (ρ h b a) • act h (v s)‖ ^ 2 : ℝ) : ℂ) := by
  let f := equivariantGramKernel act v
  have hmat_entry : ∀ a b : κ,
      weilCorrespondenceForm f (fun h => starRingEnd ℂ (ρ h b a)) =
        ∑ s : σ, ((‖∑ h : G, starRingEnd ℂ (ρ h b a) • act h (v s)‖ ^ 2 : ℝ) : ℂ) :=
    fun a b =>
      equivariant_gram_weil_form_eq_norm_sq_sum act hiso v (fun h => starRingEnd ℂ (ρ h b a))
  have hrhs :
      (∑ s : σ, ∑ a : κ, ∑ b : κ,
          ((‖∑ h : G, starRingEnd ℂ (ρ h b a) • act h (v s)‖ ^ 2 : ℝ) : ℂ)) =
        ∑ a : κ, ∑ b : κ, weilCorrespondenceForm f (fun h => starRingEnd ℂ (ρ h b a)) := by
    simp_rw [hmat_entry]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [hrhs]
  unfold weilCorrespondenceForm
  have htr : ∀ g h : G,
      (∑ a : κ, ∑ b : κ, ρ g b a * starRingEnd ℂ (ρ h b a)) =
        starRingEnd ℂ (Matrix.trace (ρ (g⁻¹ * h))) := by
    intro g h
    have hmul : Matrix.trace (ρ h * (ρ g).conjTranspose) =
        ∑ b : κ, ∑ a : κ, ρ h b a * starRingEnd ℂ (ρ g b a) := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hconj := congrArg (starRingEnd ℂ) hmul
    rw [hunit g, Matrix.trace_mul_comm, ← map_mul] at hconj
    rw [hconj, map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [mul_comm]
  calc
    (Fintype.card G : ℂ) * (∑ u : G, f u * starRingEnd ℂ (Matrix.trace (ρ u)))
        = ∑ g : G, ∑ u : G, f u * starRingEnd ℂ (Matrix.trace (ρ u)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∑ g : G, ∑ h : G, f (g⁻¹ * h) * starRingEnd ℂ (Matrix.trace (ρ (g⁻¹ * h))) := by
            refine Finset.sum_congr rfl fun g _ => ?_
            refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun u => ?_
            simp [inv_mul_cancel_left]
    _ = ∑ g : G, ∑ h : G, ∑ a : κ, ∑ b : κ,
          starRingEnd ℂ (starRingEnd ℂ (ρ g b a)) * f (g⁻¹ * h) * starRingEnd ℂ (ρ h b a) := by
            refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
            rw [← htr g h, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            simp [mul_assoc, mul_comm]
    _ = ∑ a : κ, ∑ b : κ, ∑ g : G, ∑ h : G,
          starRingEnd ℂ (starRingEnd ℂ (ρ g b a)) * f (g⁻¹ * h) * starRingEnd ℂ (ρ h b a) := by
            rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext h
              rw [Finset.sum_comm]
              arg 2; ext a
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_comm

/-- **Threshold-Free Unconditional Isotypic Non-Negativity of Equivariant Gram Kernels**:
under the hypotheses of `equivariant_gram_schur_sum_of_squares`, the isotypic Fourier coefficient
`∑_{u ∈ G} f(u) * conj(tr(ρ u))` is real and non-negative regardless of the off-identity magnitude
of `f`. -/
theorem equivariant_gram_isotypic_nonneg_unconditional {G σ κ E : Type*} [Group G] [Fintype G]
    [Fintype σ] [Fintype κ] [DecidableEq κ]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (act : Representation ℂ G E)
    (hiso : ∀ (g : G) (x y : E), ⟪act g x, act g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (v : σ → E)
    (ρ : G →* Matrix κ κ ℂ)
    (hunit : ∀ g : G, (ρ g).conjTranspose = ρ g⁻¹) :
    0 ≤ (∑ u : G, equivariantGramKernel act v u * starRingEnd ℂ (Matrix.trace (ρ u))).re ∧
    (∑ u : G, equivariantGramKernel act v u * starRingEnd ℂ (Matrix.trace (ρ u))).im = 0 := by
  have hmain := equivariant_gram_schur_sum_of_squares act hiso v ρ hunit
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let S_real : ℝ :=
    ∑ s : σ, ∑ a : κ, ∑ b : κ, ‖∑ h : G, starRingEnd ℂ (ρ h b a) • act h (v s)‖ ^ 2
  have hcast :
      (∑ s : σ, ∑ a : κ, ∑ b : κ,
        ((‖∑ h : G, starRingEnd ℂ (ρ h b a) • act h (v s)‖ ^ 2 : ℝ) : ℂ)) = (S_real : ℂ) := by
    dsimp [S_real]
    push_cast
    rfl
  rw [hcast] at hmain
  have hre := congrArg Complex.re hmain
  have him := congrArg Complex.im hmain
  rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Complex.ofReal_re] at hre
  rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero,
    Complex.ofReal_im] at him
  have hsum_nonneg : (0 : ℝ) ≤ S_real :=
    Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨?_, ?_⟩
  · nlinarith [hre, hsum_nonneg, hG_pos]
  · nlinarith [him, hG_pos]

end EquivariantSchurSumOfSquares

section ThreeWayCorrespondenceDuality

/-- Normalized spectral class kernel `f_w(u) = |G|⁻¹ ∑_{i ∈ ι} d_i w_i χ_i(u)` attached to an
`OrthonormalCharacterSystem G ι` and a real spectral weight / Artin order vector `w : ι → ℝ`. -/
def spectralClassKernel {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (sys : OrthonormalCharacterSystem G ι) (w : ι → ℝ) (u : G) : ℂ :=
  ((Fintype.card G : ℂ)⁻¹) * ∑ i : ι, (sys.d i : ℂ) * (w i : ℂ) * sys.χ i u

/-- Right-translation unitary representation `(act(u) x)(i, g) = x(i, g * u)` on the
finite-dimensional complex Euclidean space `EuclideanSpace ℂ (ι × G)`. -/
def rightRegularIsotypicAction (G ι : Type*) [Group G] [Fintype G] [Fintype ι] :
    Representation ℂ G (EuclideanSpace ℂ (ι × G)) where
  toFun u :=
    { toFun := fun x => WithLp.toLp 2 (fun p : ι × G => x.ofLp (p.1, p.2 * u))
      map_add' := fun _ _ => by ext p; rfl
      map_smul' := fun _ _ => by ext p; rfl }
  map_one' := by
    ext x p
    change x.ofLp (p.1, p.2 * 1) = x.ofLp p
    simp
  map_mul' u₁ u₂ := by
    ext x p
    change x.ofLp (p.1, p.2 * (u₁ * u₂)) = x.ofLp (p.1, (p.2 * u₁) * u₂)
    rw [mul_assoc]

lemma rightRegularIsotypicAction_isometry {G ι : Type*} [Group G] [Fintype G] [Fintype ι]
    (u : G) (x y : EuclideanSpace ℂ (ι × G)) :
    ⟪rightRegularIsotypicAction G ι u x, rightRegularIsotypicAction G ι u y⟫_ℂ = ⟪x, y⟫_ℂ := by
  change (∑ p : ι × G, y.ofLp (p.1, p.2 * u) * starRingEnd ℂ (x.ofLp (p.1, p.2 * u))) =
    ∑ p : ι × G, y.ofLp p * starRingEnd ℂ (x.ofLp p)
  exact Fintype.sum_equiv ((Equiv.refl ι).prodCongr (Equiv.mulRight u)) _ _ fun _ => rfl

/-- **Three-Way Equivariant Weil–Schur–Artin Positivity Equivalence (`TFAE`)**:
for any finite group `G`, any `sys : OrthonormalCharacterSystem G ι` satisfying Schur character
convolution `∑_{g ∈ G} χ_i(g) conj(χ_i(g u)) = (|G| / d_i) χ_i(u)`, and any real spectral weight
vector `w : ι → ℝ`, the following three conditions are equivalent:
1. `∀ i : ι, 0 ≤ w i` (pointwise isotypic / Artin order non-negativity);
2. `∀ c : G → ℂ, 0 ≤ (weilCorrespondenceForm (spectralClassKernel sys w) c).re`
   (positive-semidefinite `|G| × |G|` Weil correspondence operator on `ℂ[G]`);
3. `∃ (Ω : Type) (_ : Fintype Ω) (act : Representation ℂ G (EuclideanSpace ℂ Ω)) (v : EuclideanSpace ℂ Ω),`
   `act` is isometric and `∀ u : G, spectralClassKernel sys w u = ⟪v, act u v⟫_ℂ`
   (finite-dimensional diagonal unitary matrix-coefficient realizability, without a cyclicity
   condition). -/
theorem equivariant_weil_schur_positivity_tfae {G ι : Type} [Group G] [Fintype G]
    [Fintype ι] [DecidableEq ι]
    (sys : OrthonormalCharacterSystem G ι)
    (hschur : ∀ (i : ι) (u : G),
      (∑ g : G, sys.χ i g * starRingEnd ℂ (sys.χ i (g * u))) =
        ((Fintype.card G : ℂ) / (sys.d i : ℂ)) * sys.χ i u)
    (w : ι → ℝ) :
    List.TFAE
      [∀ i : ι, 0 ≤ w i,
       ∀ c : G → ℂ, 0 ≤ (weilCorrespondenceForm (spectralClassKernel sys w) c).re,
       ∃ (Ω : Type) (_ : Fintype Ω)
         (act : Representation ℂ G (EuclideanSpace ℂ Ω))
         (v : EuclideanSpace ℂ Ω),
         (∀ (g : G) (x y : EuclideanSpace ℂ Ω), ⟪act g x, act g y⟫_ℂ = ⟪x, y⟫_ℂ) ∧
         ∀ u : G, spectralClassKernel sys w u = ⟪v, act u v⟫_ℂ] := by
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hG_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  tfae_have 1 → 3 := by
    intro hw
    refine ⟨ι × G, inferInstance, rightRegularIsotypicAction G ι,
      WithLp.toLp 2 (fun p : ι × G =>
        ((((sys.d p.1 : ℝ) / (Fintype.card G : ℝ)) * Real.sqrt (w p.1) : ℝ) : ℂ) *
          starRingEnd ℂ (sys.χ p.1 p.2)),
      rightRegularIsotypicAction_isometry, fun u => ?_⟩
    change spectralClassKernel sys w u =
      ∑ p : ι × G,
        (((((sys.d p.1 : ℝ) / (Fintype.card G : ℝ)) * Real.sqrt (w p.1) : ℝ) : ℂ) *
          starRingEnd ℂ (sys.χ p.1 (p.2 * u))) *
        starRingEnd ℂ
          (((((sys.d p.1 : ℝ) / (Fintype.card G : ℝ)) * Real.sqrt (w p.1) : ℝ) : ℂ) *
            starRingEnd ℂ (sys.χ p.1 p.2))
    rw [Fintype.sum_prod_type]
    unfold spectralClassKernel
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdi_ne : (sys.d i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (sys.hd_pos i))
    have hsq : (Real.sqrt (w i) * Real.sqrt (w i) : ℝ) = w i := Real.mul_self_sqrt (hw i)
    have hcoef :
        (∑ g : G,
          (((((sys.d i : ℝ) / (Fintype.card G : ℝ)) * Real.sqrt (w i) : ℝ) : ℂ) *
            starRingEnd ℂ (sys.χ i (g * u))) *
          starRingEnd ℂ
            (((((sys.d i : ℝ) / (Fintype.card G : ℝ)) * Real.sqrt (w i) : ℝ) : ℂ) *
              starRingEnd ℂ (sys.χ i g))) =
        ((((sys.d i : ℝ) / (Fintype.card G : ℝ)) ^ 2 * w i : ℝ) : ℂ) *
          ∑ g : G, sys.χ i g * starRingEnd ℂ (sys.χ i (g * u)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
      have hreal :
          ((((sys.d i : ℝ) / (Fintype.card G : ℝ)) * Real.sqrt (w i) : ℝ) : ℂ) *
            ((((sys.d i : ℝ) / (Fintype.card G : ℝ)) * Real.sqrt (w i) : ℝ) : ℂ) =
          ((((sys.d i : ℝ) / (Fintype.card G : ℝ)) ^ 2 * w i : ℝ) : ℂ) := by
        norm_cast
        calc (((sys.d i : ℝ) / (Fintype.card G : ℝ)) * Real.sqrt (w i)) *
              (((sys.d i : ℝ) / (Fintype.card G : ℝ)) * Real.sqrt (w i))
            = ((sys.d i : ℝ) / (Fintype.card G : ℝ)) ^ 2 *
                (Real.sqrt (w i) * Real.sqrt (w i)) := by ring
          _ = ((sys.d i : ℝ) / (Fintype.card G : ℝ)) ^ 2 * w i := by rw [hsq]
      calc (((((sys.d i : ℝ) / (Fintype.card G : ℝ)) * Real.sqrt (w i) : ℝ) : ℂ) *
              starRingEnd ℂ (sys.χ i (g * u))) *
            (((((sys.d i : ℝ) / (Fintype.card G : ℝ)) * Real.sqrt (w i) : ℝ) : ℂ) * sys.χ i g)
          = (((((sys.d i : ℝ) / (Fintype.card G : ℝ)) * Real.sqrt (w i) : ℝ) : ℂ) *
              ((((sys.d i : ℝ) / (Fintype.card G : ℝ)) * Real.sqrt (w i) : ℝ) : ℂ)) *
            (sys.χ i g * starRingEnd ℂ (sys.χ i (g * u))) := by ring
        _ = ((((sys.d i : ℝ) / (Fintype.card G : ℝ)) ^ 2 * w i : ℝ) : ℂ) *
            (sys.χ i g * starRingEnd ℂ (sys.χ i (g * u))) := by rw [hreal]
    rw [hcoef, hschur i u]
    push_cast
    field_simp [hG_ne, hdi_ne]
  tfae_have 3 → 2 := by
    rintro ⟨Ω, hfin, act, v, hiso, hker⟩ c
    let _ : Fintype Ω := hfin
    have hfk : spectralClassKernel sys w = equivariantGramKernel act (fun _ : Unit => v) := by
      funext u
      simp [equivariantGramKernel, hker u]
    rw [hfk, equivariant_gram_weil_form_eq_norm_sq_sum act hiso (fun _ : Unit => v) c,
      Fintype.sum_unique, Complex.ofReal_re]
    exact sq_nonneg _
  tfae_have 2 → 1 := by
    intro hpsd j
    have htest := hpsd (sys.χ j)
    have hschur_conj : ∀ u : G,
        (∑ g : G, starRingEnd ℂ (sys.χ j g) * sys.χ j (g * u)) =
          ((Fintype.card G : ℂ) / (sys.d j : ℂ)) * starRingEnd ℂ (sys.χ j u) := by
      intro u
      have hc := congrArg (starRingEnd ℂ) (hschur j u)
      simpa [map_sum, map_mul, map_div₀] using hc
    have hdj_ne : (sys.d j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (sys.hd_pos j))
    have heval :
        weilCorrespondenceForm (spectralClassKernel sys w) (sys.χ j) =
          (Fintype.card G : ℂ) * (w j : ℂ) := by
      unfold weilCorrespondenceForm
      have hinner : ∀ g : G,
          (∑ h : G, starRingEnd ℂ (sys.χ j g) *
              spectralClassKernel sys w (g⁻¹ * h) * sys.χ j h) =
            ∑ u : G, spectralClassKernel sys w u *
              (starRingEnd ℂ (sys.χ j g) * sys.χ j (g * u)) := by
        intro g
        symm
        refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun u => ?_
        simp [inv_mul_cancel_left]
        ring
      simp_rw [hinner]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hschur_conj]
      unfold spectralClassKernel
      have hsum_u :
          (∑ u : G,
              (((Fintype.card G : ℂ)⁻¹) *
                ∑ i : ι, (sys.d i : ℂ) * (w i : ℂ) * sys.χ i u) *
              (((Fintype.card G : ℂ) / (sys.d j : ℂ)) * starRingEnd ℂ (sys.χ j u))) =
            ((sys.d j : ℂ)⁻¹) *
              ∑ i : ι, (sys.d i : ℂ) * (w i : ℂ) *
                (∑ u : G, sys.χ i u * starRingEnd ℂ (sys.χ j u)) := by
        calc
          (∑ u : G,
              (((Fintype.card G : ℂ)⁻¹) *
                ∑ i : ι, (sys.d i : ℂ) * (w i : ℂ) * sys.χ i u) *
              (((Fintype.card G : ℂ) / (sys.d j : ℂ)) * starRingEnd ℂ (sys.χ j u)))
              = ∑ u : G, ((sys.d j : ℂ)⁻¹) *
                  ∑ i : ι, (sys.d i : ℂ) * (w i : ℂ) *
                    (sys.χ i u * starRingEnd ℂ (sys.χ j u)) := by
                refine Finset.sum_congr rfl fun u _ => ?_
                have hcancel :
                    ((Fintype.card G : ℂ)⁻¹) * ((Fintype.card G : ℂ) / (sys.d j : ℂ)) =
                      (sys.d j : ℂ)⁻¹ := by
                  field_simp [hG_ne, hdj_ne]
                calc (((Fintype.card G : ℂ)⁻¹) *
                        ∑ i : ι, (sys.d i : ℂ) * (w i : ℂ) * sys.χ i u) *
                      (((Fintype.card G : ℂ) / (sys.d j : ℂ)) * starRingEnd ℂ (sys.χ j u))
                    = (((Fintype.card G : ℂ)⁻¹) * ((Fintype.card G : ℂ) / (sys.d j : ℂ))) *
                        ((∑ i : ι, (sys.d i : ℂ) * (w i : ℂ) * sys.χ i u) *
                          starRingEnd ℂ (sys.χ j u)) := by ring
                  _ = ((sys.d j : ℂ)⁻¹) *
                        ∑ i : ι, (sys.d i : ℂ) * (w i : ℂ) *
                          (sys.χ i u * starRingEnd ℂ (sys.χ j u)) := by
                        rw [hcancel, Finset.sum_mul]
                        congr 1
                        refine Finset.sum_congr rfl fun i _ => by ring
          _ = ((sys.d j : ℂ)⁻¹) *
                ∑ i : ι, (sys.d i : ℂ) * (w i : ℂ) *
                  (∑ u : G, sys.χ i u * starRingEnd ℂ (sys.χ j u)) := by
                rw [← Finset.mul_sum]
                congr 1
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
      rw [hsum_u]
      simp_rw [sys.hortho]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      field_simp [hdj_ne]
    rw [heval] at htest
    simp only [Complex.mul_re, Complex.natCast_re, Complex.ofReal_re, Complex.natCast_im,
      Complex.ofReal_im, mul_zero, sub_zero] at htest
    nlinarith [htest, hG_pos]
  tfae_finish

end ThreeWayCorrespondenceDuality

section IcosahedralBreakthrough

private def mkIcosahedralEvenPerm (f g : Fin 5 → Fin 5)
    (hl : ∀ x : Fin 5, g (f x) = x) (hr : ∀ x : Fin 5, f (g x) = x)
    (heven : Equiv.Perm.sign ⟨f, g, hl, hr⟩ = 1) : alternatingGroup (Fin 5) :=
  ⟨⟨f, g, hl, hr⟩, Equiv.Perm.mem_alternatingGroup.mpr heven⟩

/-- Flat-vector involution `(0 1)(2 3) ∈ alternatingGroup (Fin 5)`. -/
def icosahedralGenTwo : alternatingGroup (Fin 5) :=
  mkIcosahedralEvenPerm ![1, 0, 3, 2, 4] ![1, 0, 3, 2, 4]
    (by intro x; fin_cases x <;> rfl) (by intro x; fin_cases x <;> rfl) (by decide)

/-- Flat-vector three-cycle `(0 1 2) ∈ alternatingGroup (Fin 5)`. -/
def icosahedralGenThree : alternatingGroup (Fin 5) :=
  mkIcosahedralEvenPerm ![1, 2, 0, 3, 4] ![2, 0, 1, 3, 4]
    (by intro x; fin_cases x <;> rfl) (by intro x; fin_cases x <;> rfl) (by decide)

/-- Flat-vector five-cycle `(0 1 2 3 4) ∈ alternatingGroup (Fin 5)`. -/
def icosahedralGenFive : alternatingGroup (Fin 5) :=
  mkIcosahedralEvenPerm ![1, 2, 3, 4, 0] ![4, 0, 1, 2, 3]
    (by intro x; fin_cases x <;> rfl) (by intro x; fin_cases x <;> rfl) (by decide)

/-- Canonical conjugacy-class representatives in `alternatingGroup (Fin 5)` for the five classes
`(1A, 2A, 3A, 5A, 5B)`. -/
def icosahedralClassRep : Fin 5 → alternatingGroup (Fin 5)
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => icosahedralGenTwo
  | ⟨2, _⟩ => icosahedralGenThree
  | ⟨3, _⟩ => icosahedralGenFive
  | ⟨4, _⟩ => icosahedralGenFive ^ 2

private def evalIcosahedralWord : List Bool → alternatingGroup (Fin 5) :=
  List.foldl (fun acc bit => acc * (if bit then icosahedralGenThree else icosahedralGenFive)) 1

private lemma icosahedral_class_conj_genThree :
    ∀ g : alternatingGroup (Fin 5),
      a5Class (icosahedralGenThree * g * icosahedralGenThree⁻¹) = a5Class g := by
  decide

private lemma icosahedral_class_conj_genFive :
    ∀ g : alternatingGroup (Fin 5),
      a5Class (icosahedralGenFive * g * icosahedralGenFive⁻¹) = a5Class g := by
  decide

private lemma icosahedral_word_class_conj (w : List Bool) (g : alternatingGroup (Fin 5)) :
    a5Class (evalIcosahedralWord w * g * (evalIcosahedralWord w)⁻¹) = a5Class g := by
  have hfold : ∀ (l : List Bool) (acc : alternatingGroup (Fin 5)),
      (∀ x : alternatingGroup (Fin 5), a5Class (acc * x * acc⁻¹) = a5Class x) →
      ∀ x : alternatingGroup (Fin 5),
        a5Class
          (List.foldl (fun cur bit =>
            cur * (if bit then icosahedralGenThree else icosahedralGenFive)) acc l * x *
           (List.foldl (fun cur bit =>
            cur * (if bit then icosahedralGenThree else icosahedralGenFive)) acc l)⁻¹) =
          a5Class x := by
    intro l
    induction l with
    | nil => intro acc hacc x; exact hacc x
    | cons bit rest ih =>
      intro acc hacc x
      refine ih (acc * if bit then icosahedralGenThree else icosahedralGenFive) (fun y => ?_) x
      have hstep :
          acc * (if bit then icosahedralGenThree else icosahedralGenFive) * y *
              (acc * (if bit then icosahedralGenThree else icosahedralGenFive))⁻¹ =
            acc * ((if bit then icosahedralGenThree else icosahedralGenFive) * y *
              (if bit then icosahedralGenThree else icosahedralGenFive)⁻¹) * acc⁻¹ := by
        group
      rw [hstep, hacc]
      cases bit
      · exact icosahedral_class_conj_genFive y
      · exact icosahedral_class_conj_genThree y
  exact hfold w 1 (fun x => by simp) g

private def icosahedralConjWord (p : Equiv.Perm (Fin 5)) : List Bool :=
  match (p 0).1, (p 1).1, (p 2).1, (p 3).1 with
  | 0, 1, 2, 3 => []
  | 0, 1, 3, 4 => [false, false]
  | 0, 1, 4, 2 => [true, false, true, false]
  | 0, 2, 1, 4 => [false]
  | 0, 2, 3, 1 => [false]
  | 0, 2, 4, 3 => [false, true, true, false]
  | 0, 3, 1, 2 => [true, false, false, false, true, false]
  | 0, 3, 2, 4 => [true, true, false, false]
  | 0, 3, 4, 1 => [false, true, true]
  | 0, 4, 1, 3 => [false, false, false, false, true, false]
  | 0, 4, 2, 1 => [false, true, false]
  | 0, 4, 3, 2 => [false, true]
  | 1, 0, 2, 4 => [true, true, false]
  | 1, 0, 3, 2 => []
  | 1, 0, 4, 3 => [false, false, true, false]
  | 1, 2, 0, 3 => []
  | 1, 2, 3, 4 => []
  | 1, 2, 4, 0 => [true, false, true, true]
  | 1, 3, 0, 4 => [true, true]
  | 1, 3, 2, 0 => [true, true, false]
  | 1, 3, 4, 2 => [false, true, false, true]
  | 1, 4, 0, 2 => [false, true, true]
  | 1, 4, 2, 3 => [false, true, false, false]
  | 1, 4, 3, 0 => [false, false, true, true]
  | 2, 0, 1, 3 => [false, true, false, true, true, false, false]
  | 2, 0, 3, 4 => [true, true, false, true]
  | 2, 0, 4, 1 => [true, false, true, false, true]
  | 2, 1, 0, 4 => [true, false]
  | 2, 1, 3, 0 => [false, false, true, true, false]
  | 2, 1, 4, 3 => [false, true, true, false, false]
  | 2, 3, 0, 1 => [true, true]
  | 2, 3, 1, 4 => [true, false, true]
  | 2, 3, 4, 0 => []
  | 2, 4, 0, 3 => [false, true, false, false]
  | 2, 4, 1, 0 => [false, true, false, true]
  | 2, 4, 3, 1 => [false, true]
  | 3, 0, 1, 4 => [false, true]
  | 3, 0, 2, 1 => [false, false, false, true, false]
  | 3, 0, 4, 2 => [true, false, true]
  | 3, 1, 0, 2 => [true, false]
  | 3, 1, 2, 4 => [true, false, false]
  | 3, 1, 4, 0 => [true, false, true]
  | 3, 2, 0, 4 => [true]
  | 3, 2, 1, 0 => [true]
  | 3, 2, 4, 1 => [false, true, true]
  | 3, 4, 0, 1 => [true, true, false, true, false, true]
  | 3, 4, 1, 2 => [true, true]
  | 3, 4, 2, 0 => [true, false, false]
  | 4, 0, 1, 2 => [true, true, false, true, false, true]
  | 4, 0, 2, 3 => [true, false, true, true, false, false]
  | 4, 0, 3, 1 => [true]
  | 4, 1, 0, 3 => [false, false, true, false]
  | 4, 1, 2, 0 => [true, true, false, true, false]
  | 4, 1, 3, 2 => [false, false]
  | 4, 2, 0, 1 => [false, false, true, true]
  | 4, 2, 1, 3 => [false, true, true, false]
  | 4, 2, 3, 0 => [true, false, true, false, true]
  | 4, 3, 0, 2 => [true, false, true, true]
  | 4, 3, 1, 0 => [true, true, false, true]
  | 4, 3, 2, 1 => [false, true, false]
  | _, _, _, _ => []

private lemma icosahedralConjWord_eq :
    ∀ u : alternatingGroup (Fin 5),
      u = evalIcosahedralWord (icosahedralConjWord u.1) *
            icosahedralClassRep (a5Class u) *
            (evalIcosahedralWord (icosahedralConjWord u.1))⁻¹ := by
  decide

/-- Finset of all `60` even permutations in `Equiv.Perm (Fin 5)`. -/
def icosahedralEvenPerms : Finset (Equiv.Perm (Fin 5)) :=
  (Finset.univ : Finset (Equiv.Perm (Fin 5))).filter (fun p => Equiv.Perm.sign p = 1)

/-- Class multiplication fiber count on `icosahedralEvenPerms`:
`|{g ∈ A₅ : permA5Class g = c_left ∧ permA5Class (g * rep(c_u)) = c_prod}|`. -/
def icosahedralClassMulCount (c_u c_left c_prod : Fin 5) : ℕ :=
  (icosahedralEvenPerms.filter
    (fun g => permA5Class g = c_left ∧
      permA5Class (g * (icosahedralClassRep c_u : Equiv.Perm (Fin 5))) = c_prod)).card

/-- Closed-form `5 × 5 × 5` class-multiplication table on `alternatingGroup (Fin 5)`. -/
def icosahedralClassMulTable : Fin 5 → Fin 5 → Fin 5 → ℕ :=
  ![![![1, 0, 0, 0, 0], ![0, 15, 0, 0, 0], ![0, 0, 20, 0, 0], ![0, 0, 0, 12, 0], ![0, 0, 0, 0, 12]],
    ![![0, 1, 0, 0, 0], ![1, 2, 4, 4, 4], ![0, 4, 8, 4, 4], ![0, 4, 4, 0, 4], ![0, 4, 4, 4, 0]],
    ![![0, 0, 1, 0, 0], ![0, 3, 6, 3, 3], ![1, 6, 7, 3, 3], ![0, 3, 3, 3, 3], ![0, 3, 3, 3, 3]],
    ![![0, 0, 0, 1, 0], ![0, 5, 5, 0, 5], ![0, 5, 5, 5, 5], ![1, 0, 5, 5, 1], ![0, 5, 5, 1, 1]],
    ![![0, 0, 0, 0, 1], ![0, 5, 5, 5, 0], ![0, 5, 5, 5, 5], ![0, 5, 5, 1, 1], ![1, 0, 5, 1, 5]]]

lemma icosahedralClassMulCount_eq_table :
    ∀ c p q : Fin 5, icosahedralClassMulCount c p q = icosahedralClassMulTable c p q := by
  decide

lemma icosahedral_sum_class_mul_eq_count (F H : Fin 5 → ℝ) (u : alternatingGroup (Fin 5)) :
    (∑ g : alternatingGroup (Fin 5), F (a5Class g) * H (a5Class (g * u))) =
      ∑ p : Fin 5 × Fin 5,
        (icosahedralClassMulCount (a5Class u) p.1 p.2 : ℝ) * (F p.1 * H p.2) := by
  let h : alternatingGroup (Fin 5) := evalIcosahedralWord (icosahedralConjWord u.1)
  let r : alternatingGroup (Fin 5) := icosahedralClassRep (a5Class u)
  have hu_eq : u = h * r * h⁻¹ := icosahedralConjWord_eq u
  have hred :
      (∑ g : alternatingGroup (Fin 5), F (a5Class g) * H (a5Class (g * u))) =
        ∑ g : alternatingGroup (Fin 5), F (a5Class g) * H (a5Class (g * r)) := by
    rw [hu_eq]
    symm
    refine Fintype.sum_equiv (MulAut.conj h) _ _ fun g => ?_
    have h_app : ((MulAut.conj h : alternatingGroup (Fin 5) ≃ alternatingGroup (Fin 5)) g) =
        h * g * h⁻¹ := rfl
    rw [h_app]
    have hmul : (h * g * h⁻¹) * (h * r * h⁻¹) = h * (g * r) * h⁻¹ := by group
    rw [hmul, icosahedral_word_class_conj (icosahedralConjWord u.1) (g * r),
      icosahedral_word_class_conj (icosahedralConjWord u.1) g]
  rw [hred, ← Finset.sum_fiberwise_of_maps_to
    (g := fun g : alternatingGroup (Fin 5) => (a5Class g, a5Class (g * r)))
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hconst :
      (∑ g ∈ Finset.univ.filter
          (fun g : alternatingGroup (Fin 5) => (a5Class g, a5Class (g * r)) = p),
          F (a5Class g) * H (a5Class (g * r))) =
        ∑ _g ∈ Finset.univ.filter
          (fun g : alternatingGroup (Fin 5) => a5Class g = p.1 ∧ a5Class (g * r) = p.2),
          (F p.1 * H p.2) := by
    refine Finset.sum_congr ?_ fun g hg => ?_
    · ext g; simp [Prod.ext_iff]
    · rcases (Finset.mem_filter.mp hg).2 with ⟨h1, h2⟩
      rw [h1, h2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]
  congr 2
  refine Finset.card_bij (fun g _ => (g : Equiv.Perm (Fin 5))) ?_ ?_ ?_
  · intro g hg
    rcases (Finset.mem_filter.mp hg).2 with ⟨h1, h2⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.mem_alternatingGroup.mp g.2⟩, h1, h2⟩
  · intro g₁ _ g₂ _ heq
    exact Subtype.ext heq
  · intro gp hgp
    rcases Finset.mem_filter.mp hgp with ⟨hgp_even, h1, h2⟩
    exact ⟨⟨gp, Equiv.Perm.mem_alternatingGroup.mpr (Finset.mem_filter.mp hgp_even).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩

private def icosahedralDoubleCharA : Fin 5 → Fin 5 → ℤ :=
  ![![2, 2, 2, 2, 2],
    ![6, -2, 0, 1, 1],
    ![6, -2, 0, 1, 1],
    ![8, 0, 2, -2, -2],
    ![10, 2, -2, 0, 0]]

private def icosahedralDoubleCharB : Fin 5 → Fin 5 → ℤ :=
  ![![0, 0, 0, 0, 0],
    ![0, 0, 0, 1, -1],
    ![0, 0, 0, -1, 1],
    ![0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0]]

private def icosahedralSchurScale : Fin 5 → ℤ := ![120, 40, 40, 30, 24]

private lemma a5CharRealTable_eq_double (i c : Fin 5) :
    a5CharRealTable i c =
      ((icosahedralDoubleCharA i c : ℝ) + (icosahedralDoubleCharB i c : ℝ) * Real.sqrt 5) / 2 := by
  fin_cases i <;> fin_cases c <;>
    simp [a5CharRealTable, icosahedralDoubleCharA, icosahedralDoubleCharB] <;>
    ring

private lemma icosahedral_schur_double_int_identities :
    ∀ (i j c_u : Fin 5),
      (∑ p : Fin 5 × Fin 5,
          (icosahedralClassMulTable c_u p.1 p.2 : ℤ) *
            (icosahedralDoubleCharA i p.1 * icosahedralDoubleCharA j p.2 +
              5 * icosahedralDoubleCharB i p.1 * icosahedralDoubleCharB j p.2)) =
        (if i = j then icosahedralSchurScale i * icosahedralDoubleCharA i c_u else 0) ∧
      (∑ p : Fin 5 × Fin 5,
          (icosahedralClassMulTable c_u p.1 p.2 : ℤ) *
            (icosahedralDoubleCharA i p.1 * icosahedralDoubleCharB j p.2 +
              icosahedralDoubleCharB i p.1 * icosahedralDoubleCharA j p.2)) =
        (if i = j then icosahedralSchurScale i * icosahedralDoubleCharB i c_u else 0) := by
  decide

lemma icosahedral_real_schur_convolution (i j c_u : Fin 5) :
    (∑ p : Fin 5 × Fin 5,
        (icosahedralClassMulCount c_u p.1 p.2 : ℝ) *
          (a5CharRealTable i p.1 * a5CharRealTable j p.2)) =
      if i = j then (60 / (a5IrrepDegree i : ℝ)) * a5CharRealTable i c_u else 0 := by
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hterm : ∀ p : Fin 5 × Fin 5,
      (icosahedralClassMulCount c_u p.1 p.2 : ℝ) *
          (a5CharRealTable i p.1 * a5CharRealTable j p.2) =
        (((icosahedralClassMulTable c_u p.1 p.2 : ℤ) *
            (icosahedralDoubleCharA i p.1 * icosahedralDoubleCharA j p.2 +
              5 * icosahedralDoubleCharB i p.1 * icosahedralDoubleCharB j p.2) : ℤ) : ℝ) / 4 +
        ((((icosahedralClassMulTable c_u p.1 p.2 : ℤ) *
            (icosahedralDoubleCharA i p.1 * icosahedralDoubleCharB j p.2 +
              icosahedralDoubleCharB i p.1 * icosahedralDoubleCharA j p.2) : ℤ) : ℝ) *
          Real.sqrt 5) / 4 := by
    intro p
    rw [icosahedralClassMulCount_eq_table, a5CharRealTable_eq_double i p.1,
      a5CharRealTable_eq_double j p.2]
    push_cast
    linear_combination
      ((icosahedralClassMulTable c_u p.1 p.2 : ℝ) *
        (icosahedralDoubleCharB i p.1 : ℝ) * (icosahedralDoubleCharB j p.2 : ℝ) / 4) * h5
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_mul]
  rcases icosahedral_schur_double_int_identities i j c_u with ⟨hA, hB⟩
  have hA_real :
      (∑ x : Fin 5 × Fin 5,
        (((icosahedralClassMulTable c_u x.1 x.2 : ℤ) *
          (icosahedralDoubleCharA i x.1 * icosahedralDoubleCharA j x.2 +
            5 * icosahedralDoubleCharB i x.1 * icosahedralDoubleCharB j x.2) : ℤ) : ℝ)) =
      ((if i = j then icosahedralSchurScale i * icosahedralDoubleCharA i c_u else 0 : ℤ) : ℝ) := by
    exact_mod_cast hA
  have hB_real :
      (∑ x : Fin 5 × Fin 5,
        (((icosahedralClassMulTable c_u x.1 x.2 : ℤ) *
          (icosahedralDoubleCharA i x.1 * icosahedralDoubleCharB j x.2 +
            icosahedralDoubleCharB i x.1 * icosahedralDoubleCharA j x.2) : ℤ) : ℝ)) =
      ((if i = j then icosahedralSchurScale i * icosahedralDoubleCharB i c_u else 0 : ℤ) : ℝ) := by
    exact_mod_cast hB
  rw [hA_real, hB_real]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, a5CharRealTable_eq_double i c_u]
    have hscale : (icosahedralSchurScale i : ℝ) / 4 = (60 / (a5IrrepDegree i : ℝ)) / 2 := by
      fin_cases i <;> simp [icosahedralSchurScale, a5IrrepDegree] <;> norm_num
    push_cast
    linear_combination
      ((icosahedralDoubleCharA i c_u : ℝ) +
        (icosahedralDoubleCharB i c_u : ℝ) * Real.sqrt 5) * hscale
  · simp [hij]

/-- **Complete `5 × 5` Schur Character-Convolution Table on `alternatingGroup (Fin 5)`**:
for all `i, j : Fin 5` and `u : alternatingGroup (Fin 5)`,
`∑_{g ∈ A₅} χ_i(g) conj(χ_j(g u)) = (60 / d_i) χ_i(u)` when `i = j` and `0` when `i ≠ j`. -/
theorem icosahedral_schur_convolution (i j : Fin 5) (u : alternatingGroup (Fin 5)) :
    (∑ g : alternatingGroup (Fin 5),
        a5CharacterSystem.χ i g * starRingEnd ℂ (a5CharacterSystem.χ j (g * u))) =
      if i = j then
        ((Fintype.card (alternatingGroup (Fin 5)) : ℂ) / (a5CharacterSystem.d i : ℂ)) *
          a5CharacterSystem.χ i u
      else 0 := by
  have hlhs :
      (∑ g : alternatingGroup (Fin 5),
          a5CharacterSystem.χ i g * starRingEnd ℂ (a5CharacterSystem.χ j (g * u))) =
        (((∑ g : alternatingGroup (Fin 5),
            a5CharRealTable i (a5Class g) * a5CharRealTable j (a5Class (g * u))) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun g _ => ?_
    change ((a5CharRealTable i (a5Class g) : ℝ) : ℂ) *
        starRingEnd ℂ ((a5CharRealTable j (a5Class (g * u)) : ℝ) : ℂ) = _
    rw [Complex.conj_ofReal]
  rw [hlhs, icosahedral_sum_class_mul_eq_count, icosahedral_real_schur_convolution,
    card_alternatingGroup_fin5]
  split_ifs with hij
  · subst hij
    change (((60 / (a5IrrepDegree i : ℝ)) * a5CharRealTable i (a5Class u) : ℝ) : ℂ) =
      ((60 : ℕ) : ℂ) / (a5IrrepDegree i : ℂ) * ((a5CharRealTable i (a5Class u) : ℝ) : ℂ)
    push_cast
    rfl
  · norm_num

/-- **Three-Way Equivariant Weil–Schur Positivity Equivalence on `A₅ = alternatingGroup (Fin 5)`**:
instantiates `equivariant_weil_schur_positivity_tfae` unconditionally on `a5CharacterSystem`. -/
theorem icosahedral_equivariant_weil_positivity_tfae (w : Fin 5 → ℝ) :
    List.TFAE
      [∀ i : Fin 5, 0 ≤ w i,
       ∀ c : alternatingGroup (Fin 5) → ℂ,
         0 ≤ (weilCorrespondenceForm (spectralClassKernel a5CharacterSystem w) c).re,
       ∃ (Ω : Type) (_ : Fintype Ω)
         (act : Representation ℂ (alternatingGroup (Fin 5)) (EuclideanSpace ℂ Ω))
         (v : EuclideanSpace ℂ Ω),
         (∀ (g : alternatingGroup (Fin 5)) (x y : EuclideanSpace ℂ Ω),
           ⟪act g x, act g y⟫_ℂ = ⟪x, y⟫_ℂ) ∧
         ∀ u : alternatingGroup (Fin 5),
           spectralClassKernel a5CharacterSystem w u = ⟪v, act u v⟫_ℂ] :=
  equivariant_weil_schur_positivity_tfae a5CharacterSystem
    (fun i u => by simpa using icosahedral_schur_convolution i i u) w

/-- **Simultaneous Breakthrough Across All Three `A₅` Stepanov & Compositum Barriers**:
1. **Above-Threshold Equivariant Realizability vs. Perturbation Exclusion**:
   - The trivial-representation equivariant Gram kernel
     `f_triv = spectralClassKernel a5CharacterSystem ![60, 0, 0, 0, 0]` (`f_triv(u) = 1` for all `u ∈ A₅`)
     is realized by a unitary `A₅`-equivariant Gram pairing with off-identity `L^∞` ratio
     `|f_triv(u)| / f_triv(1) = 1 > 1 / 11` (eleven times above the entrywise threshold of
     `a5_correspondence_quartic_pos_below_one_eleventh`), while keeping its `60 × 60` Weil
     correspondence operator positive-semidefinite everywhere on `ℂ[A₅]`.
   - Conversely, for **every** `M₀ > 0` and `(1 / 11) * M₀ < ε < (1 / 5) * M₀`, the class perturbation
     `f_pert(u) = (![M₀, ε, -ε, ε, ε]) (a5Class u)` of `a5_correspondence_all_subgroups_pos_yet_quartic_neg`
     has all `9` subgroup Weil sums strictly positive yet **cannot** be realized as
     `equivariantGramKernel act v` for **any** isometric `A₅`-representation `act` on **any** complex
     inner-product space (its `60 × 60` Weil correspondence form on `χ₄` is `15 * (4 M₀ - 44 ε) < 0`).
2. **Elimination of `a5RationalQuarticPole = ![1, 1, 1, -1, 0]` at Base-Field Zeros without Baseline Shift**:
   the `60 × 60` Weil correspondence form of
   `spectralClassKernel a5CharacterSystem (fun i => a5RationalQuarticPole i)` evaluates on
   `χ₄ = a5CharacterSystem.χ 3` to `-60 < 0`, so positive-semidefiniteness of the Weil
   correspondence operator excludes `a5RationalQuarticPole` directly at `ord ζ_K = 1, ord ζ_L = 3`.
3. **Non-Monomial `(6, 6)` Sextic Compositum Positivity (`Ψ_{D₁₀, D₁₀'} = ![0, 1, 1, 2, 1]`)**:
   every order vector `n : Fin 5 → ℤ` whose spectral class kernel defines a positive-semidefinite
   Weil correspondence operator on `ℂ[A₅]` satisfies `0 ≤ ∑ i : Fin 5, a5SexticSexticCompositum i * n i`,
   and the Farkas dual separator `a5SexticCompositumDualPole = ![2, 1, 1, -2, 1]` is refuted with
   Weil correspondence form `-120 < 0` on `χ₄`. -/
theorem icosahedral_equivariant_gram_breaks_all_three_barriers :
    (let w_triv : Fin 5 → ℝ := ![60, 0, 0, 0, 0]
     (∀ u : alternatingGroup (Fin 5), spectralClassKernel a5CharacterSystem w_triv u = 1) ∧
     (∀ c : alternatingGroup (Fin 5) → ℂ,
       0 ≤ (weilCorrespondenceForm (spectralClassKernel a5CharacterSystem w_triv) c).re)) ∧
    (∀ {M₀ ε : ℝ}, 0 < M₀ → (1 / 11 : ℝ) * M₀ < ε → ε < (1 / 5 : ℝ) * M₀ →
      let f_pert : alternatingGroup (Fin 5) → ℂ :=
        fun u => (((![M₀, ε, -ε, ε, ε] : Fin 5 → ℝ) (a5Class u)) : ℂ)
      (weilCorrespondenceForm f_pert (a5CharacterSystem.χ 3)).re = 15 * (4 * M₀ - 44 * ε) ∧
      (weilCorrespondenceForm f_pert (a5CharacterSystem.χ 3)).re < 0) ∧
    ((weilCorrespondenceForm
        (spectralClassKernel a5CharacterSystem (fun i => (a5RationalQuarticPole i : ℝ)))
        (a5CharacterSystem.χ 3)).re = -60) ∧
    ((∀ (n : Fin 5 → ℤ),
        (∀ c : alternatingGroup (Fin 5) → ℂ,
          0 ≤ (weilCorrespondenceForm
            (spectralClassKernel a5CharacterSystem (fun i => (n i : ℝ))) c).re) →
        0 ≤ ∑ i : Fin 5, a5SexticSexticCompositum i * n i) ∧
     (weilCorrespondenceForm
        (spectralClassKernel a5CharacterSystem (fun i => (a5SexticCompositumDualPole i : ℝ)))
        (a5CharacterSystem.χ 3)).re = -120) := by
  have hschur_conj : ∀ u : alternatingGroup (Fin 5),
      (∑ g : alternatingGroup (Fin 5),
          starRingEnd ℂ (a5CharacterSystem.χ 3 g) * a5CharacterSystem.χ 3 (g * u)) =
        (15 : ℂ) * starRingEnd ℂ (a5CharacterSystem.χ 3 u) := by
    intro u
    have hdiag :
        (∑ g : alternatingGroup (Fin 5),
            a5CharacterSystem.χ 3 g * starRingEnd ℂ (a5CharacterSystem.χ 3 (g * u))) =
          ((Fintype.card (alternatingGroup (Fin 5)) : ℂ) / (a5CharacterSystem.d 3 : ℂ)) *
            a5CharacterSystem.χ 3 u := by
      simpa using icosahedral_schur_convolution 3 3 u
    have hc := congrArg (starRingEnd ℂ) hdiag
    rw [card_alternatingGroup_fin5] at hc
    calc
      (∑ g : alternatingGroup (Fin 5),
          starRingEnd ℂ (a5CharacterSystem.χ 3 g) * a5CharacterSystem.χ 3 (g * u))
          = ∑ g : alternatingGroup (Fin 5),
              starRingEnd ℂ (a5CharacterSystem.χ 3 g *
                starRingEnd ℂ (a5CharacterSystem.χ 3 (g * u))) := by
            refine Finset.sum_congr rfl fun g _ => by simp
      _ = (starRingEnd ℂ ((60 : ℕ) : ℂ) / starRingEnd ℂ (a5CharacterSystem.d 3 : ℂ)) *
            starRingEnd ℂ (a5CharacterSystem.χ 3 u) := by
            simpa only [map_sum, map_mul, map_div₀] using hc
      _ = (15 : ℂ) * starRingEnd ℂ (a5CharacterSystem.χ 3 u) := by
            congr 1
            change (starRingEnd ℂ (60 : ℂ)) / (starRingEnd ℂ (4 : ℂ)) = (15 : ℂ)
            simp only [map_ofNat]
            norm_num
  have hweil_eval : ∀ w : Fin 5 → ℝ,
      weilCorrespondenceForm (spectralClassKernel a5CharacterSystem w) (a5CharacterSystem.χ 3) =
        (60 : ℂ) * (w 3 : ℂ) := by
    intro w
    unfold weilCorrespondenceForm
    have hinner : ∀ g : alternatingGroup (Fin 5),
        (∑ h : alternatingGroup (Fin 5),
            starRingEnd ℂ (a5CharacterSystem.χ 3 g) *
              spectralClassKernel a5CharacterSystem w (g⁻¹ * h) *
              a5CharacterSystem.χ 3 h) =
          ∑ u : alternatingGroup (Fin 5),
            spectralClassKernel a5CharacterSystem w u *
              (starRingEnd ℂ (a5CharacterSystem.χ 3 g) * a5CharacterSystem.χ 3 (g * u)) := by
      intro g
      symm
      refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun u => ?_
      simp [inv_mul_cancel_left]
      ring
    simp_rw [hinner]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hschur_conj]
    unfold spectralClassKernel
    rw [card_alternatingGroup_fin5]
    have hpull :
        (∑ u : alternatingGroup (Fin 5),
            (((60 : ℕ) : ℂ)⁻¹ *
              ∑ i : Fin 5, (a5CharacterSystem.d i : ℂ) * (w i : ℂ) * a5CharacterSystem.χ i u) *
            ((15 : ℂ) * starRingEnd ℂ (a5CharacterSystem.χ 3 u))) =
          ((1 / 4 : ℂ)) *
            ∑ i : Fin 5, (a5CharacterSystem.d i : ℂ) * (w i : ℂ) *
              (∑ u : alternatingGroup (Fin 5),
                a5CharacterSystem.χ i u * starRingEnd ℂ (a5CharacterSystem.χ 3 u)) := by
      calc
        (∑ u : alternatingGroup (Fin 5),
            (((60 : ℕ) : ℂ)⁻¹ *
              ∑ i : Fin 5, (a5CharacterSystem.d i : ℂ) * (w i : ℂ) * a5CharacterSystem.χ i u) *
            ((15 : ℂ) * starRingEnd ℂ (a5CharacterSystem.χ 3 u)))
            = ∑ u : alternatingGroup (Fin 5), ((1 / 4 : ℂ)) *
                ∑ i : Fin 5, (a5CharacterSystem.d i : ℂ) * (w i : ℂ) *
                  (a5CharacterSystem.χ i u * starRingEnd ℂ (a5CharacterSystem.χ 3 u)) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              have hcoef :
                  (((60 : ℕ) : ℂ)⁻¹ *
                    ∑ i : Fin 5, (a5CharacterSystem.d i : ℂ) * (w i : ℂ) *
                      a5CharacterSystem.χ i u) *
                  ((15 : ℂ) * starRingEnd ℂ (a5CharacterSystem.χ 3 u)) =
                  ((1 / 4 : ℂ)) *
                    ((∑ i : Fin 5, (a5CharacterSystem.d i : ℂ) * (w i : ℂ) *
                        a5CharacterSystem.χ i u) *
                      starRingEnd ℂ (a5CharacterSystem.χ 3 u)) := by
                push_cast
                ring
              rw [hcoef, Finset.sum_mul]
              congr 1
              refine Finset.sum_congr rfl fun i _ => by ring
        _ = _ := by
              rw [← Finset.mul_sum]
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
    rw [hpull]
    simp_rw [a5CharacterSystem.hortho, card_alternatingGroup_fin5]
    simp [a5CharacterSystem, a5IrrepDegree]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro u
      unfold spectralClassKernel
      rw [card_alternatingGroup_fin5]
      simp [Fin.sum_univ_five, a5CharacterSystem, a5IrrepDegree, a5CharRealTable]
    · exact ((icosahedral_equivariant_weil_positivity_tfae ![60, 0, 0, 0, 0]).out 1 2).mp
        (fun i => by fin_cases i <;> norm_num)
  · intro M₀ ε _hM hlo _hhi f_pert
    have hpert_eval :
        weilCorrespondenceForm f_pert (a5CharacterSystem.χ 3) =
          (((15 * (4 * M₀ - 44 * ε) : ℝ)) : ℂ) := by
      unfold weilCorrespondenceForm
      have hinner : ∀ g : alternatingGroup (Fin 5),
          (∑ h : alternatingGroup (Fin 5),
              starRingEnd ℂ (a5CharacterSystem.χ 3 g) * f_pert (g⁻¹ * h) *
                a5CharacterSystem.χ 3 h) =
            ∑ u : alternatingGroup (Fin 5),
              f_pert u *
                (starRingEnd ℂ (a5CharacterSystem.χ 3 g) * a5CharacterSystem.χ 3 (g * u)) := by
        intro g
        symm
        refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun u => ?_
        simp [inv_mul_cancel_left]
        ring
      simp_rw [hinner]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hschur_conj]
      rw [← Finset.sum_fiberwise_of_maps_to (g := a5Class) (fun _ _ => Finset.mem_univ _)]
      have hfib :
          (∑ c : Fin 5,
              ∑ u ∈ Finset.univ.filter (fun u : alternatingGroup (Fin 5) => a5Class u = c),
                f_pert u * ((15 : ℂ) * starRingEnd ℂ (a5CharacterSystem.χ 3 u))) =
            ∑ c : Fin 5,
              (a5ClassSize c : ℂ) *
                ((((![M₀, ε, -ε, ε, ε] : Fin 5 → ℝ) c) : ℂ) *
                  ((15 : ℂ) * ((a5CharRealTable 3 c : ℝ) : ℂ))) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        have hconst :
            (∑ u ∈ Finset.univ.filter (fun u : alternatingGroup (Fin 5) => a5Class u = c),
                f_pert u * ((15 : ℂ) * starRingEnd ℂ (a5CharacterSystem.χ 3 u))) =
              ∑ _u ∈ Finset.univ.filter (fun u : alternatingGroup (Fin 5) => a5Class u = c),
                ((((![M₀, ε, -ε, ε, ε] : Fin 5 → ℝ) c) : ℂ) *
                  ((15 : ℂ) * ((a5CharRealTable 3 c : ℝ) : ℂ))) := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have huc : a5Class u = c := (Finset.mem_filter.mp hu).2
          dsimp [f_pert, a5CharacterSystem]
          rw [huc, Complex.conj_ofReal]
        rw [hconst, Finset.sum_const, card_a5_class_fiber, nsmul_eq_mul]
      rw [hfib]
      simp [Fin.sum_univ_five, a5ClassSize, a5CharRealTable]
      ring
    rw [hpert_eval, Complex.ofReal_re]
    exact ⟨rfl, by linarith⟩
  · rw [hweil_eval]
    simp [a5RationalQuarticPole]
  · refine ⟨?_, ?_⟩
    · intro n hpsd
      have hnonneg : ∀ i : Fin 5, 0 ≤ (n i : ℝ) :=
        ((icosahedral_equivariant_weil_positivity_tfae (fun i => (n i : ℝ))).out 2 1).mp hpsd
      have hn_int : ∀ i : Fin 5, 0 ≤ n i := fun i => by exact_mod_cast hnonneg i
      exact Finset.sum_nonneg fun i _ =>
        mul_nonneg (a5_sextic_sextic_compositum_not_in_real_monomial_cone.2.1 i) (hn_int i)
    · rw [hweil_eval]
      simp [a5SexticCompositumDualPole]
      norm_num

end IcosahedralBreakthrough

end

end TruthMines.StepanovWeilEquivariantGramBreakthrough
