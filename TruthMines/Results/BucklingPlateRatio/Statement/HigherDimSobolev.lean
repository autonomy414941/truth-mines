module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Module.Basic
public import TruthMines.Results.BucklingPlateRatio.Statement.PlanarSobolev

/-!
# Statement Vocabulary: Concrete `n`-Dimensional Sobolev Space `H2ZeroNd` and Bilinear Forms

Declares `Eucl`, `DerivOrderNd`, `partialDerivNd`, `rawDerivNd`, `SmoothCompactSupportNd`,
`JetL2Nd`, `smoothJetLpNd`, `smoothJetSubmoduleNd`, `H2ZeroNd`, `laplacianJetNd`,
`aFormJetNd`, `bFormJetNd`, `aFormH2Nd`, and `bFormH2Nd`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.BucklingPlateRatio

open MeasureTheory
open scoped BigOperators RealInnerProductSpace

/-- Concrete $n$-dimensional Euclidean space $\mathbb{R}^n$. -/
abbrev Eucl (n : ℕ) : Type := Fin n → ℝ

/-- Derivative index for 2-jets on $\mathbb{R}^n$: function value, gradient components, and
Hessian components. -/
inductive DerivOrderNd (n : ℕ) where
  | u
  | grad (i : Fin n)
  | hess (i j : Fin n)
  deriving DecidableEq

/-- Equivalence between `DerivOrderNd n` and `Unit ⊕ Fin n ⊕ (Fin n × Fin n)`. -/
def derivOrderNdEquiv (n : ℕ) : DerivOrderNd n ≃ Unit ⊕ Fin n ⊕ (Fin n × Fin n) where
  toFun
    | .u => Sum.inl ()
    | .grad i => Sum.inr (Sum.inl i)
    | .hess i j => Sum.inr (Sum.inr (i, j))
  invFun
    | Sum.inl () => .u
    | Sum.inr (Sum.inl i) => .grad i
    | Sum.inr (Sum.inr (i, j)) => .hess i j
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | (i | ⟨i, j⟩) <;> rfl

instance (n : ℕ) : Fintype (DerivOrderNd n) :=
  Fintype.ofEquiv _ (derivOrderNdEquiv n).symm

theorem sum_derivOrderNd {n : ℕ} {M : Type*} [AddCommMonoid M] (f : DerivOrderNd n → M) :
    (∑ β : DerivOrderNd n, f β) =
      f .u + (∑ i : Fin n, f (.grad i)) + (∑ i : Fin n, ∑ j : Fin n, f (.hess i j)) := by
  rw [Fintype.sum_equiv (derivOrderNdEquiv n) f
    (fun x => match x with
      | Sum.inl () => f .u
      | Sum.inr (Sum.inl i) => f (.grad i)
      | Sum.inr (Sum.inr (i, j)) => f (.hess i j))
    (fun x => by cases x <;> rfl)]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Fintype.sum_prod_type]
  rw [add_assoc]

/-! ### Partial derivatives `partialDerivNd`, Schwarz symmetry, and compact support -/

/-- First partial derivative $\partial_i f(z) = Df(z)(e_i)$ on $\mathbb{R}^n$. -/
noncomputable def partialDerivNd {n : ℕ} (i : Fin n) (f : Eucl n → ℝ) (z : Eucl n) : ℝ :=
  fderiv ℝ f z (Pi.single i 1)

/-- Concrete partial derivative operator $\partial^\beta$ for `β : DerivOrderNd n`. -/
noncomputable def rawDerivNd {n : ℕ} : DerivOrderNd n → (Eucl n → ℝ) → (Eucl n → ℝ)
  | .u => fun f => f
  | .grad i => partialDerivNd i
  | .hess i j => fun f => partialDerivNd i (partialDerivNd j f)

theorem contDiff_partialDerivNd {n : ℕ} (i : Fin n) {f : Eucl n → ℝ}
    (hf : ContDiff ℝ smoothOrder f) :
    ContDiff ℝ smoothOrder (partialDerivNd i f) :=
  (hf.fderiv_right (m := smoothOrder) smoothOrder_add_one_le).clm_apply contDiff_const

theorem contDiff_rawDerivNd {n : ℕ} (β : DerivOrderNd n) {f : Eucl n → ℝ}
    (hf : ContDiff ℝ smoothOrder f) :
    ContDiff ℝ smoothOrder (rawDerivNd β f) := by
  cases β with
  | u => exact hf
  | grad i => exact contDiff_partialDerivNd i hf
  | hess i j => exact contDiff_partialDerivNd i (contDiff_partialDerivNd j hf)

theorem differentiable_of_smooth_nd {n : ℕ} {f : Eucl n → ℝ} (hf : ContDiff ℝ smoothOrder f) :
    Differentiable ℝ f :=
  hf.differentiable smoothOrder_ne_zero

theorem partialDerivNd_zero {n : ℕ} (i : Fin n) :
    partialDerivNd i (0 : Eucl n → ℝ) = 0 := by
  funext z; simp [partialDerivNd]

theorem rawDerivNd_zero {n : ℕ} (β : DerivOrderNd n) :
    rawDerivNd β (0 : Eucl n → ℝ) = 0 := by
  cases β with
  | u => rfl
  | grad i => exact partialDerivNd_zero i
  | hess i j => simp [rawDerivNd, partialDerivNd_zero]

theorem partialDerivNd_add {n : ℕ} (i : Fin n) {f g : Eucl n → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    partialDerivNd i (fun z => f z + g z) = fun z => partialDerivNd i f z + partialDerivNd i g z := by
  funext z
  change fderiv ℝ (f + g) z (Pi.single i 1) = _
  rw [fderiv_add (hf z) (hg z)]
  rfl

theorem rawDerivNd_add {n : ℕ} (β : DerivOrderNd n) {f g : Eucl n → ℝ}
    (hf : ContDiff ℝ smoothOrder f) (hg : ContDiff ℝ smoothOrder g) :
    rawDerivNd β (f + g) = rawDerivNd β f + rawDerivNd β g := by
  have hdf := differentiable_of_smooth_nd hf
  have hdg := differentiable_of_smooth_nd hg
  cases β with
  | u => rfl
  | grad i => exact partialDerivNd_add i hdf hdg
  | hess i j =>
    have hdfj := differentiable_of_smooth_nd (contDiff_partialDerivNd j hf)
    have hdgj := differentiable_of_smooth_nd (contDiff_partialDerivNd j hg)
    change partialDerivNd i (partialDerivNd j (fun z => f z + g z)) = _
    rw [partialDerivNd_add j hdf hdg, partialDerivNd_add i hdfj hdgj]
    rfl

theorem partialDerivNd_const_smul {n : ℕ} (i : Fin n) (c : ℝ) {f : Eucl n → ℝ}
    (hf : Differentiable ℝ f) :
    partialDerivNd i (c • f) = c • partialDerivNd i f := by
  funext z
  simp [partialDerivNd, fderiv_const_smul (hf z)]

theorem partialDerivNd_const_mul {n : ℕ} (i : Fin n) (c : ℝ) {f : Eucl n → ℝ}
    (hf : Differentiable ℝ f) :
    partialDerivNd i (fun z => c * f z) = fun z => c * partialDerivNd i f z :=
  partialDerivNd_const_smul i c hf

theorem rawDerivNd_smul {n : ℕ} (β : DerivOrderNd n) (c : ℝ) {f : Eucl n → ℝ}
    (hf : ContDiff ℝ smoothOrder f) :
    rawDerivNd β (c • f) = c • rawDerivNd β f := by
  have hdf := differentiable_of_smooth_nd hf
  cases β with
  | u => rfl
  | grad i => exact partialDerivNd_const_smul i c hdf
  | hess i j =>
    have hdfj := differentiable_of_smooth_nd (contDiff_partialDerivNd j hf)
    simp only [rawDerivNd, partialDerivNd_const_smul j c hdf, partialDerivNd_const_smul i c hdfj]


theorem tsupport_mul_left_subset_nd {n : ℕ} (f g : Eucl n → ℝ) :
    tsupport (fun z => f z * g z) ⊆ tsupport f := by
  refine closure_minimal ?_ (isClosed_tsupport f)
  intro z hz
  exact subset_tsupport f (left_ne_zero_of_mul hz)

theorem tsupport_mul_right_subset_nd {n : ℕ} (f g : Eucl n → ℝ) :
    tsupport (fun z => f z * g z) ⊆ tsupport g := by
  refine closure_minimal ?_ (isClosed_tsupport g)
  intro z hz
  exact subset_tsupport g (right_ne_zero_of_mul hz)

theorem fderiv_eq_zero_outside_tsupport_nd {n : ℕ} {f : Eucl n → ℝ} {z : Eucl n}
    (hz : z ∉ tsupport f) : fderiv ℝ f z = 0 := by
  have hev : f =ᶠ[nhds z] (0 : Eucl n → ℝ) := by
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨(tsupport f)ᶜ, (isClosed_tsupport f).isOpen_compl.mem_nhds hz, ?_⟩
    intro w hw
    exact apply_eq_zero_of_nmem_tsupport hw
  exact (hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq hev |>.fderiv

theorem tsupport_partialDerivNd_subset {n : ℕ} (i : Fin n) (f : Eucl n → ℝ) :
    tsupport (partialDerivNd i f) ⊆ tsupport f := by
  refine closure_minimal ?_ (isClosed_tsupport f)
  intro z hz
  by_contra hnot
  apply hz
  simp [partialDerivNd, fderiv_eq_zero_outside_tsupport_nd hnot]

theorem tsupport_rawDerivNd_subset {n : ℕ} (β : DerivOrderNd n) (f : Eucl n → ℝ) :
    tsupport (rawDerivNd β f) ⊆ tsupport f := by
  cases β with
  | u => exact Set.Subset.rfl
  | grad i => exact tsupport_partialDerivNd_subset i f
  | hess i j => exact (tsupport_partialDerivNd_subset i _).trans (tsupport_partialDerivNd_subset j f)

theorem hasCompactSupport_partialDerivNd {n : ℕ} (i : Fin n) {f : Eucl n → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (partialDerivNd i f) :=
  HasCompactSupport.of_support_subset_isCompact hf
    ((subset_tsupport (partialDerivNd i f)).trans (tsupport_partialDerivNd_subset i f))

theorem hasCompactSupport_rawDerivNd {n : ℕ} (β : DerivOrderNd n) {f : Eucl n → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (rawDerivNd β f) :=
  HasCompactSupport.of_support_subset_isCompact hf
    ((subset_tsupport (rawDerivNd β f)).trans (tsupport_rawDerivNd_subset β f))


/-- Smooth test function $\varphi \in C^\infty_c(\Omega)$ whose closed support lies inside $\Omega$. -/
structure SmoothCompactSupportNd (n : ℕ) (Ω : Set (Eucl n)) where
  toFun : Eucl n → ℝ
  smooth : ContDiff ℝ smoothOrder toFun
  compactSupport : HasCompactSupport toFun
  tsupport_subset : tsupport toFun ⊆ Ω

namespace SmoothCompactSupportNd

def zero (n : ℕ) (Ω : Set (Eucl n)) : SmoothCompactSupportNd n Ω where
  toFun := 0
  smooth := contDiff_const
  compactSupport := HasCompactSupport.zero
  tsupport_subset := by simp

def add {n : ℕ} {Ω : Set (Eucl n)} (φ ψ : SmoothCompactSupportNd n Ω) :
    SmoothCompactSupportNd n Ω where
  toFun := φ.toFun + ψ.toFun
  smooth := φ.smooth.add ψ.smooth
  compactSupport := φ.compactSupport.add ψ.compactSupport
  tsupport_subset := (tsupport_add φ.toFun ψ.toFun).trans
    (Set.union_subset φ.tsupport_subset ψ.tsupport_subset)

def smul {n : ℕ} {Ω : Set (Eucl n)} (c : ℝ) (φ : SmoothCompactSupportNd n Ω) :
    SmoothCompactSupportNd n Ω where
  toFun := c • φ.toFun
  smooth := contDiff_const.smul φ.smooth
  compactSupport := φ.compactSupport.smul_left
  tsupport_subset := (tsupport_smul_subset_right (fun _ : Eucl n => c) φ.toFun).trans
    φ.tsupport_subset

/-- Apply $\partial_i$ to $\varphi \in C^\infty_c(\Omega)$, staying in $C^\infty_c(\Omega)$. -/
noncomputable def deriv {n : ℕ} {Ω : Set (Eucl n)} (i : Fin n) (φ : SmoothCompactSupportNd n Ω) :
    SmoothCompactSupportNd n Ω where
  toFun := partialDerivNd i φ.toFun
  smooth := contDiff_partialDerivNd i φ.smooth
  compactSupport := hasCompactSupport_partialDerivNd i φ.compactSupport
  tsupport_subset := (tsupport_partialDerivNd_subset i φ.toFun).trans φ.tsupport_subset

/-- Multiply $\varphi \in C^\infty_c(\Omega)$ by any smooth function $w \in C^\infty(\mathbb{R}^n)$. -/
def mulSmooth {n : ℕ} {Ω : Set (Eucl n)} {w : Eucl n → ℝ} (hw : ContDiff ℝ smoothOrder w)
    (φ : SmoothCompactSupportNd n Ω) : SmoothCompactSupportNd n Ω where
  toFun := fun z => w z * φ.toFun z
  smooth := hw.mul φ.smooth
  compactSupport := φ.compactSupport.mul_left
  tsupport_subset := (tsupport_mul_right_subset_nd w φ.toFun).trans φ.tsupport_subset

theorem memLp_rawDeriv {n : ℕ} {Ω : Set (Eucl n)} (φ : SmoothCompactSupportNd n Ω)
    (β : DerivOrderNd n) :
    MemLp (rawDerivNd β φ.toFun) 2 (volume.restrict Ω) :=
  ((contDiff_rawDerivNd β φ.smooth).continuous.memLp_of_hasCompactSupport
    (hasCompactSupport_rawDerivNd β φ.compactSupport)).restrict Ω

end SmoothCompactSupportNd

/-- Ambient complete real Hilbert space $L^2(\Omega)^{1 + n + n^2}$ of 2-jets on $\Omega$. -/
abbrev JetL2Nd (n : ℕ) (Ω : Set (Eucl n)) : Type :=
  PiLp 2 (fun _ : DerivOrderNd n => Lp ℝ 2 (volume.restrict Ω))

/-- Map $\varphi \in C^\infty_c(\Omega)$ to its concrete 2-jet in `JetL2Nd n Ω`. -/
noncomputable def smoothJetLpNd (n : ℕ) (Ω : Set (Eucl n)) (φ : SmoothCompactSupportNd n Ω) :
    JetL2Nd n Ω :=
  WithLp.toLp 2 (fun β : DerivOrderNd n => (φ.memLp_rawDeriv β).toLp (rawDerivNd β φ.toFun))

theorem smoothJetLpNd_apply (n : ℕ) (Ω : Set (Eucl n)) (φ : SmoothCompactSupportNd n Ω)
    (β : DerivOrderNd n) :
    (smoothJetLpNd n Ω φ).ofLp β = (φ.memLp_rawDeriv β).toLp (rawDerivNd β φ.toFun) :=
  rfl

theorem smoothJetLpNd_zero (n : ℕ) (Ω : Set (Eucl n)) :
    smoothJetLpNd n Ω (SmoothCompactSupportNd.zero n Ω) = 0 := by
  apply PiLp.ext
  intro β
  rw [PiLp.zero_apply, smoothJetLpNd_apply, Lp.ext_iff]
  filter_upwards [((SmoothCompactSupportNd.zero n Ω).memLp_rawDeriv β).coeFn_toLp,
    Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with z hz1 hz2
  rw [hz1, hz2]
  change rawDerivNd β (0 : Eucl n → ℝ) z = 0
  rw [rawDerivNd_zero]; rfl

theorem smoothJetLpNd_add (n : ℕ) (Ω : Set (Eucl n)) (φ ψ : SmoothCompactSupportNd n Ω) :
    smoothJetLpNd n Ω (φ.add ψ) = smoothJetLpNd n Ω φ + smoothJetLpNd n Ω ψ := by
  apply PiLp.ext
  intro β
  rw [PiLp.add_apply, smoothJetLpNd_apply, smoothJetLpNd_apply, smoothJetLpNd_apply,
    ← MemLp.toLp_add (φ.memLp_rawDeriv β) (ψ.memLp_rawDeriv β)]
  apply MemLp.toLp_congr
  filter_upwards with z
  change rawDerivNd β (φ.toFun + ψ.toFun) z = _
  rw [rawDerivNd_add β φ.smooth ψ.smooth]

theorem smoothJetLpNd_smul (n : ℕ) (Ω : Set (Eucl n)) (c : ℝ) (φ : SmoothCompactSupportNd n Ω) :
    smoothJetLpNd n Ω (φ.smul c) = c • smoothJetLpNd n Ω φ := by
  apply PiLp.ext
  intro β
  rw [PiLp.smul_apply, smoothJetLpNd_apply, smoothJetLpNd_apply,
    ← MemLp.toLp_const_smul c (φ.memLp_rawDeriv β)]
  apply MemLp.toLp_congr
  filter_upwards with z
  change rawDerivNd β (c • φ.toFun) z = _
  rw [rawDerivNd_smul β c φ.smooth]

/-- Dense linear subspace of smooth compactly supported 2-jets inside `JetL2Nd n Ω`. -/
noncomputable def smoothJetSubmoduleNd (n : ℕ) (Ω : Set (Eucl n)) :
    Submodule ℝ (JetL2Nd n Ω) where
  carrier := Set.range (smoothJetLpNd n Ω)
  zero_mem' := ⟨SmoothCompactSupportNd.zero n Ω, smoothJetLpNd_zero n Ω⟩
  add_mem' := by
    rintro _ _ ⟨φ, rfl⟩ ⟨ψ, rfl⟩
    exact ⟨φ.add ψ, smoothJetLpNd_add n Ω φ ψ⟩
  smul_mem' := by
    rintro c _ ⟨φ, rfl⟩
    exact ⟨φ.smul c, smoothJetLpNd_smul n Ω c φ⟩

/-- The Sobolev space $H^2_0(\Omega) := \overline{C^\infty_c(\Omega)}^{\|\cdot\|_{H^2(\Omega)}}$
in $\mathbb{R}^n$. -/
noncomputable def H2ZeroNd (n : ℕ) (Ω : Set (Eucl n)) : Submodule ℝ (JetL2Nd n Ω) :=
  (smoothJetSubmoduleNd n Ω).topologicalClosure

noncomputable instance (n : ℕ) (Ω : Set (Eucl n)) : CompleteSpace ↥(H2ZeroNd n Ω) :=
  (Submodule.isClosed_topologicalClosure (smoothJetSubmoduleNd n Ω)).completeSpace_coe


/-- Laplacian component $\sum_{i=1}^n \partial_i^2 f$ in $L^2(\Omega)$. -/
noncomputable def laplacianJetNd {n : ℕ} {Ω : Set (Eucl n)} (f : JetL2Nd n Ω) :
    Lp ℝ 2 (volume.restrict Ω) :=
  ∑ i : Fin n, f.ofLp (.hess i i)

/-- Biharmonic bilinear form $a_\Omega(f, g) = \langle \Delta f, \Delta g\rangle_{L^2(\Omega)}$. -/
noncomputable def aFormJetNd {n : ℕ} (Ω : Set (Eucl n)) (f g : JetL2Nd n Ω) : ℝ :=
  ⟪laplacianJetNd f, laplacianJetNd g⟫

/-- Denominator bilinear form $b_\Omega(f, g)$ (`∫ ∇f · ∇g` for `.buckling`, `∫ f g` for `.plate`). -/
noncomputable def bFormJetNd {n : ℕ} (Ω : Set (Eucl n)) (kind : ProblemKind) (f g : JetL2Nd n Ω) : ℝ :=
  match kind with
  | .buckling => ∑ i : Fin n, ⟪f.ofLp (.grad i), g.ofLp (.grad i)⟫
  | .plate => ⟪f.ofLp .u, g.ofLp .u⟫

/-- Biharmonic bilinear form restricted to $H^2_0(\Omega)$. -/
noncomputable def aFormH2Nd {n : ℕ} (Ω : Set (Eucl n)) (f g : H2ZeroNd n Ω) : ℝ :=
  aFormJetNd Ω f.1 g.1

/-- Denominator bilinear form restricted to $H^2_0(\Omega)$. -/
noncomputable def bFormH2Nd {n : ℕ} (Ω : Set (Eucl n)) (kind : ProblemKind) (f g : H2ZeroNd n Ω) : ℝ :=
  bFormJetNd Ω kind f.1 g.1


end TruthMines.Results.BucklingPlateRatio
