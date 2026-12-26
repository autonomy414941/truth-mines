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

/-!
# Statement Vocabulary: Concrete Planar Sobolev Space `H2Zero` and Bilinear Forms

Declares `ProblemKind`, `DerivOrder`, `smoothOrder`, `dx`, `dy`, `rawDeriv`,
`SmoothCompactSupport`, `JetL2`, `smoothJetLp`, `smoothJetSubmodule`, `H2Zero`,
`aFormJet`, `bFormJet`, `aFormH2`, and `bFormH2`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.BucklingPlateRatio

open MeasureTheory
open scoped RealInnerProductSpace

/-- The two fourth-order planar eigenvalue problems:
`buckling` (`Δ² u = -Λ Δ u`) and `plate` (`Δ² u = Γ u`), both posed on `H²₀(Ω)`. -/
inductive ProblemKind where
  | buckling
  | plate
  deriving DecidableEq, Repr

/-- Partial derivative orders up to second order in two variables `(x, y)`, ordered identically to
`ORDERS = ((0,0), (1,0), (0,1), (2,0), (1,1), (0,2))` in `moment_forms.py`. -/
inductive DerivOrder where
  | u
  | ux
  | uy
  | uxx
  | uxy
  | uyy
  deriving DecidableEq, Repr

/-- Smoothness order $C^\infty$ (`((⊤ : ℕ∞) : WithTop ℕ∞)`, distinct from real-analytic `⊤`). -/
abbrev smoothOrder : WithTop ℕ∞ := ((⊤ : ℕ∞) : WithTop ℕ∞)

theorem smoothOrder_add_one_le : smoothOrder + 1 ≤ smoothOrder := by
  change (((⊤ : ℕ∞) + 1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
  simp

theorem smoothOrder_ne_zero : smoothOrder ≠ 0 := by
  simp [smoothOrder]

theorem minSmoothness_two_le_smoothOrder : minSmoothness ℝ 2 ≤ smoothOrder := by
  simp [smoothOrder]

/-! ### Planar partial derivatives `dx`, `dy`, Schwarz symmetry, and compact support -/

/-- First partial derivative $\partial_x f(z) = Df(z)(1, 0)$ on $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def dx (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  fderiv ℝ f z (1, 0)

/-- First partial derivative $\partial_y f(z) = Df(z)(0, 1)$ on $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def dy (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  fderiv ℝ f z (0, 1)

/-- Concrete partial derivative operator $\partial^\beta$ for `β : DerivOrder`. -/
noncomputable def rawDeriv : DerivOrder → (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ)
  | .u => fun f => f
  | .ux => dx
  | .uy => dy
  | .uxx => fun f => dx (dx f)
  | .uxy => fun f => dy (dx f)
  | .uyy => fun f => dy (dy f)

theorem contDiff_dx {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ smoothOrder f) :
    ContDiff ℝ smoothOrder (dx f) :=
  (hf.fderiv_right (m := smoothOrder) smoothOrder_add_one_le).clm_apply contDiff_const

theorem contDiff_dy {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ smoothOrder f) :
    ContDiff ℝ smoothOrder (dy f) :=
  (hf.fderiv_right (m := smoothOrder) smoothOrder_add_one_le).clm_apply contDiff_const

theorem contDiff_rawDeriv (β : DerivOrder) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ smoothOrder f) :
    ContDiff ℝ smoothOrder (rawDeriv β f) := by
  cases β with
  | u => exact hf
  | ux => exact contDiff_dx hf
  | uy => exact contDiff_dy hf
  | uxx => exact contDiff_dx (contDiff_dx hf)
  | uxy => exact contDiff_dy (contDiff_dx hf)
  | uyy => exact contDiff_dy (contDiff_dy hf)

theorem differentiable_of_smooth {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ smoothOrder f) :
    Differentiable ℝ f :=
  hf.differentiable smoothOrder_ne_zero

theorem dx_zero : dx (0 : ℝ × ℝ → ℝ) = 0 := by
  funext z; simp [dx]

theorem dy_zero : dy (0 : ℝ × ℝ → ℝ) = 0 := by
  funext z; simp [dy]

theorem rawDeriv_zero (β : DerivOrder) : rawDeriv β (0 : ℝ × ℝ → ℝ) = 0 := by
  cases β <;> simp [rawDeriv, dx_zero, dy_zero]

theorem dx_add {f g : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    dx (fun z => f z + g z) = fun z => dx f z + dx g z := by
  funext z
  change fderiv ℝ (f + g) z (1, 0) = _
  rw [fderiv_add (hf z) (hg z)]
  rfl

theorem dy_add {f g : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    dy (fun z => f z + g z) = fun z => dy f z + dy g z := by
  funext z
  change fderiv ℝ (f + g) z (0, 1) = _
  rw [fderiv_add (hf z) (hg z)]
  rfl

theorem rawDeriv_add (β : DerivOrder) {f g : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ smoothOrder f) (hg : ContDiff ℝ smoothOrder g) :
    rawDeriv β (f + g) = rawDeriv β f + rawDeriv β g := by
  have hdf := differentiable_of_smooth hf
  have hdg := differentiable_of_smooth hg
  have hdfx := differentiable_of_smooth (contDiff_dx hf)
  have hdgx := differentiable_of_smooth (contDiff_dx hg)
  have hdfy := differentiable_of_smooth (contDiff_dy hf)
  have hdgy := differentiable_of_smooth (contDiff_dy hg)
  cases β with
  | u => rfl
  | ux => exact dx_add hdf hdg
  | uy => exact dy_add hdf hdg
  | uxx =>
    change dx (dx (fun z => f z + g z)) = _
    rw [dx_add hdf hdg, dx_add hdfx hdgx]; rfl
  | uxy =>
    change dy (dx (fun z => f z + g z)) = _
    rw [dx_add hdf hdg, dy_add hdfx hdgx]; rfl
  | uyy =>
    change dy (dy (fun z => f z + g z)) = _
    rw [dy_add hdf hdg, dy_add hdfy hdgy]; rfl

theorem dx_const_smul (c : ℝ) {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) :
    dx (c • f) = c • dx f := by
  funext z
  simp [dx, fderiv_const_smul (hf z)]

theorem dy_const_smul (c : ℝ) {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) :
    dy (c • f) = c • dy f := by
  funext z
  simp [dy, fderiv_const_smul (hf z)]

theorem dx_const_mul (c : ℝ) {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) :
    dx (fun z => c * f z) = fun z => c * dx f z :=
  dx_const_smul c hf

theorem dy_const_mul (c : ℝ) {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) :
    dy (fun z => c * f z) = fun z => c * dy f z :=
  dy_const_smul c hf

theorem rawDeriv_smul (β : DerivOrder) (c : ℝ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ smoothOrder f) :
    rawDeriv β (c • f) = c • rawDeriv β f := by
  have hdf := differentiable_of_smooth hf
  have hdfx := differentiable_of_smooth (contDiff_dx hf)
  have hdfy := differentiable_of_smooth (contDiff_dy hf)
  cases β with
  | u => rfl
  | ux => exact dx_const_smul c hdf
  | uy => exact dy_const_smul c hdf
  | uxx => simp only [rawDeriv, dx_const_smul c hdf, dx_const_smul c hdfx]
  | uxy => simp only [rawDeriv, dx_const_smul c hdf, dy_const_smul c hdfx]
  | uyy => simp only [rawDeriv, dy_const_smul c hdf, dy_const_smul c hdfy]


theorem apply_eq_zero_of_nmem_tsupport {α : Type*} [TopologicalSpace α] {f : α → ℝ} {x : α}
    (hx : x ∉ tsupport f) : f x = 0 := by
  by_contra hne
  exact hx (subset_tsupport f hne)

theorem tsupport_mul_left_subset (f g : ℝ × ℝ → ℝ) :
    tsupport (fun z => f z * g z) ⊆ tsupport f := by
  refine closure_minimal ?_ (isClosed_tsupport f)
  intro z hz
  exact subset_tsupport f (left_ne_zero_of_mul hz)

theorem tsupport_mul_right_subset (f g : ℝ × ℝ → ℝ) :
    tsupport (fun z => f z * g z) ⊆ tsupport g := by
  refine closure_minimal ?_ (isClosed_tsupport g)
  intro z hz
  exact subset_tsupport g (right_ne_zero_of_mul hz)

theorem fderiv_eq_zero_outside_tsupport {f : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (hz : z ∉ tsupport f) :
    fderiv ℝ f z = 0 := by
  have hev : f =ᶠ[nhds z] (0 : ℝ × ℝ → ℝ) := by
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨(tsupport f)ᶜ, (isClosed_tsupport f).isOpen_compl.mem_nhds hz, ?_⟩
    intro w hw
    exact apply_eq_zero_of_nmem_tsupport hw
  have h0 : HasFDerivAt f (0 : (ℝ × ℝ) →L[ℝ] ℝ) z :=
    (hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq hev
  exact h0.fderiv

theorem tsupport_dx_subset (f : ℝ × ℝ → ℝ) : tsupport (dx f) ⊆ tsupport f := by
  refine closure_minimal ?_ (isClosed_tsupport f)
  intro z hz
  by_contra hnot
  apply hz
  simp [dx, fderiv_eq_zero_outside_tsupport hnot]

theorem tsupport_dy_subset (f : ℝ × ℝ → ℝ) : tsupport (dy f) ⊆ tsupport f := by
  refine closure_minimal ?_ (isClosed_tsupport f)
  intro z hz
  by_contra hnot
  apply hz
  simp [dy, fderiv_eq_zero_outside_tsupport hnot]

theorem tsupport_rawDeriv_subset (β : DerivOrder) (f : ℝ × ℝ → ℝ) :
    tsupport (rawDeriv β f) ⊆ tsupport f := by
  cases β with
  | u => exact Set.Subset.rfl
  | ux => exact tsupport_dx_subset f
  | uy => exact tsupport_dy_subset f
  | uxx => exact (tsupport_dx_subset _).trans (tsupport_dx_subset f)
  | uxy => exact (tsupport_dy_subset _).trans (tsupport_dx_subset f)
  | uyy => exact (tsupport_dy_subset _).trans (tsupport_dy_subset f)

theorem hasCompactSupport_dx {f : ℝ × ℝ → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (dx f) :=
  HasCompactSupport.of_support_subset_isCompact hf
    ((subset_tsupport (dx f)).trans (tsupport_dx_subset f))

theorem hasCompactSupport_dy {f : ℝ × ℝ → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (dy f) :=
  HasCompactSupport.of_support_subset_isCompact hf
    ((subset_tsupport (dy f)).trans (tsupport_dy_subset f))

theorem hasCompactSupport_rawDeriv (β : DerivOrder) {f : ℝ × ℝ → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (rawDeriv β f) :=
  HasCompactSupport.of_support_subset_isCompact hf
    ((subset_tsupport (rawDeriv β f)).trans (tsupport_rawDeriv_subset β f))

/-! ### 1D Cauchy–Schwarz and Fubini + 1D FTC compact-support zero-integral identities -/

/-- Smooth test function $\varphi \in C^\infty_c(\Omega)$ whose closed support lies inside $\Omega$. -/
structure SmoothCompactSupport (Ω : Set (ℝ × ℝ)) where
  toFun : ℝ × ℝ → ℝ
  smooth : ContDiff ℝ smoothOrder toFun
  compactSupport : HasCompactSupport toFun
  tsupport_subset : tsupport toFun ⊆ Ω

namespace SmoothCompactSupport

def zero (Ω : Set (ℝ × ℝ)) : SmoothCompactSupport Ω where
  toFun := 0
  smooth := contDiff_const
  compactSupport := HasCompactSupport.zero
  tsupport_subset := by simp

def add {Ω : Set (ℝ × ℝ)} (φ ψ : SmoothCompactSupport Ω) : SmoothCompactSupport Ω where
  toFun := φ.toFun + ψ.toFun
  smooth := φ.smooth.add ψ.smooth
  compactSupport := φ.compactSupport.add ψ.compactSupport
  tsupport_subset := (tsupport_add φ.toFun ψ.toFun).trans (Set.union_subset φ.tsupport_subset ψ.tsupport_subset)

def smul {Ω : Set (ℝ × ℝ)} (c : ℝ) (φ : SmoothCompactSupport Ω) : SmoothCompactSupport Ω where
  toFun := c • φ.toFun
  smooth := contDiff_const.smul φ.smooth
  compactSupport := φ.compactSupport.smul_left
  tsupport_subset := (tsupport_smul_subset_right (fun _ : ℝ × ℝ => c) φ.toFun).trans φ.tsupport_subset

/-- Apply $\partial_x$ to $\varphi \in C^\infty_c(\Omega)$, staying in $C^\infty_c(\Omega)$. -/
noncomputable def derivX {Ω : Set (ℝ × ℝ)} (φ : SmoothCompactSupport Ω) : SmoothCompactSupport Ω where
  toFun := dx φ.toFun
  smooth := contDiff_dx φ.smooth
  compactSupport := hasCompactSupport_dx φ.compactSupport
  tsupport_subset := (tsupport_dx_subset φ.toFun).trans φ.tsupport_subset

/-- Apply $\partial_y$ to $\varphi \in C^\infty_c(\Omega)$, staying in $C^\infty_c(\Omega)$. -/
noncomputable def derivY {Ω : Set (ℝ × ℝ)} (φ : SmoothCompactSupport Ω) : SmoothCompactSupport Ω where
  toFun := dy φ.toFun
  smooth := contDiff_dy φ.smooth
  compactSupport := hasCompactSupport_dy φ.compactSupport
  tsupport_subset := (tsupport_dy_subset φ.toFun).trans φ.tsupport_subset

/-- Multiply $\varphi \in C^\infty_c(\Omega)$ by any smooth function $w \in C^\infty(\mathbb{R}^2)$. -/
def mulSmooth {Ω : Set (ℝ × ℝ)} {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ smoothOrder w)
    (φ : SmoothCompactSupport Ω) : SmoothCompactSupport Ω where
  toFun := fun z => w z * φ.toFun z
  smooth := hw.mul φ.smooth
  compactSupport := φ.compactSupport.mul_left
  tsupport_subset := (tsupport_mul_right_subset w φ.toFun).trans φ.tsupport_subset

theorem memLp_rawDeriv {Ω : Set (ℝ × ℝ)} (φ : SmoothCompactSupport Ω) (β : DerivOrder) :
    MemLp (rawDeriv β φ.toFun) 2 (volume.restrict Ω) :=
  ((contDiff_rawDeriv β φ.smooth).continuous.memLp_of_hasCompactSupport
    (hasCompactSupport_rawDeriv β φ.compactSupport)).restrict Ω

end SmoothCompactSupport

instance : Fintype DerivOrder where
  elems := {.u, .ux, .uy, .uxx, .uxy, .uyy}
  complete := fun x => by cases x <;> decide

/-- Ambient complete real Hilbert space $L^2(\Omega)^6$ of 2-jets on $\Omega$. -/
abbrev JetL2 (Ω : Set (ℝ × ℝ)) : Type :=
  PiLp 2 (fun _ : DerivOrder => Lp ℝ 2 (volume.restrict Ω))

/-- Map $\varphi \in C^\infty_c(\Omega)$ to its concrete 2-jet in `JetL2 Ω`. -/
noncomputable def smoothJetLp (Ω : Set (ℝ × ℝ)) (φ : SmoothCompactSupport Ω) : JetL2 Ω :=
  WithLp.toLp 2 (fun β : DerivOrder => (φ.memLp_rawDeriv β).toLp (rawDeriv β φ.toFun))

theorem smoothJetLp_apply (Ω : Set (ℝ × ℝ)) (φ : SmoothCompactSupport Ω) (β : DerivOrder) :
    (smoothJetLp Ω φ).ofLp β = (φ.memLp_rawDeriv β).toLp (rawDeriv β φ.toFun) :=
  rfl

theorem smoothJetLp_zero (Ω : Set (ℝ × ℝ)) :
    smoothJetLp Ω (SmoothCompactSupport.zero Ω) = 0 := by
  apply PiLp.ext
  intro β
  rw [PiLp.zero_apply, smoothJetLp_apply, Lp.ext_iff]
  filter_upwards [((SmoothCompactSupport.zero Ω).memLp_rawDeriv β).coeFn_toLp,
    Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with z hz1 hz2
  rw [hz1, hz2]
  change rawDeriv β (0 : ℝ × ℝ → ℝ) z = 0
  rw [rawDeriv_zero]; rfl

theorem smoothJetLp_add (Ω : Set (ℝ × ℝ)) (φ ψ : SmoothCompactSupport Ω) :
    smoothJetLp Ω (φ.add ψ) = smoothJetLp Ω φ + smoothJetLp Ω ψ := by
  apply PiLp.ext
  intro β
  rw [PiLp.add_apply, smoothJetLp_apply, smoothJetLp_apply, smoothJetLp_apply,
    ← MemLp.toLp_add (φ.memLp_rawDeriv β) (ψ.memLp_rawDeriv β)]
  apply MemLp.toLp_congr
  filter_upwards with z
  change rawDeriv β (φ.toFun + ψ.toFun) z = _
  rw [rawDeriv_add β φ.smooth ψ.smooth]

theorem smoothJetLp_smul (Ω : Set (ℝ × ℝ)) (c : ℝ) (φ : SmoothCompactSupport Ω) :
    smoothJetLp Ω (φ.smul c) = c • smoothJetLp Ω φ := by
  apply PiLp.ext
  intro β
  rw [PiLp.smul_apply, smoothJetLp_apply, smoothJetLp_apply,
    ← MemLp.toLp_const_smul c (φ.memLp_rawDeriv β)]
  apply MemLp.toLp_congr
  filter_upwards with z
  change rawDeriv β (c • φ.toFun) z = _
  rw [rawDeriv_smul β c φ.smooth]

/-- Dense linear subspace of smooth compactly supported 2-jets inside `JetL2 Ω`. -/
noncomputable def smoothJetSubmodule (Ω : Set (ℝ × ℝ)) : Submodule ℝ (JetL2 Ω) where
  carrier := Set.range (smoothJetLp Ω)
  zero_mem' := ⟨SmoothCompactSupport.zero Ω, smoothJetLp_zero Ω⟩
  add_mem' := by
    rintro _ _ ⟨φ, rfl⟩ ⟨ψ, rfl⟩
    exact ⟨φ.add ψ, smoothJetLp_add Ω φ ψ⟩
  smul_mem' := by
    rintro c _ ⟨φ, rfl⟩
    exact ⟨φ.smul c, smoothJetLp_smul Ω c φ⟩

/-- The Sobolev space $H^2_0(\Omega) := \overline{C^\infty_c(\Omega)}^{\|\cdot\|_{H^2(\Omega)}}$,
realized directly as the topological closure of `smoothJetSubmodule Ω` inside `JetL2 Ω`. -/
noncomputable def H2Zero (Ω : Set (ℝ × ℝ)) : Submodule ℝ (JetL2 Ω) :=
  (smoothJetSubmodule Ω).topologicalClosure

noncomputable instance (Ω : Set (ℝ × ℝ)) : CompleteSpace ↥(H2Zero Ω) :=
  (Submodule.isClosed_topologicalClosure (smoothJetSubmodule Ω)).completeSpace_coe


/-- Biharmonic bilinear form $a_\Omega(f, g) = \langle f_{xx} + f_{yy}, g_{xx} + g_{yy}\rangle_{L^2(\Omega)}$. -/
noncomputable def aFormJet (Ω : Set (ℝ × ℝ)) (f g : JetL2 Ω) : ℝ :=
  ⟪f.ofLp .uxx + f.ofLp .uyy, g.ofLp .uxx + g.ofLp .uyy⟫

/-- Denominator bilinear form $b_\Omega(f, g)$ (`∫ ∇f · ∇g` for `.buckling`, `∫ f g` for `.plate`). -/
noncomputable def bFormJet (Ω : Set (ℝ × ℝ)) (kind : ProblemKind) (f g : JetL2 Ω) : ℝ :=
  match kind with
  | .buckling => ⟪f.ofLp .ux, g.ofLp .ux⟫ + ⟪f.ofLp .uy, g.ofLp .uy⟫
  | .plate => ⟪f.ofLp .u, g.ofLp .u⟫

/-- Biharmonic bilinear form restricted to $H^2_0(\Omega)$. -/
noncomputable def aFormH2 (Ω : Set (ℝ × ℝ)) (f g : H2Zero Ω) : ℝ :=
  aFormJet Ω f.1 g.1

/-- Denominator bilinear form restricted to $H^2_0(\Omega)$. -/
noncomputable def bFormH2 (Ω : Set (ℝ × ℝ)) (kind : ProblemKind) (f g : H2Zero Ω) : ℝ :=
  bFormJet Ω kind f.1 g.1


end TruthMines.Results.BucklingPlateRatio
