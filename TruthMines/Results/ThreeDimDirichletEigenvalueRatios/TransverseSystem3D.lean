module

public import TruthMines.Results.DirichletEigenvalueRatioBounds.RelaxedSystem

/-!
# The 29-Moment 3D Transverse-Averaged Semidefinite System $\mathcal{S}_{3\mathrm{D}}^{\mathrm{tr}}(x, t; C)$

In dimension $n = 3$, given a single target vector $\vartheta_2(\alpha) \in \mathbb{R}^3$, there exist
**two** mutually orthogonal unit directions $e_{Y_1}, e_{Y_2} \perp \vartheta_2(\alpha)$ completed to
an orthonormal triple $(e_X, e_{Y_1}, e_{Y_2})$ on $\mathbb{R}^3$. Embedding scalar $L^2(\Omega)$ slots
diagonally as $s \mapsto (s, s)$ and transverse $Y$-slots as $(Y_1 f_i, Y_2 f_i)$ and
$(\tilde\partial_{Y_1} f_i, \tilde\partial_{Y_2} f_i)$ into $\mathcal{H} = L^2(\Omega; \mathbb{R}^2)$
with normalized inner product
$$\langle\!\langle A, B \rangle\!\rangle := \frac{1}{2}\bigl(\langle A_1, B_1 \rangle_{L^2} +
  \langle A_2, B_2 \rangle_{L^2}\bigr),$$
every Gram, mixed-moment, energy, orthogonality, and Rayleigh–Ritz relation retains the exact 29-moment
schema of `TruthMines.DirichletEigenvalueRatioBounds.RelaxedSystem` **except** for the transverse
gradient trace relation ($m_{\mathrm{tr}} = n - 1 = 2$):
$$G_{ij}^{YY} = \frac{1}{2}\int_\Omega \bigl(\tilde\partial_{Y_1} f_i\,\tilde\partial_{Y_1} f_j +
  \tilde\partial_{Y_2} f_i\,\tilde\partial_{Y_2} f_j\bigr)
  = \frac{1}{2}\left(\frac{\beta_i \beta_j}{\beta_i + \beta_j - 1} M_{ij} - G_{ij}^{XX}\right).$$

Both the continuous 3D PDE side (`TransverseVariational3D.lean`) and the exact kernel certificate
engine (`TransverseBatching3D.lean`) import this single specification.
-/


@[expose] public section

set_option autoImplicit false

open TruthMines.DirichletEigenvalueRatioBounds

open TruthMines.Core.Verification

namespace TruthMines.ThreeDimDirichletEigenvalueRatios

/-- Three-dimensional transverse-averaged gradient inner-product form ($m_{\mathrm{tr}} = 2$):
for `.yAxis, .yAxis`, `G_{ij}^{YY} = (1 / 2) * (traceFactor(β, i, j) * M_{ij} - G_{ij}^{XX})`. -/
def derivForm3D {F : Type} [Field F] (beta : ℚ) (i j : ModeIdx) (a b : FrameAxis) :
    SparseAffineForm 29 F :=
  let xx : SparseAffineForm 29 F := SparseAffineForm.ofVar (idxGxx i j)
  if a ≠ b then
    SparseAffineForm.ofVar (idxGxy i j)
  else
    match a with
    | .xAxis => xx
    | .yAxis =>
      SparseAffineForm.smul ((1 / 2 : ℚ) : F)
        (SparseAffineForm.sub (SparseAffineForm.smul ((traceFactor beta i j : ℚ) : F) (massForm i j)) xx)

/-- 11-slot $\mathcal{H} = L^2(\Omega; \mathbb{R}^2)$ Gram entry form in 3D. -/
def gramSlotForm3D {F : Type} [Field F] (beta : ℚ) (x : F) :
    GramSlot → GramSlot → SparseAffineForm 29 F
  | .F i, .F j => massForm i j
  | .F i, .P j a | .P j a, .F i => SparseAffineForm.ofVar (idxX1 i j a)
  | .F _, .Q _ _ | .Q _ _, .F _ => SparseAffineForm.zero
  | .F i, .U | .U, .F i => if i.val = 0 then SparseAffineForm.zero else SparseAffineForm.ofVar idxC
  | .P i a, .P j b => SparseAffineForm.ofVar (idxX2 i j a b)
  | .P i a, .Q j b | .Q j b, .P i a =>
      if a = b then
        let coeff : ℚ := -modeExp beta j / (modeExp beta i + modeExp beta j)
        SparseAffineForm.smul (coeff : F) (massForm i j)
      else
        SparseAffineForm.zero
  | .P i a, .U | .U, .P i a => SparseAffineForm.ofVar (idxR i a)
  | .Q i a, .Q j b => derivForm3D beta i j a b
  | .Q i a, .U | .U, .Q i a =>
      if i.val = 0 then
        SparseAffineForm.smul ((1 - x) / 2) (SparseAffineForm.ofVar (idxR ⟨0, by decide⟩ a))
      else
        SparseAffineForm.smul (-1) (SparseAffineForm.ofVar (idxH a))
  | .U, .U => SparseAffineForm.ofConst 1

def gram11Entry3D {F : Type} [Field F] (beta : ℚ) (x : F) (r s : Fin 11) : SparseAffineForm 29 F :=
  gramSlotForm3D beta x (decodeGramSlot r) (decodeGramSlot s)

def grad2Entry3D {F : Type} [Field F] (beta : ℚ) (r s : Fin 2) : SparseAffineForm 29 F :=
  let m0 : ModeIdx := ⟨0, by decide⟩
  let m1 : ModeIdx := ⟨1, by decide⟩
  let axR := if r.val = 0 then FrameAxis.xAxis else FrameAxis.yAxis
  let axS := if s.val = 0 then FrameAxis.xAxis else FrameAxis.yAxis
  derivForm3D beta m0 m1 axR axS

/-- Build all affine forms of $\mathcal{S}_{3\mathrm{D}}^{\mathrm{tr}}(x, t; C)$, sharing the exact
mixed-moment block, orthogonality equations, and Rayleigh–Ritz / box inequalities of
`buildRelaxedSystem` while using `gram11Entry3D` and `grad2Entry3D`. -/
def buildTransverseSystem3D {F : Type} [Field F]
    (beta : ℚ) (alpha gamma : ℚ × ℚ) (x t : F) (C : RelaxedCell) :
    RelaxedSystemForms F :=
  let base := buildRelaxedSystem (F := F) beta alpha gamma x t C
  { gram11 := gram11Entry3D beta x
    mixed3 := base.mixed3
    grad2 := grad2Entry3D beta
    equations := base.equations
    inequalities := base.inequalities }

/-- Satisfaction of the 3D transverse-averaged moment relaxation
$\mathcal{S}_{3\mathrm{D}}^{\mathrm{tr}}(x, t; C)$ by a real vector `v : Fin 29 → ℝ`. -/
def SatisfiesTransverseSystem3D
    (beta : ℚ) (alpha gamma : ℚ × ℚ) (x t : ℝ) (C : RelaxedCell) (v : Fin 29 → ℝ) : Prop :=
  let sys := buildTransverseSystem3D (F := ℝ) beta alpha gamma x t C
  IsPSDMatrix 11 (fun r s => (sys.gram11 r s).eval v) ∧
  IsPSDMatrix 3 (fun r s => (sys.mixed3 r s).eval v) ∧
  IsPSDMatrix 2 (fun r s => (sys.grad2 r s).eval v) ∧
  (∀ l : Fin 3, (sys.equations l).eval v = 0) ∧
  (∀ form ∈ sys.inequalities, 0 ≤ form.eval v)

theorem derivForm3D_xAxis {F : Type} [Field F] (beta : ℚ) (i j : ModeIdx) :
    derivForm3D (F := F) beta i j .xAxis .xAxis = SparseAffineForm.ofVar (idxGxx i j) := rfl

end TruthMines.ThreeDimDirichletEigenvalueRatios
