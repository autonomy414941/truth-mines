module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Closeds

/-!
# Statements for Locally Perturbed Laurent Operators (`BEL` Conjecture 7.4 Counterexample)

Definitions and headline counterexample statement refuting the first equality of Conjecture 7.4 of
Böttcher, Embree and Lindner (BEL), *Spectral approximation of banded Laurent matrices with
localized random perturbations*, for `a(z) = z + z⁻¹ / 4` and the finite-support defect
`isolatingDefect`.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal
open Filter Topology

namespace TruthMines.Results.LaurentLocalPerturbations

/-- The Hilbert space `ℓ²(ℤ)` of square-summable complex bilateral sequences. -/
abbrev Ell2 : Type := lp (fun _ : ℤ => ℂ) 2

/-- The shifted sequence `i ↦ v (i - k)` as an element of `ℓ²(ℤ)`. -/
def translateFun (k : ℤ) (v : Ell2) : Ell2 :=
  ⟨fun i => v (i - k), by
    have htwo : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    have hv : Summable fun i => ‖v i‖ ^ 2 := by
      have h := (memℓp_gen_iff htwo).1 (lp.memℓp v)
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h
    have hshift : Summable fun i => ‖v (i - k)‖ ^ 2 :=
      ((Equiv.subRight k).summable_iff.2 hv :
        Summable ((fun i => ‖v i‖ ^ 2) ∘ Equiv.subRight k))
    refine (memℓp_gen_iff htwo).2 ?_
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hshift⟩

/-- The bilateral shift by `k` on `ℓ²(ℤ)`: `(translate k v) i = v (i - k)`. -/
noncomputable def translate (k : ℤ) : Ell2 →L[ℂ] Ell2 :=
  LinearMap.mkContinuous
    { toFun := translateFun k
      map_add' := fun _ _ => lp.ext (funext fun _ => rfl)
      map_smul' := fun _ _ => lp.ext (funext fun _ => rfl) }
    1 (fun v => by
      rw [one_mul]
      have htwo : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      have hnorm : ‖translateFun k v‖ = ‖v‖ := by
        rw [lp.norm_eq_tsum_rpow htwo, lp.norm_eq_tsum_rpow htwo]
        congr 1
        exact (Equiv.subRight k).tsum_eq (fun i => ‖v i‖ ^ (2 : ℝ≥0∞).toReal)
      exact hnorm.le)

/-- The Laurent operator `a(S) = ∑ₖ aₖ Sᵏ` of a Laurent polynomial symbol `a`; its matrix entries
are `a(S)_{p,q} = a_{p-q}`. -/
noncomputable def laurentOp (a : ℤ →₀ ℂ) : Ell2 →L[ℂ] Ell2 :=
  a.sum fun k c => c • translate k

/-- The finite-support perturbation with matrix `K` on the sites `0, …, m - 1` of `ℤ`:
`(defectOp K v) s = ∑_{i,j} [s = i] K_{ij} v_j`. -/
noncomputable def defectOp {m : ℕ} (K : Matrix (Fin m) (Fin m) ℂ) : Ell2 →L[ℂ] Ell2 :=
  ∑ i : Fin m, ∑ j : Fin m,
    K i j • (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 ((j : ℕ) : ℤ)).smulRight
      (lp.single 2 ((i : ℕ) : ℤ) (1 : ℂ))

/-- The symbol `a(z) = ∑ₖ aₖ zᵏ` of a Laurent polynomial. -/
noncomputable def symbol (a : ℤ →₀ ℂ) (z : ℂ) : ℂ :=
  a.sum fun k c => c * z ^ k

/-- The symbol curve `Γ = a(𝕋)`, the image of the unit circle under the symbol. -/
def symbolCurve (a : ℤ →₀ ℂ) : Set ℂ :=
  symbol a '' Metric.sphere (0 : ℂ) 1

/-- The `n × n` Toeplitz section `T_n(a)` with entries `a_{p-q}`. -/
def toeplitzSection (a : ℤ →₀ ℂ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun p q => a (((p : ℕ) : ℤ) - ((q : ℕ) : ℤ))

/-- The `n × n` periodic (circulant) section `C_n(a)`: the entry `(p, q)` collects every
coefficient `aₖ` with `p - q ≡ k (mod n)`. -/
noncomputable def circulantSection (a : ℤ →₀ ℂ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun p q =>
    a.sum fun k c => if (n : ℤ) ∣ ((p : ℕ) : ℤ) - ((q : ℕ) : ℤ) - k then c else 0

/-- The compression `P_n K P_n` of the defect matrix `K` (on the sites `0, …, m - 1`) to the
sites `0, …, n - 1`. -/
def compressDefect {m : ℕ} (K : Matrix (Fin m) (Fin m) ℂ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun p q =>
    if h : (p : ℕ) < m ∧ (q : ℕ) < m then K ⟨p, h.1⟩ ⟨q, h.2⟩ else 0

/-- The perturbed periodic section `C_n(a) + P_n K P_n`; its spectrum is BEL's `E_n`. -/
noncomputable def ringSection (a : ℤ →₀ ℂ) {m : ℕ} (K : Matrix (Fin m) (Fin m) ℂ) (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ :=
  circulantSection a n + compressDefect K n

/-- BEL's boundary-adjoined set `B_G(X) = (X ∩ G) ∪ ∂G`. -/
def boundaryAdjoined (G X : Set ℂ) : Set ℂ :=
  (X ∩ G) ∪ frontier G

/-- `X n → L` in the Hausdorff metric: the sets `X n` are eventually nonempty compact sets, `L` is
a nonempty compact set, and the sequence converges to `L` in `NonemptyCompacts ℂ` (whose metric is
the Hausdorff distance). -/
def HausdorffTendsto (X : ℕ → Set ℂ) (L : Set ℂ) : Prop :=
  ∃ (Y : ℕ → TopologicalSpace.NonemptyCompacts ℂ) (M : TopologicalSpace.NonemptyCompacts ℂ),
    (∀ᶠ n in atTop, (Y n : Set ℂ) = X n) ∧ (M : Set ℂ) = L ∧ Tendsto Y atTop (𝓝 M)

/-- The tridiagonal symbol `a(z) = z + z⁻¹ / 4` (`a₁ = 1`, `a₋₁ = 1 / 4`). -/
noncomputable def ellipseSymbol : ℤ →₀ ℂ :=
  Finsupp.single 1 1 + Finsupp.single (-1) (1 / 4)

/-- Entries of `isolatingDefect`: on the sites `0, 1, 2`, it cancels the four entries of
`ellipseSymbol` coupling site `1` with sites `0` and `2` and puts the value `9 / 8` on the diagonal
at site `1`. -/
noncomputable def isolatingEntry (i j : ℕ) : ℂ :=
  if i = 1 ∧ j = 1 then 9 / 8
  else if i = j + 1 ∧ (i = 1 ∨ i = 2) then -1
  else if j = i + 1 ∧ (j = 1 ∨ j = 2) then -1 / 4
  else 0

/-- The defect on the sites `0, 1, 2` that isolates site `1` and gives it the diagonal value
`9 / 8`; as a matrix, `!![0, -1/4, 0; -1, 9/8, -1/4; 0, -1, 0]`. -/
noncomputable def isolatingDefect : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => isolatingEntry i j

/-- The real segment `[-1, 1]` as a subset of `ℂ`. -/
def realSegment : Set ℂ :=
  (fun x : ℝ => (x : ℂ)) '' Set.Icc (-1) 1

/-- **Counterexample to the First Equality of BEL Conjecture 7.4**: for `a(z) = z + z⁻¹ / 4` and
the defect `K = isolatingDefect` on the sites `0, 1, 2`, the component `G` of `ℂ \ a(𝕋)` containing
`0` is contained in the spectrum of the bilateral operator `a(S) + K` on `ℓ²(ℤ)`, the Toeplitz
sections converge to `Λ(a) = [-1, 1]`, the boundary-adjoined spectra of the perturbed periodic
sections converge to `[-1, 1] ∪ {9 / 8} ∪ ∂G`, those of the Toeplitz sections converge to
`[-1, 1] ∪ ∂G`, and therefore `lim_n B_G(E_n) ≠ lim_n B_G(σ(T_n(a)))`. -/
def Claim.bel74FirstEqualityCounterexample_proved : Prop :=
  connectedComponentIn (symbolCurve ellipseSymbol)ᶜ 0 ⊆
      spectrum ℂ (laurentOp ellipseSymbol + defectOp isolatingDefect) ∧
    HausdorffTendsto (fun n => spectrum ℂ (toeplitzSection ellipseSymbol n)) realSegment ∧
    HausdorffTendsto
      (fun n => boundaryAdjoined (connectedComponentIn (symbolCurve ellipseSymbol)ᶜ 0)
        (spectrum ℂ (ringSection ellipseSymbol isolatingDefect n)))
      ((realSegment ∪ {9 / 8}) ∪ frontier (connectedComponentIn (symbolCurve ellipseSymbol)ᶜ 0)) ∧
    HausdorffTendsto
      (fun n => boundaryAdjoined (connectedComponentIn (symbolCurve ellipseSymbol)ᶜ 0)
        (spectrum ℂ (toeplitzSection ellipseSymbol n)))
      (realSegment ∪ frontier (connectedComponentIn (symbolCurve ellipseSymbol)ᶜ 0)) ∧
    ¬ ∃ L : Set ℂ,
      HausdorffTendsto
        (fun n => boundaryAdjoined (connectedComponentIn (symbolCurve ellipseSymbol)ᶜ 0)
          (spectrum ℂ (ringSection ellipseSymbol isolatingDefect n))) L ∧
      HausdorffTendsto
        (fun n => boundaryAdjoined (connectedComponentIn (symbolCurve ellipseSymbol)ᶜ 0)
          (spectrum ℂ (toeplitzSection ellipseSymbol n))) L

end TruthMines.Results.LaurentLocalPerturbations
