import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Basic
import Mathlib.Topology.MetricSpace.Closeds

/-!
# Locally Perturbed Laurent Operators and Their Finite Sections

Definitions following Böttcher, Embree and Lindner (BEL), *Spectral approximation of banded
Laurent matrices with localized random perturbations*:

* `Ell2` is `ℓ²(ℤ)` with complex entries, and `translate k` is the bilateral shift by `k`,
  `(translate k v) i = v (i - k)`.
* For a Laurent polynomial symbol `a : ℤ →₀ ℂ`, `laurentOp a = a(S) = ∑ₖ aₖ Sᵏ` is the banded
  Laurent operator with matrix entries `a(S)_{p,q} = a_{p-q}`.
* `defectOp K` is the finite-support perturbation with matrix `K` placed on the sites
  `0, …, m - 1` of `ℤ`.
* `symbol a z = ∑ₖ aₖ zᵏ` and `symbolCurve a` is the image of the unit circle.
* `toeplitzSection a n` is the `n × n` Toeplitz section `T_n(a)`, `circulantSection a n` is the
  periodic (ring) section `C_n(a)`, and `ringSection a K n = C_n(a) + P_n K P_n`, whose spectrum is
  BEL's `E_n`.
* `boundaryAdjoined G X = (X ∩ G) ∪ ∂G` is BEL's `B_G(X)`.
* `HausdorffTendsto X L` says that the sets `X n` are eventually nonempty compact sets converging
  to the nonempty compact set `L` in the Hausdorff metric.
-/

set_option autoImplicit false

open scoped ENNReal
open Filter Topology

namespace TruthMines.LaurentLocalPerturbations

/-! ## The sequence space and the bilateral shift -/

/-- The Hilbert space `ℓ²(ℤ)` of square-summable complex bilateral sequences. -/
abbrev Ell2 : Type := lp (fun _ : ℤ => ℂ) 2

theorem two_toReal_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

theorem memℓp_two_iff (f : ∀ _ : ℤ, ℂ) : Memℓp f 2 ↔ Summable fun i => ‖f i‖ ^ 2 := by
  rw [memℓp_gen_iff two_toReal_pos]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]

/-- The shifted sequence `i ↦ v (i - k)` as an element of `ℓ²(ℤ)`. -/
def translateFun (k : ℤ) (v : Ell2) : Ell2 :=
  ⟨fun i => v (i - k), by
    have hv : Summable fun i => ‖v i‖ ^ 2 := (memℓp_two_iff _).1 (lp.memℓp v)
    exact (memℓp_two_iff _).2
      ((Equiv.subRight k).summable_iff.2 hv : Summable ((fun i => ‖v i‖ ^ 2) ∘ Equiv.subRight k))⟩

theorem translateFun_apply (k : ℤ) (v : Ell2) (i : ℤ) : translateFun k v i = v (i - k) := rfl

theorem norm_translateFun (k : ℤ) (v : Ell2) : ‖translateFun k v‖ = ‖v‖ := by
  rw [lp.norm_eq_tsum_rpow two_toReal_pos, lp.norm_eq_tsum_rpow two_toReal_pos]
  congr 1
  exact (Equiv.subRight k).tsum_eq (fun i => ‖v i‖ ^ (2 : ℝ≥0∞).toReal)

/-- The bilateral shift by `k` on `ℓ²(ℤ)`: `(translate k v) i = v (i - k)`. -/
noncomputable def translate (k : ℤ) : Ell2 →L[ℂ] Ell2 :=
  LinearMap.mkContinuous
    { toFun := translateFun k
      map_add' := fun v w => lp.ext (funext fun i => rfl)
      map_smul' := fun c v => lp.ext (funext fun i => rfl) }
    1 (fun v => by rw [one_mul]; exact (norm_translateFun k v).le)

@[simp] theorem translate_apply (k : ℤ) (v : Ell2) (i : ℤ) : translate k v i = v (i - k) := rfl

/-! ## Laurent operators and finite-support defects -/

/-- The Laurent operator `a(S) = ∑ₖ aₖ Sᵏ` of a Laurent polynomial symbol `a`; its matrix entries
are `a(S)_{p,q} = a_{p-q}`. -/
noncomputable def laurentOp (a : ℤ →₀ ℂ) : Ell2 →L[ℂ] Ell2 :=
  a.sum fun k c => c • translate k

theorem laurentOp_apply (a : ℤ →₀ ℂ) (v : Ell2) (i : ℤ) :
    laurentOp a v i = a.sum fun k c => c * v (i - k) := by
  unfold laurentOp Finsupp.sum
  rw [sum_apply, lp.coeFn_sum, Finset.sum_apply]
  rfl

/-- The finite-support perturbation with matrix `K` on the sites `0, …, m - 1` of `ℤ`:
`(defectOp K v) s = ∑_{i,j} [s = i] K_{ij} v_j`. -/
noncomputable def defectOp {m : ℕ} (K : Matrix (Fin m) (Fin m) ℂ) : Ell2 →L[ℂ] Ell2 :=
  ∑ i : Fin m, ∑ j : Fin m,
    K i j • (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 ((j : ℕ) : ℤ)).smulRight
      (lp.single 2 ((i : ℕ) : ℤ) (1 : ℂ))

theorem defectOp_apply {m : ℕ} (K : Matrix (Fin m) (Fin m) ℂ) (v : Ell2) (s : ℤ) :
    defectOp K v s =
      ∑ i : Fin m, ∑ j : Fin m, if s = ((i : ℕ) : ℤ) then K i j * v ((j : ℕ) : ℤ) else 0 := by
  unfold defectOp
  rw [sum_apply, lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_apply, lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_apply, lp.coeFn_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, lp.coeFn_smul, Pi.smul_apply, lp.single_apply]
  change K i j • (v ((j : ℕ) : ℤ) • Pi.single (M := fun _ : ℤ => ℂ) ((i : ℕ) : ℤ) 1 s) = _
  by_cases hs : s = ((i : ℕ) : ℤ)
  · subst hs; simp
  · simp [hs]

/-! ## Symbol and symbol curve -/

/-- The symbol `a(z) = ∑ₖ aₖ zᵏ` of a Laurent polynomial. -/
noncomputable def symbol (a : ℤ →₀ ℂ) (z : ℂ) : ℂ :=
  a.sum fun k c => c * z ^ k

/-- The symbol curve `Γ = a(𝕋)`, the image of the unit circle under the symbol. -/
def symbolCurve (a : ℤ →₀ ℂ) : Set ℂ :=
  symbol a '' Metric.sphere (0 : ℂ) 1

/-! ## Finite sections -/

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

/-! ## Boundary-adjoined sets and Hausdorff limits -/

/-- BEL's boundary-adjoined set `B_G(X) = (X ∩ G) ∪ ∂G`. -/
def boundaryAdjoined (G X : Set ℂ) : Set ℂ :=
  (X ∩ G) ∪ frontier G

/-- `X n → L` in the Hausdorff metric: the sets `X n` are eventually nonempty compact sets, `L` is
a nonempty compact set, and the sequence converges to `L` in `NonemptyCompacts ℂ` (whose metric is
the Hausdorff distance). -/
def HausdorffTendsto (X : ℕ → Set ℂ) (L : Set ℂ) : Prop :=
  ∃ (Y : ℕ → TopologicalSpace.NonemptyCompacts ℂ) (M : TopologicalSpace.NonemptyCompacts ℂ),
    (∀ᶠ n in atTop, (Y n : Set ℂ) = X n) ∧ (M : Set ℂ) = L ∧ Tendsto Y atTop (𝓝 M)

/-- Hausdorff limits are unique. -/
theorem HausdorffTendsto.unique {X : ℕ → Set ℂ} {L₁ L₂ : Set ℂ}
    (h₁ : HausdorffTendsto X L₁) (h₂ : HausdorffTendsto X L₂) : L₁ = L₂ := by
  obtain ⟨Y₁, M₁, hY₁, rfl, hT₁⟩ := h₁
  obtain ⟨Y₂, M₂, hY₂, rfl, hT₂⟩ := h₂
  have hEq : Y₁ =ᶠ[atTop] Y₂ := by
    filter_upwards [hY₁, hY₂] with n h1 h2
    exact TopologicalSpace.NonemptyCompacts.ext (h1.trans h2.symm)
  rw [tendsto_nhds_unique (hT₁.congr' hEq) hT₂]

/-- A sufficient criterion for Hausdorff convergence: eventually `X n` is a nonempty compact subset
of `L` that is `ε n`-dense in `L`, with `ε n → 0`. -/
theorem hausdorffTendsto_of_approx {X : ℕ → Set ℂ} {L : Set ℂ} (hL : IsCompact L)
    (hLne : L.Nonempty) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hX : ∀ᶠ n in atTop, IsCompact (X n) ∧ (X n).Nonempty ∧ X n ⊆ L ∧
      ∀ x ∈ L, ∃ y ∈ X n, dist x y ≤ ε n) :
    HausdorffTendsto X L := by
  classical
  let M : TopologicalSpace.NonemptyCompacts ℂ := ⟨⟨L, hL⟩, hLne⟩
  let Y : ℕ → TopologicalSpace.NonemptyCompacts ℂ := fun n =>
    if h : IsCompact (X n) ∧ (X n).Nonempty then ⟨⟨X n, h.1⟩, h.2⟩ else M
  have hYeq : ∀ n, IsCompact (X n) ∧ (X n).Nonempty → (Y n : Set ℂ) = X n := by
    intro n h
    simp only [Y, h.1, h.2, and_self, ↓reduceDIte]
    rfl
  refine ⟨Y, M, ?_, rfl, ?_⟩
  · filter_upwards [hX] with n hn
    exact hYeq n ⟨hn.1, hn.2.1⟩
  · rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hε
    filter_upwards [hX] with n ⟨hc, hne, hsub, hdense⟩
    obtain ⟨x₀, hx₀⟩ := hLne
    obtain ⟨y₀, -, hy₀⟩ := hdense x₀ hx₀
    have hε0 : 0 ≤ ε n := le_trans dist_nonneg hy₀
    rw [TopologicalSpace.NonemptyCompacts.dist_eq, hYeq n ⟨hc, hne⟩]
    refine Metric.hausdorffDist_le_of_mem_dist hε0 ?_ ?_
    · intro y hy
      exact ⟨y, hsub hy, by rw [dist_self]; exact hε0⟩
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := hdense x hx
      exact ⟨y, hy, hxy⟩

/-! ## The counterexample data -/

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

end TruthMines.LaurentLocalPerturbations
