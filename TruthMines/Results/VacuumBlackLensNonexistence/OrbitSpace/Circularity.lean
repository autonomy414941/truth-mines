module

public import TruthMines.Core.Geometry.Lorentzian.Basic
public import TruthMines.Core.Geometry.Lorentzian.Vacuum
public import TruthMines.Core.Geometry.Lorentzian.KillingEquation
public import TruthMines.Core.Geometry.Lorentzian.KillingTransport.Prolongation
public import TruthMines.Core.Geometry.Lorentzian.EinsteinMatter.NormalFrame
public import TruthMines.Core.Geometry.Lorentzian.EinsteinMatter.RicciSymmetry
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Five-dimensional vacuum circularity and Frobenius involutivity (§3.4)

Formalizes §3.4 of the smooth manifold-to-Weyl bridge `B1`:

1. Pure 5D Levi-Civita / Hodge-dual exterior algebra on `Fin 5`:
   - `eps5`, alternating 5-form contraction `wedge5`, and axis vanishing (`wedge5_eq_zero_of_dep`).
   - Exact 5D codifferential-divergence identity (`hodge3_extDeriv_eq_neg_div`):
     `d(★ F)_{mabc} = - ∑ d, ε_{mabcd} (∑ u, ∇_u F^{ud})`.
   - Exact traceless invariance of `ε` (`eps5_traceless_identity`) and Lie invariance of `★ F`
     under a commuting Killing field (`lie_invariance_hodge3`).
   - Exact Cartan magic derivative identity (`cartan_twist_deriv_eq_div`):
     `∂_m ((★ F)(K₀, K₁, K₂)) = - ∑ a b c d, K₀^a K₁^b K₂^c ε_{mabcd} (∑ u, ∇_u F^{ud})`.
2. Intrinsic 5D Lorentzian manifold theorems (on `TruthMines.Core.Geometry.Lorentzian`):
   - `killing_divergence_eq_neg_ricci`: from `KillingTransport.killing_second_covariant_derivative`,
     the orthonormal-frame Killing divergence equals `-ricciTensor (K p) (e d)`, hence vanishes
     in vacuum (`LorentzianMetric.IsVacuum`).
   - `killing_lie_invariance_F`: from `killing_second_covariant_derivative`, first Bianchi
     (`curvatureTensor_bianchi`), and commutation `[K_r, K_i] = 0`, the Killing 2-form `F_i`
     is Lie-invariant under `K_r`.
   - `vacuum_circularity_deriv_zero`: on any 5D vacuum Lorentzian manifold with 3 pairwise
     commuting smooth intrinsic Killing fields, the twist contraction `c_i` has zero derivative
     everywhere (`dc_i = 0`), hence is constant on connected manifolds and vanishes identically
     whenever there is an axis point (`c_i ≡ 0`, i.e. `K₀^♭ ∧ K₁^♭ ∧ K₂^♭ ∧ dK_i^♭ = 0`).
   - `frobenius_involutivity_of_circularity`: wherever the `3×3` Killing Gram matrix `G` is
     nondegenerate (`det G ≠ 0`), vanishing of `K₀^♭ ∧ K₁^♭ ∧ K₂^♭ ∧ dK_i^♭` implies that the
     orthogonal 2-plane distribution `H = {K₀, K₁, K₂}⊥` is involutive under the Lie bracket.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Bundle Filter Topology Matrix
open scoped Manifold ContDiff BigOperators

namespace TruthMines.Results.VacuumBlackLensNonexistence.OrbitSpace

noncomputable section

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.KillingTransport

/-! ## 1. Five-dimensional Levi-Civita symbol and exterior identities -/

section FiveDimAlgebra

/-- Minkowski signature diagonal in dimension 5: `η 0 = -1`, `η 1 = η 2 = η 3 = η 4 = 1`. -/
def eta5 (a : Fin 5) : ℝ := if a = 0 then -1 else 1

theorem eta5_mul_self (a : Fin 5) : eta5 a * eta5 a = 1 := by
  fin_cases a <;> simp [eta5]

theorem eta5_ne_zero (a : Fin 5) : eta5 a ≠ 0 := by
  fin_cases a <;> simp [eta5]

theorem prod_eta5 : ∏ a : Fin 5, eta5 a = -1 := by
  simp [eta5]

/-- The 5D Levi-Civita alternating symbol `ε(f) ∈ {-1, 0, 1}`. -/
def eps5 (f : Fin 5 → Fin 5) : ℝ :=
  if h : Function.Bijective f then (Equiv.Perm.sign (Equiv.ofBijective f h) : ℝ) else 0

theorem eps5_perm (σ : Equiv.Perm (Fin 5)) : eps5 σ = (Equiv.Perm.sign σ : ℝ) := by
  simp [eps5]

theorem eps5_eq_zero_of_eq (f : Fin 5 → Fin 5) {i j : Fin 5} (hij : i ≠ j) (heq : f i = f j) :
    eps5 f = 0 := by
  have hnb : ¬ Function.Bijective f := fun hb => hij (hb.1 heq)
  simp only [eps5, hnb, ↓reduceDIte]

theorem eps5_comp_swap (f : Fin 5 → Fin 5) {i j : Fin 5} (hij : i ≠ j) :
    eps5 (f ∘ Equiv.swap i j) = - eps5 f := by
  by_cases hf : Function.Bijective f
  · have hfs : Function.Bijective (f ∘ Equiv.swap i j) := hf.comp (Equiv.swap i j).bijective
    simp only [eps5, hf, hfs, ↓reduceDIte]
    have heq : Equiv.ofBijective (f ∘ Equiv.swap i j) hfs =
        (Equiv.ofBijective f hf) * (Equiv.swap i j) := by
      ext x; rfl
    rw [heq, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij]
    push_cast
    ring
  · have hfs : ¬ Function.Bijective (f ∘ Equiv.swap i j) := by
      intro h
      apply hf
      have : f = (f ∘ Equiv.swap i j) ∘ Equiv.swap i j := by
        ext x; simp
      rw [this]
      exact h.comp (Equiv.swap i j).bijective
    simp only [eps5, hf, hfs, ↓reduceDIte, neg_zero]

/-- Alternating 5-form contraction `(α₀ ∧ α₁ ∧ α₂ ∧ F)(v₀, …, v₄)`. -/
def wedge5 {V : Type*} (α₀ α₁ α₂ : V → ℝ) (F : V → V → ℝ) (v : Fin 5 → V) : ℝ :=
  ∑ σ : Equiv.Perm (Fin 5), (Equiv.Perm.sign σ : ℝ) *
    α₀ (v (σ 0)) * α₁ (v (σ 1)) * α₂ (v (σ 2)) * F (v (σ 3)) (v (σ 4))

private theorem wedge5_swap_01 {V : Type*} (α₀ α₁ α₂ : V → ℝ) (F : V → V → ℝ) (v : Fin 5 → V) :
    wedge5 α₁ α₀ α₂ F v = - wedge5 α₀ α₁ α₂ F v := by
  unfold wedge5
  rw [← Finset.sum_neg_distrib]
  refine Equiv.sum_comp (Equiv.mulRight (Equiv.swap (0 : Fin 5) (1 : Fin 5))) _ |>.symm.trans ?_
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, Equiv.Perm.sign_mul,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1)]
  have h0 : Equiv.swap (0 : Fin 5) 1 0 = 1 := Equiv.swap_apply_left 0 1
  have h1 : Equiv.swap (0 : Fin 5) 1 1 = 0 := Equiv.swap_apply_right 0 1
  have h2 : Equiv.swap (0 : Fin 5) 1 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have h3 : Equiv.swap (0 : Fin 5) 1 3 = 3 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have h4 : Equiv.swap (0 : Fin 5) 1 4 = 4 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  rw [h0, h1, h2, h3, h4]
  push_cast
  ring

private theorem wedge5_swap_02 {V : Type*} (α₀ α₁ α₂ : V → ℝ) (F : V → V → ℝ) (v : Fin 5 → V) :
    wedge5 α₂ α₁ α₀ F v = - wedge5 α₀ α₁ α₂ F v := by
  unfold wedge5
  rw [← Finset.sum_neg_distrib]
  refine Equiv.sum_comp (Equiv.mulRight (Equiv.swap (0 : Fin 5) (2 : Fin 5))) _ |>.symm.trans ?_
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, Equiv.Perm.sign_mul,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 2)]
  have h0 : Equiv.swap (0 : Fin 5) 2 0 = 2 := Equiv.swap_apply_left 0 2
  have h1 : Equiv.swap (0 : Fin 5) 2 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have h2 : Equiv.swap (0 : Fin 5) 2 2 = 0 := Equiv.swap_apply_right 0 2
  have h3 : Equiv.swap (0 : Fin 5) 2 3 = 3 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have h4 : Equiv.swap (0 : Fin 5) 2 4 = 4 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  rw [h0, h1, h2, h3, h4]
  push_cast
  ring

private theorem wedge5_self_01 {V : Type*} (α α₂ : V → ℝ) (F : V → V → ℝ) (v : Fin 5 → V) :
    wedge5 α α α₂ F v = 0 := by
  have h := wedge5_swap_01 α α α₂ F v
  linarith

private theorem wedge5_self_02 {V : Type*} (α α₁ : V → ℝ) (F : V → V → ℝ) (v : Fin 5 → V) :
    wedge5 α α₁ α F v = 0 := by
  have h := wedge5_swap_02 α α₁ α F v
  linarith

private theorem wedge5_self_12 {V : Type*} (α₀ α : V → ℝ) (F : V → V → ℝ) (v : Fin 5 → V) :
    wedge5 α₀ α α F v = 0 := by
  have h1 := wedge5_swap_01 α₀ α α F v
  have h2 := wedge5_self_02 α α₀ F v
  linarith

/-- Axis vanishing (§3.4): if the three Killing 1-forms `α₀, α₁, α₂` are linearly dependent
at a point (e.g., on any axial fixed-point set), then `α₀ ∧ α₁ ∧ α₂ ∧ F = 0`. -/
theorem wedge5_eq_zero_of_dep {V : Type*} (α₀ α₁ α₂ : V → ℝ) (F : V → V → ℝ) (v : Fin 5 → V)
    (c : Fin 3 → ℝ) (hc : c ≠ 0)
    (hdep : ∀ u, c 0 * α₀ u + c 1 * α₁ u + c 2 * α₂ u = 0) :
    wedge5 α₀ α₁ α₂ F v = 0 := by
  have hlin0 : ∀ a b : ℝ, ∀ β γ : V → ℝ,
      wedge5 (fun u => a * β u + b * γ u) α₁ α₂ F v =
        a * wedge5 β α₁ α₂ F v + b * wedge5 γ α₁ α₂ F v := by
    intro a b β γ
    unfold wedge5
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => by ring
  by_cases hc0 : c 0 ≠ 0
  · have hα0 : α₀ = fun u => (-(c 1 / c 0)) * α₁ u + (-(c 2 / c 0)) * α₂ u := by
      ext u
      have hu := hdep u
      field_simp [hc0]
      linarith
    rw [hα0, hlin0, wedge5_self_01, wedge5_self_02]
    ring
  · push Not at hc0
    by_cases hc1 : c 1 ≠ 0
    · have hα1 : α₁ = fun u => (-(c 2 / c 1)) * α₂ u := by
        ext u
        have hu := hdep u
        rw [hc0, zero_mul, zero_add] at hu
        field_simp [hc1]
        linarith
      rw [hα1]
      have hscale : wedge5 α₀ (fun u => (-(c 2 / c 1)) * α₂ u) α₂ F v =
          (-(c 2 / c 1)) * wedge5 α₀ α₂ α₂ F v := by
        unfold wedge5
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => by ring
      rw [hscale, wedge5_self_12, mul_zero]
    · push Not at hc1
      have hc2 : c 2 ≠ 0 := by
        intro h2
        apply hc
        ext i
        fin_cases i <;> assumption
      have hα2 : α₂ = fun _ => 0 := by
        ext u
        have hu := hdep u
        rw [hc0, hc1, zero_mul, zero_mul, zero_add, zero_add] at hu
        exact (mul_eq_zero.mp hu).resolve_left hc2
      rw [hα2]
      simp [wedge5]

/-- Infinitesimal unimodularity of the 5D Levi-Civita symbol: for any traceless `5×5`
matrix `B` (`∑ w, B w w = 0`) and any index tuple `f : Fin 5 → Fin 5`,
`∑ k, ∑ w, B (f k) w * eps5 (Function.update f k w) = 0`. -/
theorem eps5_traceless_identity (B : Fin 5 → Fin 5 → ℝ) (htr : ∑ w : Fin 5, B w w = 0)
    (f : Fin 5 → Fin 5) :
    ∑ k : Fin 5, ∑ w : Fin 5, B (f k) w * eps5 (Function.update f k w) = 0 := by
  by_cases hf : Function.Bijective f
  · have hterm : ∀ k : Fin 5,
        ∑ w : Fin 5, B (f k) w * eps5 (Function.update f k w) = B (f k) (f k) * eps5 f := by
      intro k
      rw [Finset.sum_eq_single (f k)]
      · simp
      · intro w _ hne
        obtain ⟨j, hj⟩ := hf.2 w
        have hjk : j ≠ k := fun h => hne (h ▸ hj.symm)
        have h0 : eps5 (Function.update f k w) = 0 :=
          eps5_eq_zero_of_eq _ hjk.symm (by simp [Function.update, hjk, hj])
        simp [h0]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hterm, ← Finset.sum_mul]
    have hsum : ∑ k : Fin 5, B (f k) (f k) = ∑ w : Fin 5, B w w :=
      Equiv.sum_comp (Equiv.ofBijective f hf) (fun w => B w w)
    rw [hsum, htr, zero_mul]
  · have hninj : ¬ Function.Injective f := fun hinj =>
      hf ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
    simp only [Function.Injective, not_forall] at hninj
    obtain ⟨i, j, hfeq, hij⟩ := hninj
    have hother : ∀ k : Fin 5, k ≠ i → k ≠ j →
        ∑ w : Fin 5, B (f k) w * eps5 (Function.update f k w) = 0 := by
      intro k hki hkj
      refine Finset.sum_eq_zero fun w _ => ?_
      have h0 : eps5 (Function.update f k w) = 0 :=
        eps5_eq_zero_of_eq _ hij (by simp [Function.update, hki.symm, hkj.symm, hfeq])
      simp [h0]
    rw [Finset.sum_eq_add i j hij (fun k _ hki => hother k hki.1 hki.2)
      (fun h => absurd (Finset.mem_univ i) h) (fun h => absurd (Finset.mem_univ j) h)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun w _ => ?_
    have hupd : Function.update f j w = (Function.update f i w) ∘ Equiv.swap i j := by
      ext x
      by_cases hxi : x = i
      · subst hxi
        simp [Function.update, hij, Ne.symm hij, hfeq]
      · by_cases hxj : x = j
        · subst hxj
          simp [Function.update]
        · simp [Function.update, hxi, hxj, Equiv.swap_apply_of_ne_of_ne hxi hxj]
    rw [hupd, eps5_comp_swap _ hij, hfeq]
    ring

/-- The 5D Hodge-dual 3-form derivative `∇_m (★ F)_{abc}` from `∇_m F^{uv}` (skew in `u, v`). -/
def hodge3Deriv (dF : Fin 5 → Fin 5 → Fin 5 → ℝ) (m a b c : Fin 5) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : Fin 5, ∑ v : Fin 5, eps5 ![u, v, a, b, c] * dF m u v

private theorem eps5_move_second_to_last (m d a b c : Fin 5) :
    eps5 ![m, d, a, b, c] = - eps5 ![m, a, b, c, d] := by
  have h1 : ![m, d, a, b, c] = (![m, a, d, b, c]) ∘ Equiv.swap (1 : Fin 5) 2 := by
    ext x; fin_cases x <;> rfl
  have h2 : ![m, a, d, b, c] = (![m, a, b, d, c]) ∘ Equiv.swap (2 : Fin 5) 3 := by
    ext x; fin_cases x <;> rfl
  have h3 : ![m, a, b, d, c] = (![m, a, b, c, d]) ∘ Equiv.swap (3 : Fin 5) 4 := by
    ext x; fin_cases x <;> rfl
  rw [h1, eps5_comp_swap _ (by decide : (1 : Fin 5) ≠ 2),
      h2, eps5_comp_swap _ (by decide : (2 : Fin 5) ≠ 3),
      h3, eps5_comp_swap _ (by decide : (3 : Fin 5) ≠ 4)]
  ring

private theorem hodge3Deriv_swap12 (dF : Fin 5 → Fin 5 → Fin 5 → ℝ) (m a b c : Fin 5) :
    hodge3Deriv dF m b a c = - hodge3Deriv dF m a b c := by
  unfold hodge3Deriv
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h : ![u, v, b, a, c] = ![u, v, a, b, c] ∘ Equiv.swap (2 : Fin 5) 3 := by
    ext x; fin_cases x <;> rfl
  rw [h, eps5_comp_swap _ (by decide : (2 : Fin 5) ≠ 3)]
  ring

private theorem hodge3Deriv_swap13 (dF : Fin 5 → Fin 5 → Fin 5 → ℝ) (m a b c : Fin 5) :
    hodge3Deriv dF m c b a = - hodge3Deriv dF m a b c := by
  unfold hodge3Deriv
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h : ![u, v, c, b, a] = ![u, v, a, b, c] ∘ Equiv.swap (2 : Fin 5) 4 := by
    ext x; fin_cases x <;> rfl
  rw [h, eps5_comp_swap _ (by decide : (2 : Fin 5) ≠ 4)]
  ring

private theorem hodge3Deriv_swap23 (dF : Fin 5 → Fin 5 → Fin 5 → ℝ) (m a b c : Fin 5) :
    hodge3Deriv dF m a c b = - hodge3Deriv dF m a b c := by
  unfold hodge3Deriv
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h : ![u, v, a, c, b] = ![u, v, a, b, c] ∘ Equiv.swap (3 : Fin 5) 4 := by
    ext x; fin_cases x <;> rfl
  rw [h, eps5_comp_swap _ (by decide : (3 : Fin 5) ≠ 4)]
  ring

private theorem hodge3Deriv_eq_zero_12 (dF : Fin 5 → Fin 5 → Fin 5 → ℝ) (m a c : Fin 5) :
    hodge3Deriv dF m a a c = 0 := by
  have h := hodge3Deriv_swap12 dF m a a c; linarith

private theorem hodge3Deriv_eq_zero_13 (dF : Fin 5 → Fin 5 → Fin 5 → ℝ) (m a b : Fin 5) :
    hodge3Deriv dF m a b a = 0 := by
  have h := hodge3Deriv_swap13 dF m a b a; linarith

private theorem hodge3Deriv_eq_zero_23 (dF : Fin 5 → Fin 5 → Fin 5 → ℝ) (m a b : Fin 5) :
    hodge3Deriv dF m a b b = 0 := by
  have h := hodge3Deriv_swap23 dF m a b b; linarith

private theorem hodge3Deriv_distinct (dF : Fin 5 → Fin 5 → Fin 5 → ℝ)
    (hskew : ∀ m u v, dF m u v = - dF m v u)
    {m a b c d : Fin 5}
    (hcover : ∀ x : Fin 5, x = m ∨ x = a ∨ x = b ∨ x = c ∨ x = d)
    (hmd : m ≠ d) (hma : m ≠ a) (hmb : m ≠ b) (hmc : m ≠ c)
    (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c) :
    hodge3Deriv dF m a b c = - eps5 ![m, a, b, c, d] * dF m m d := by
  unfold hodge3Deriv
  have hterm : ∀ u : Fin 5,
      (∑ v : Fin 5, eps5 ![u, v, a, b, c] * dF m u v) =
        if u = m then eps5 ![m, d, a, b, c] * dF m m d
        else if u = d then eps5 ![d, m, a, b, c] * dF m d m
        else 0 := by
    intro u
    by_cases hum : u = m
    · subst hum
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single d]
      · intro v _ hvd
        rcases hcover v with rfl | rfl | rfl | rfl | rfl
        · apply mul_eq_zero.mpr; left; apply eps5_eq_zero_of_eq _ (by decide : (0 : Fin 5) ≠ 1); rfl
        · apply mul_eq_zero.mpr; left; apply eps5_eq_zero_of_eq _ (by decide : (1 : Fin 5) ≠ 2); rfl
        · apply mul_eq_zero.mpr; left; apply eps5_eq_zero_of_eq _ (by decide : (1 : Fin 5) ≠ 3); rfl
        · apply mul_eq_zero.mpr; left; apply eps5_eq_zero_of_eq _ (by decide : (1 : Fin 5) ≠ 4); rfl
        · exact absurd rfl hvd
      · intro h; exact absurd (Finset.mem_univ d) h
    · by_cases hud : u = d
      · subst hud
        simp only [hum, ↓reduceIte]
        rw [Finset.sum_eq_single m]
        · intro v _ hvm
          rcases hcover v with rfl | rfl | rfl | rfl | rfl
          · exact absurd rfl hvm
          · apply mul_eq_zero.mpr; left; apply eps5_eq_zero_of_eq _ (by decide : (1 : Fin 5) ≠ 2); rfl
          · apply mul_eq_zero.mpr; left; apply eps5_eq_zero_of_eq _ (by decide : (1 : Fin 5) ≠ 3); rfl
          · apply mul_eq_zero.mpr; left; apply eps5_eq_zero_of_eq _ (by decide : (1 : Fin 5) ≠ 4); rfl
          · apply mul_eq_zero.mpr; left; apply eps5_eq_zero_of_eq _ (by decide : (0 : Fin 5) ≠ 1); rfl
        · intro h; exact absurd (Finset.mem_univ m) h
      · simp only [hum, hud, ↓reduceIte]
        refine Finset.sum_eq_zero fun v _ => ?_
        rcases hcover u with rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hum
        · apply mul_eq_zero.mpr; left; apply eps5_eq_zero_of_eq _ (by decide : (0 : Fin 5) ≠ 2); rfl
        · apply mul_eq_zero.mpr; left; apply eps5_eq_zero_of_eq _ (by decide : (0 : Fin 5) ≠ 3); rfl
        · apply mul_eq_zero.mpr; left; apply eps5_eq_zero_of_eq _ (by decide : (0 : Fin 5) ≠ 4); rfl
        · exact absurd rfl hud
  simp_rw [hterm]
  rw [Finset.sum_eq_add m d hmd]
  · simp only [↓reduceIte, hmd.symm]
    have hswap : ![d, m, a, b, c] = ![m, d, a, b, c] ∘ Equiv.swap (0 : Fin 5) 1 := by
      ext x; fin_cases x <;> rfl
    rw [hswap, eps5_comp_swap _ (by decide : (0 : Fin 5) ≠ 1), hskew m d m,
        eps5_move_second_to_last]
    ring
  · intro x _ hxm
    simp [hxm.1, hxm.2]
  · intro h; exact absurd (Finset.mem_univ m) h
  · intro h; exact absurd (Finset.mem_univ d) h

/-- Exact 5D Hodge exterior-derivative-to-divergence identity:
for `dF m u v` skew in `u, v`,
`(d(★ F))_{mabc} = - ∑ d, ε_{mabcd} (∑ u, dF u u d)`. -/
theorem hodge3_extDeriv_eq_neg_div (dF : Fin 5 → Fin 5 → Fin 5 → ℝ)
    (hskew : ∀ m u v, dF m u v = - dF m v u) (m a b c : Fin 5) :
    hodge3Deriv dF m a b c - hodge3Deriv dF a m b c +
      hodge3Deriv dF b m a c - hodge3Deriv dF c m a b =
    -(∑ d : Fin 5, eps5 ![m, a, b, c, d] * ∑ u : Fin 5, dF u u d) := by
  by_cases hma : m = a
  · subst hma
    have hrhs : ∀ d : Fin 5, eps5 ![m, m, b, c, d] = 0 := fun d =>
      eps5_eq_zero_of_eq _ (by decide : (0 : Fin 5) ≠ 1) rfl
    simp [hrhs, hodge3Deriv_eq_zero_12]
  by_cases hmb : m = b
  · subst hmb
    have hrhs : ∀ d : Fin 5, eps5 ![m, a, m, c, d] = 0 := fun d =>
      eps5_eq_zero_of_eq _ (by decide : (0 : Fin 5) ≠ 2) rfl
    simp only [hrhs, zero_mul, Finset.sum_const_zero, neg_zero]
    rw [hodge3Deriv_eq_zero_12 dF a m c, hodge3Deriv_swap12 dF m m a c,
        hodge3Deriv_eq_zero_13 dF c m a]
    ring
  by_cases hmc : m = c
  · subst hmc
    have hrhs : ∀ d : Fin 5, eps5 ![m, a, b, m, d] = 0 := fun d =>
      eps5_eq_zero_of_eq _ (by decide : (0 : Fin 5) ≠ 3) rfl
    simp only [hrhs, zero_mul, Finset.sum_const_zero, neg_zero]
    rw [hodge3Deriv_eq_zero_13 dF a m b, hodge3Deriv_eq_zero_13 dF b m a,
        hodge3Deriv_swap23 dF m a m b, hodge3Deriv_swap12 dF m m a b]
    ring
  by_cases hab : a = b
  · subst hab
    have hrhs : ∀ d : Fin 5, eps5 ![m, a, a, c, d] = 0 := fun d =>
      eps5_eq_zero_of_eq _ (by decide : (1 : Fin 5) ≠ 2) rfl
    simp only [hrhs, zero_mul, Finset.sum_const_zero, neg_zero]
    rw [hodge3Deriv_eq_zero_12, hodge3Deriv_eq_zero_23]
    ring
  by_cases hac : a = c
  · subst hac
    have hrhs : ∀ d : Fin 5, eps5 ![m, a, b, a, d] = 0 := fun d =>
      eps5_eq_zero_of_eq _ (by decide : (1 : Fin 5) ≠ 3) rfl
    simp only [hrhs, zero_mul, Finset.sum_const_zero, neg_zero]
    rw [hodge3Deriv_eq_zero_13 dF m a b, hodge3Deriv_eq_zero_23 dF b m a,
        hodge3Deriv_swap23 dF a m b a]
    ring
  by_cases hbc : b = c
  · subst hbc
    have hrhs : ∀ d : Fin 5, eps5 ![m, a, b, b, d] = 0 := fun d =>
      eps5_eq_zero_of_eq _ (by decide : (2 : Fin 5) ≠ 3) rfl
    simp only [hrhs, zero_mul, Finset.sum_const_zero, neg_zero]
    rw [hodge3Deriv_eq_zero_23, hodge3Deriv_eq_zero_23]
    ring
  -- All four indices `m, a, b, c` are pairwise distinct, so there is a unique fifth index `d`!
  let S : Finset (Fin 5) := {m, a, b, c}
  have hcard : S.card = 4 := by
    simp [S, hma, hmb, hmc, hab, hac, hbc]
  have hcompl : (Finset.univ \ S).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard]
  obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hcompl
  have hd_mem : d ∈ Finset.univ \ S := by rw [hd_eq]; exact Finset.mem_singleton_self d
  have hd_notS : d ∉ S := (Finset.mem_sdiff.mp hd_mem).2
  have hdm : d ≠ m := fun h => hd_notS (by simp [S, h])
  have hda : d ≠ a := fun h => hd_notS (by simp [S, h])
  have hdb : d ≠ b := fun h => hd_notS (by simp [S, h])
  have hdc : d ≠ c := fun h => hd_notS (by simp [S, h])
  have hcover : ∀ x : Fin 5, x = m ∨ x = a ∨ x = b ∨ x = c ∨ x = d := by
    intro x
    by_cases hxS : x ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hxS
      rcases hxS with rfl | rfl | rfl | rfl <;> tauto
    · have hxd : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxS⟩
      rw [hd_eq, Finset.mem_singleton] at hxd
      tauto
  have h1 := hodge3Deriv_distinct dF hskew hcover hdm.symm hma hmb hmc hda hdb hdc
  have h2 := hodge3Deriv_distinct dF hskew (by intro x; rcases hcover x with h|h|h|h|h <;> simp [h])
    hda.symm (Ne.symm hma) hab hac hdm hdb hdc
  have h3 := hodge3Deriv_distinct dF hskew (by intro x; rcases hcover x with h|h|h|h|h <;> simp [h])
    hdb.symm (Ne.symm hmb) (Ne.symm hab) hbc hdm hda hdc
  have h4 := hodge3Deriv_distinct dF hskew (by intro x; rcases hcover x with h|h|h|h|h <;> simp [h])
    hdc.symm (Ne.symm hmc) (Ne.symm hac) (Ne.symm hbc) hdm hda hdb
  have heps2 : eps5 ![a, m, b, c, d] = - eps5 ![m, a, b, c, d] := by
    have h : ![a, m, b, c, d] = ![m, a, b, c, d] ∘ Equiv.swap (0 : Fin 5) 1 := by
      ext x; fin_cases x <;> rfl
    rw [h, eps5_comp_swap _ (by decide : (0 : Fin 5) ≠ 1)]
  have heps3 : eps5 ![b, m, a, c, d] = eps5 ![m, a, b, c, d] := by
    have h1' : ![b, m, a, c, d] = ![m, b, a, c, d] ∘ Equiv.swap (0 : Fin 5) 1 := by
      ext x; fin_cases x <;> rfl
    have h2' : ![m, b, a, c, d] = ![m, a, b, c, d] ∘ Equiv.swap (1 : Fin 5) 2 := by
      ext x; fin_cases x <;> rfl
    rw [h1', eps5_comp_swap _ (by decide : (0 : Fin 5) ≠ 1),
        h2', eps5_comp_swap _ (by decide : (1 : Fin 5) ≠ 2), neg_neg]
  have heps4 : eps5 ![c, m, a, b, d] = - eps5 ![m, a, b, c, d] := by
    have h1' : ![c, m, a, b, d] = ![m, c, a, b, d] ∘ Equiv.swap (0 : Fin 5) 1 := by
      ext x; fin_cases x <;> rfl
    have h2' : ![m, c, a, b, d] = ![m, a, c, b, d] ∘ Equiv.swap (1 : Fin 5) 2 := by
      ext x; fin_cases x <;> rfl
    have h3' : ![m, a, c, b, d] = ![m, a, b, c, d] ∘ Equiv.swap (2 : Fin 5) 3 := by
      ext x; fin_cases x <;> rfl
    rw [h1', eps5_comp_swap _ (by decide : (0 : Fin 5) ≠ 1),
        h2', eps5_comp_swap _ (by decide : (1 : Fin 5) ≠ 2),
        h3', eps5_comp_swap _ (by decide : (2 : Fin 5) ≠ 3)]
    ring
  rw [h1, h2, h3, h4, heps2, heps3, heps4]
  -- Simplify RHS sum over `d'` to the single term `d' = d`
  have hrhs_single : (∑ d' : Fin 5, eps5 ![m, a, b, c, d'] * ∑ u : Fin 5, dF u u d') =
      eps5 ![m, a, b, c, d] * ∑ u : Fin 5, dF u u d := by
    rw [Finset.sum_eq_single d]
    · intro d' _ hd'
      rcases hcover d' with rfl | rfl | rfl | rfl | rfl
      · apply mul_eq_zero.mpr; left; apply eps5_eq_zero_of_eq _ (by decide : (0 : Fin 5) ≠ 4); rfl
      · apply mul_eq_zero.mpr; left; apply eps5_eq_zero_of_eq _ (by decide : (1 : Fin 5) ≠ 4); rfl
      · apply mul_eq_zero.mpr; left; apply eps5_eq_zero_of_eq _ (by decide : (2 : Fin 5) ≠ 4); rfl
      · apply mul_eq_zero.mpr; left; apply eps5_eq_zero_of_eq _ (by decide : (3 : Fin 5) ≠ 4); rfl
      · exact absurd rfl hd'
    · intro h; exact absurd (Finset.mem_univ d) h
  rw [hrhs_single]
  have hsum_u : ∑ u : Fin 5, dF u u d = dF m m d + dF a a d + dF b b d + dF c c d + dF d d d := by
    have huniv : (Finset.univ : Finset (Fin 5)) = {m, a, b, c, d} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact hcover x
    rw [huniv]
    simp [hma, hmb, hmc, hdm.symm, hab, hac, hda.symm, hbc, hdb.symm, hdc.symm]
    ring
  have hddd : dF d d d = 0 := by
    have := hskew d d d; linarith
  rw [hsum_u, hddd]
  ring

/-- Algebraic Cartan magic formula in a 5D orthonormal frame (§3.4):
Given a 3-form `η` (skew in its three arguments) with covariant derivative `∇η` satisfying
Lie invariance `(ℒ_{K_r} η)(a, b, c) = 0` for `r = 0, 1, 2` and commuting fields
`∇_{K_r} K_s = ∇_{K_s} K_r`, the derivative of the scalar `c = η(K₀, K₁, K₂)` along `e_m`
equals `(d η)(e_m, K₀, K₁, K₂)`. -/
theorem cartan_magic_3form_deriv
    (η : Fin 5 → Fin 5 → Fin 5 → ℝ)
    (hη12 : ∀ a b c, η b a c = - η a b c)
    (hη23 : ∀ a b c, η a c b = - η a b c)
    (dη : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ)
    (K : Fin 3 → Fin 5 → ℝ)
    (dK : Fin 3 → Fin 5 → Fin 5 → ℝ)
    (hComm : ∀ r s : Fin 3, ∀ w : Fin 5,
      ∑ u : Fin 5, K r u * dK s u w = ∑ u : Fin 5, K s u * dK r u w)
    (hLie : ∀ r : Fin 3, ∀ a b c : Fin 5,
      (∑ u : Fin 5, K r u * dη u a b c) +
      (∑ w : Fin 5, dK r a w * η w b c) +
      (∑ w : Fin 5, dK r b w * η a w c) +
      (∑ w : Fin 5, dK r c w * η a b w) = 0)
    (m : Fin 5) :
    (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5,
      K 0 a * K 1 b * K 2 c * dη m a b c) +
    (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5,
      dK 0 m a * K 1 b * K 2 c * η a b c) +
    (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5,
      K 0 a * dK 1 m b * K 2 c * η a b c) +
    (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5,
      K 0 a * K 1 b * dK 2 m c * η a b c) =
    ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5,
      K 0 a * K 1 b * K 2 c *
        (dη m a b c - dη a m b c + dη b m a c - dη c m a b) := by
  -- Use `hLie` for r = 0, 1, 2 to rewrite `-dη a m b c`, `+dη b m a c`, `-dη c m a b`
  have hL0 : ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, K 0 a * K 1 b * K 2 c * (- dη a m b c) =
      (∑ b : Fin 5, ∑ c : Fin 5, ∑ w : Fin 5, K 1 b * K 2 c * dK 0 m w * η w b c) +
      (∑ b : Fin 5, ∑ c : Fin 5, ∑ w : Fin 5, K 1 b * K 2 c * dK 0 b w * η m w c) +
      (∑ b : Fin 5, ∑ c : Fin 5, ∑ w : Fin 5, K 1 b * K 2 c * dK 0 c w * η m b w) := by
    have hstep : ∀ b c : Fin 5,
        (∑ a : Fin 5, K 0 a * (- dη a m b c)) =
          (∑ w : Fin 5, dK 0 m w * η w b c) +
          (∑ w : Fin 5, dK 0 b w * η m w c) +
          (∑ w : Fin 5, dK 0 c w * η m b w) := by
      intro b c
      have := hLie 0 m b c
      simp only [mul_neg, Finset.sum_neg_distrib]
      linarith
    calc ∑ a, ∑ b, ∑ c, K 0 a * K 1 b * K 2 c * (- dη a m b c)
        = ∑ b, ∑ c, K 1 b * K 2 c * (∑ a, K 0 a * (- dη a m b c)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ b, ∑ c, K 1 b * K 2 c *
            ((∑ w, dK 0 m w * η w b c) + (∑ w, dK 0 b w * η m w c) + (∑ w, dK 0 c w * η m b w)) := by
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by rw [hstep b c]
      _ = _ := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1; congr 1
            · refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
                Finset.sum_congr rfl fun w _ => by ring
            · refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
                Finset.sum_congr rfl fun w _ => by ring
            · refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
                Finset.sum_congr rfl fun w _ => by ring
  have hL1 : ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, K 0 a * K 1 b * K 2 c * dη b m a c =
      -(∑ a : Fin 5, ∑ c : Fin 5, ∑ w : Fin 5, K 0 a * K 2 c * dK 1 m w * η w a c) -
      (∑ a : Fin 5, ∑ c : Fin 5, ∑ w : Fin 5, K 0 a * K 2 c * dK 1 a w * η m w c) -
      (∑ a : Fin 5, ∑ c : Fin 5, ∑ w : Fin 5, K 0 a * K 2 c * dK 1 c w * η m a w) := by
    have hstep : ∀ a c : Fin 5,
        (∑ b : Fin 5, K 1 b * dη b m a c) =
          -(∑ w : Fin 5, dK 1 m w * η w a c) -
          (∑ w : Fin 5, dK 1 a w * η m w c) -
          (∑ w : Fin 5, dK 1 c w * η m a w) := by
      intro a c
      have := hLie 1 m a c
      linarith
    calc ∑ a, ∑ b, ∑ c, K 0 a * K 1 b * K 2 c * dη b m a c
        = ∑ a, ∑ c, K 0 a * K 2 c * (∑ b, K 1 b * dη b m a c) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ a, ∑ c, K 0 a * K 2 c *
            (-(∑ w, dK 1 m w * η w a c) - (∑ w, dK 1 a w * η m w c) - (∑ w, dK 1 c w * η m a w)) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by rw [hstep a c]
      _ = _ := by
            simp only [mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
            congr 1; congr 1
            · congr 1; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
                Finset.sum_congr rfl fun w _ => by ring
            · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
                Finset.sum_congr rfl fun w _ => by ring
            · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
                Finset.sum_congr rfl fun w _ => by ring
  have hL2 : ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, K 0 a * K 1 b * K 2 c * (- dη c m a b) =
      (∑ a : Fin 5, ∑ b : Fin 5, ∑ w : Fin 5, K 0 a * K 1 b * dK 2 m w * η w a b) +
      (∑ a : Fin 5, ∑ b : Fin 5, ∑ w : Fin 5, K 0 a * K 1 b * dK 2 a w * η m w b) +
      (∑ a : Fin 5, ∑ b : Fin 5, ∑ w : Fin 5, K 0 a * K 1 b * dK 2 b w * η m a w) := by
    have hstep : ∀ a b : Fin 5,
        (∑ c : Fin 5, K 2 c * (- dη c m a b)) =
          (∑ w : Fin 5, dK 2 m w * η w a b) +
          (∑ w : Fin 5, dK 2 a w * η m w b) +
          (∑ w : Fin 5, dK 2 b w * η m a w) := by
      intro a b
      have := hLie 2 m a b
      simp only [mul_neg, Finset.sum_neg_distrib]
      linarith
    calc ∑ a, ∑ b, ∑ c, K 0 a * K 1 b * K 2 c * (- dη c m a b)
        = ∑ a, ∑ b, K 0 a * K 1 b * (∑ c, K 2 c * (- dη c m a b)) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => by ring
      _ = ∑ a, ∑ b, K 0 a * K 1 b *
            ((∑ w, dK 2 m w * η w a b) + (∑ w, dK 2 a w * η m w b) + (∑ w, dK 2 b w * η m a w)) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hstep a b]
      _ = _ := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1; congr 1
            · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                Finset.sum_congr rfl fun w _ => by ring
            · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                Finset.sum_congr rfl fun w _ => by ring
            · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                Finset.sum_congr rfl fun w _ => by ring
  -- Cross-term cancellations via `hComm` and skew-symmetry of `η`
  have hc01 : (∑ b, ∑ c, ∑ w, K 1 b * K 2 c * dK 0 b w * η m w c) -
      (∑ a, ∑ c, ∑ w, K 0 a * K 2 c * dK 1 a w * η m w c) = 0 := by
    have heq : (∑ b, ∑ c, ∑ w, K 1 b * K 2 c * dK 0 b w * η m w c) =
        ∑ a, ∑ c, ∑ w, K 0 a * K 2 c * dK 1 a w * η m w c := by
      calc ∑ b, ∑ c, ∑ w, K 1 b * K 2 c * dK 0 b w * η m w c
          = ∑ c, ∑ w, (∑ b, K 1 b * dK 0 b w) * (K 2 c * η m w c) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun b _ => by ring
        _ = ∑ c, ∑ w, (∑ a, K 0 a * dK 1 a w) * (K 2 c * η m w c) := by
              refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun w _ => by
                rw [hComm 1 0 w]
        _ = ∑ a, ∑ c, ∑ w, K 0 a * K 2 c * dK 1 a w * η m w c := by
              symm
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => by ring
    linarith
  have hc02 : (∑ b, ∑ c, ∑ w, K 1 b * K 2 c * dK 0 c w * η m b w) +
      (∑ a, ∑ b, ∑ w, K 0 a * K 1 b * dK 2 a w * η m w b) = 0 := by
    have heq : (∑ b, ∑ c, ∑ w, K 1 b * K 2 c * dK 0 c w * η m b w) =
        -(∑ a, ∑ b, ∑ w, K 0 a * K 1 b * dK 2 a w * η m w b) := by
      calc ∑ b, ∑ c, ∑ w, K 1 b * K 2 c * dK 0 c w * η m b w
          = ∑ b, ∑ w, (∑ c, K 2 c * dK 0 c w) * (K 1 b * η m b w) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun c _ => by ring
        _ = ∑ b, ∑ w, (∑ a, K 0 a * dK 2 a w) * (K 1 b * (- η m w b)) := by
              refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun w _ => by
                rw [hComm 2 0 w, hη23 m w b]
        _ = -(∑ a, ∑ b, ∑ w, K 0 a * K 1 b * dK 2 a w * η m w b) := by
              symm
              rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [← Finset.sum_neg_distrib, Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => by ring
    linarith
  have hc12 : -(∑ a, ∑ c, ∑ w, K 0 a * K 2 c * dK 1 c w * η m a w) +
      (∑ a, ∑ b, ∑ w, K 0 a * K 1 b * dK 2 b w * η m a w) = 0 := by
    have heq : (∑ a, ∑ c, ∑ w, K 0 a * K 2 c * dK 1 c w * η m a w) =
        ∑ a, ∑ b, ∑ w, K 0 a * K 1 b * dK 2 b w * η m a w := by
      refine Finset.sum_congr rfl fun a _ => ?_
      calc ∑ c, ∑ w, K 0 a * K 2 c * dK 1 c w * η m a w
          = ∑ w, (∑ c, K 2 c * dK 1 c w) * (K 0 a * η m a w) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun c _ => by ring
        _ = ∑ w, (∑ b, K 1 b * dK 2 b w) * (K 0 a * η m a w) := by
              refine Finset.sum_congr rfl fun w _ => by rw [hComm 2 1 w]
        _ = ∑ b, ∑ w, K 0 a * K 1 b * dK 2 b w * η m a w := by
              symm
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun b _ => by ring
    linarith
  -- Match the three surviving derivative terms
  have hm0 : (∑ b, ∑ c, ∑ w, K 1 b * K 2 c * dK 0 m w * η w b c) =
      ∑ a, ∑ b, ∑ c, dK 0 m a * K 1 b * K 2 c * η a b c := by
    rw [Finset.sum_comm]
    calc ∑ c, ∑ b, ∑ w, K 1 b * K 2 c * dK 0 m w * η w b c
        = ∑ c, ∑ w, ∑ b, K 1 b * K 2 c * dK 0 m w * η w b c :=
            Finset.sum_congr rfl fun c _ => Finset.sum_comm
      _ = ∑ w, ∑ c, ∑ b, K 1 b * K 2 c * dK 0 m w * η w b c := Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ c, dK 0 m a * K 1 b * K 2 c * η a b c := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  have hm1 : -(∑ a, ∑ c, ∑ w, K 0 a * K 2 c * dK 1 m w * η w a c) =
      ∑ a, ∑ b, ∑ c, K 0 a * dK 1 m b * K 2 c * η a b c := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hη12 a c b]
    ring
  have hm2 : (∑ a, ∑ b, ∑ w, K 0 a * K 1 b * dK 2 m w * η w a b) =
      ∑ a, ∑ b, ∑ c, K 0 a * K 1 b * dK 2 m c * η a b c := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    have hcyc : η c a b = η a b c := by
      calc η c a b = - η a c b := hη12 a c b
        _ = - (- η a b c) := by rw [hη23 a b c]
        _ = η a b c := neg_neg _
    rw [hcyc]
  -- Combine all four pieces of the RHS
  have hrhs_split :
      (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5,
        K 0 a * K 1 b * K 2 c * (dη m a b c - dη a m b c + dη b m a c - dη c m a b)) =
      (∑ a, ∑ b, ∑ c, K 0 a * K 1 b * K 2 c * dη m a b c) +
      (∑ a, ∑ b, ∑ c, K 0 a * K 1 b * K 2 c * (- dη a m b c)) +
      (∑ a, ∑ b, ∑ c, K 0 a * K 1 b * K 2 c * dη b m a c) +
      (∑ a, ∑ b, ∑ c, K 0 a * K 1 b * K 2 c * (- dη c m a b)) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => by ring
  rw [hrhs_split, hL0, hL1, hL2]
  linarith

/-- Lie invariance of the 5D Hodge dual `η = ★ F` follows algebraically from skew-symmetry
of `A = ∇ K_r` and Lie invariance of `F` (via `eps5_traceless_identity`). -/
theorem lie_invariance_hodge3
    (F : Fin 5 → Fin 5 → ℝ) (dF_K : Fin 5 → Fin 5 → ℝ)
    (A : Fin 5 → Fin 5 → ℝ)
    (hAskew : ∀ a b, A a b = - A b a)
    (hLieF : ∀ u v : Fin 5,
      dF_K u v + (∑ w : Fin 5, eta5 w * A u w * F w v) +
        (∑ w : Fin 5, eta5 w * A v w * F u w) = 0)
    (a b c : Fin 5) :
    ((1 / 2 : ℝ) * ∑ u : Fin 5, ∑ v : Fin 5,
        eps5 ![u, v, a, b, c] * eta5 u * eta5 v * dF_K u v) +
    (∑ w : Fin 5, eta5 w * A a w *
        ((1 / 2 : ℝ) * ∑ u : Fin 5, ∑ v : Fin 5,
          eps5 ![u, v, w, b, c] * eta5 u * eta5 v * F u v)) +
    (∑ w : Fin 5, eta5 w * A b w *
        ((1 / 2 : ℝ) * ∑ u : Fin 5, ∑ v : Fin 5,
          eps5 ![u, v, a, w, c] * eta5 u * eta5 v * F u v)) +
    (∑ w : Fin 5, eta5 w * A c w *
        ((1 / 2 : ℝ) * ∑ u : Fin 5, ∑ v : Fin 5,
          eps5 ![u, v, a, b, w] * eta5 u * eta5 v * F u v)) = 0 := by
  let B : Fin 5 → Fin 5 → ℝ := fun p q => eta5 q * A p q
  have htr : ∑ w : Fin 5, B w w = 0 := by
    refine Finset.sum_eq_zero fun w _ => ?_
    have h0 : A w w = 0 := by have := hAskew w w; linarith
    simp [B, h0]
  have hzero : (1 / 2 : ℝ) * ∑ u : Fin 5, ∑ v : Fin 5,
      eta5 u * eta5 v * F u v *
        (∑ k : Fin 5, ∑ w : Fin 5, B (![u, v, a, b, c] k) w *
          eps5 (Function.update ![u, v, a, b, c] k w)) = 0 := by
    simp_rw [eps5_traceless_identity B htr]
    simp
  -- Expand the `Fin 5` sum over `k` and compare with the goal using `hLieF` and `hAskew`
  have hBswap : ∀ p q : Fin 5, eta5 p * B q p = - (eta5 q * B p q) := by
    intro p q
    simp only [B, hAskew q p]
    rw [← mul_assoc, ← mul_assoc, eta5_mul_self, eta5_mul_self]
    ring
  have h1 : ∀ u v : Fin 5,
      (∑ k : Fin 5, ∑ w : Fin 5, B (![u, v, a, b, c] k) w *
        eps5 (Function.update ![u, v, a, b, c] k w)) =
      (∑ w : Fin 5, B u w * eps5 ![w, v, a, b, c]) +
      (∑ w : Fin 5, B v w * eps5 ![u, w, a, b, c]) +
      (∑ w : Fin 5, B a w * eps5 ![u, v, w, b, c]) +
      (∑ w : Fin 5, B b w * eps5 ![u, v, a, w, c]) +
      (∑ w : Fin 5, B c w * eps5 ![u, v, a, b, w]) := by
    intro u v
    rw [Fin.sum_univ_five]
    have hu0 : ∀ w, Function.update ![u, v, a, b, c] 0 w = ![w, v, a, b, c] := fun w => by
      ext i; fin_cases i <;> rfl
    have hu1 : ∀ w, Function.update ![u, v, a, b, c] 1 w = ![u, w, a, b, c] := fun w => by
      ext i; fin_cases i <;> rfl
    have hu2 : ∀ w, Function.update ![u, v, a, b, c] 2 w = ![u, v, w, b, c] := fun w => by
      ext i; fin_cases i <;> rfl
    have hu3 : ∀ w, Function.update ![u, v, a, b, c] 3 w = ![u, v, a, w, c] := fun w => by
      ext i; fin_cases i <;> rfl
    have hu4 : ∀ w, Function.update ![u, v, a, b, c] 4 w = ![u, v, a, b, w] := fun w => by
      ext i; fin_cases i <;> rfl
    simp [hu0, hu1, hu2, hu3, hu4]
  simp_rw [h1] at hzero
  -- Abstract the Levi-Civita tensors as opaque functions so sum rearrangement stays instant
  let E0 : Fin 5 → Fin 5 → ℝ := fun u v => eps5 ![u, v, a, b, c]
  let E2 : Fin 5 → Fin 5 → Fin 5 → ℝ := fun u v w => eps5 ![u, v, w, b, c]
  let E3 : Fin 5 → Fin 5 → Fin 5 → ℝ := fun u v w => eps5 ![u, v, a, w, c]
  let E4 : Fin 5 → Fin 5 → Fin 5 → ℝ := fun u v w => eps5 ![u, v, a, b, w]
  have hdF_eq : ((1 / 2 : ℝ) * ∑ u : Fin 5, ∑ v : Fin 5,
        E0 u v * eta5 u * eta5 v * dF_K u v) =
      ((1 / 2 : ℝ) * ∑ u : Fin 5, ∑ v : Fin 5,
        eta5 u * eta5 v * F u v * (∑ w : Fin 5, B u w * E0 w v)) +
      ((1 / 2 : ℝ) * ∑ u : Fin 5, ∑ v : Fin 5,
        eta5 u * eta5 v * F u v * (∑ w : Fin 5, B v w * E0 u w)) := by
    have hstep : ∀ u v : Fin 5, dF_K u v =
        -(∑ w : Fin 5, B u w * F w v) - (∑ w : Fin 5, B v w * F u w) := by
      intro u v; have := hLieF u v; simp only [B] at *; linarith
    have hsplit : (∑ u : Fin 5, ∑ v : Fin 5,
        E0 u v * eta5 u * eta5 v * dF_K u v) =
      -(∑ u : Fin 5, ∑ v : Fin 5, ∑ w : Fin 5, E0 u v * eta5 u * eta5 v * B u w * F w v) -
      (∑ u : Fin 5, ∑ v : Fin 5, ∑ w : Fin 5, E0 u v * eta5 u * eta5 v * B v w * F u w) := by
      simp_rw [hstep, mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
        Finset.mul_sum, mul_assoc]
    have hpart1 : -(∑ u : Fin 5, ∑ v : Fin 5, ∑ w : Fin 5,
          E0 u v * eta5 u * eta5 v * B u w * F w v) =
        ∑ u : Fin 5, ∑ v : Fin 5, eta5 u * eta5 v * F u v *
          (∑ w : Fin 5, B u w * E0 w v) := by
      calc -(∑ u, ∑ v, ∑ w, E0 u v * eta5 u * eta5 v * B u w * F w v)
          = ∑ v, ∑ u, ∑ w, -(E0 u v * eta5 u * eta5 v * B u w * F w v) := by
              rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun u _ => (Finset.sum_neg_distrib ..).symm
        _ = ∑ v, ∑ w, ∑ u, -(E0 u v * eta5 u * eta5 v * B u w * F w v) :=
              Finset.sum_congr rfl fun v _ => Finset.sum_comm
        _ = ∑ u, ∑ v, ∑ w, -(E0 w v * eta5 w * eta5 v * B w u * F u v) := Finset.sum_comm
        _ = ∑ u, ∑ v, eta5 u * eta5 v * F u v * (∑ w, B u w * E0 w v) := by
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun w _ => ?_
              have hc : -(E0 w v * eta5 w * eta5 v * B w u * F u v) =
                  -(eta5 w * B w u) * (E0 w v * eta5 v * F u v) := by ring
              have hsw2 : eta5 w * B w u = -(eta5 u * B u w) := by
                simp only [B, hAskew w u]; ring
              rw [hc, hsw2]; ring
    have hpart2 : -(∑ u : Fin 5, ∑ v : Fin 5, ∑ w : Fin 5,
          E0 u v * eta5 u * eta5 v * B v w * F u w) =
        ∑ u : Fin 5, ∑ v : Fin 5, eta5 u * eta5 v * F u v *
          (∑ w : Fin 5, B v w * E0 u w) := by
      calc -(∑ u, ∑ v, ∑ w, E0 u v * eta5 u * eta5 v * B v w * F u w)
          = ∑ u, ∑ v, ∑ w, -(E0 u v * eta5 u * eta5 v * B v w * F u w) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun v _ => (Finset.sum_neg_distrib ..).symm
        _ = ∑ u, ∑ w, ∑ v, -(E0 u v * eta5 u * eta5 v * B v w * F u w) :=
              Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = ∑ u, ∑ v, eta5 u * eta5 v * F u v * (∑ w, B v w * E0 u w) := by
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun w _ => ?_
              have hc : -(E0 u w * eta5 u * eta5 w * B w v * F u v) =
                  -(eta5 w * B w v) * (E0 u w * eta5 u * F u v) := by ring
              have hsw2 : eta5 w * B w v = -(eta5 v * B v w) := by
                simp only [B, hAskew w v]; ring
              rw [hc, hsw2]; ring
    rw [hsplit]
    linarith [hpart1, hpart2]
  have hrearr : ∀ (G : Fin 5 → Fin 5 → Fin 5 → ℝ) (idx : Fin 5),
      (∑ w : Fin 5, eta5 w * A idx w *
        ((1 / 2 : ℝ) * ∑ u : Fin 5, ∑ v : Fin 5, G u v w * eta5 u * eta5 v * F u v)) =
      (1 / 2 : ℝ) * ∑ u : Fin 5, ∑ v : Fin 5,
        eta5 u * eta5 v * F u v * (∑ w : Fin 5, B idx w * G u v w) := by
    intro G idx
    simp only [B, Finset.mul_sum]
    calc ∑ w, ∑ u, ∑ v, eta5 w * A idx w * ((1 / 2 : ℝ) * (G u v w * eta5 u * eta5 v * F u v))
        = ∑ u, ∑ w, ∑ v, eta5 w * A idx w * ((1 / 2 : ℝ) * (G u v w * eta5 u * eta5 v * F u v)) :=
            Finset.sum_comm
      _ = ∑ u, ∑ v, ∑ w, eta5 w * A idx w * ((1 / 2 : ℝ) * (G u v w * eta5 u * eta5 v * F u v)) :=
            Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ u, ∑ v, ∑ w, (1 / 2 : ℝ) * (eta5 u * eta5 v * F u v * (eta5 w * A idx w * G u v w)) :=
            Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
              Finset.sum_congr rfl fun w _ => by ring
  change ((1 / 2 : ℝ) * ∑ u, ∑ v, E0 u v * eta5 u * eta5 v * dF_K u v) +
    (∑ w, eta5 w * A a w * ((1 / 2 : ℝ) * ∑ u, ∑ v, E2 u v w * eta5 u * eta5 v * F u v)) +
    (∑ w, eta5 w * A b w * ((1 / 2 : ℝ) * ∑ u, ∑ v, E3 u v w * eta5 u * eta5 v * F u v)) +
    (∑ w, eta5 w * A c w * ((1 / 2 : ℝ) * ∑ u, ∑ v, E4 u v w * eta5 u * eta5 v * F u v)) = 0
  rw [hdF_eq, hrearr E2 a, hrearr E3 b, hrearr E4 c]
  have hzero' : (1 / 2 : ℝ) * ∑ u : Fin 5, ∑ v : Fin 5, eta5 u * eta5 v * F u v *
      ((∑ w : Fin 5, B u w * E0 w v) + (∑ w : Fin 5, B v w * E0 u w) +
       (∑ w : Fin 5, B a w * E2 u v w) + (∑ w : Fin 5, B b w * E3 u v w) +
       (∑ w : Fin 5, B c w * E4 u v w)) = 0 := hzero
  simp only [mul_add, Finset.sum_add_distrib] at hzero'
  linarith

end FiveDimAlgebra

/-! ## 2. Intrinsic 5D Lorentzian manifold vacuum circularity (§3.4) -/

section ManifoldCircularity

abbrev Model5 := EuclideanSpace ℝ (Fin 5)
local notation "I₅" => 𝓘(ℝ, Model5)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Model5 M] [IsManifold I₅ ∞ M]

local notation "Field5" => PseudoRiemannianMetric.TangentField I₅ M
local notation "Conn5" => CovariantDerivative I₅ Model5 (TangentSpace I₅ : M → Type _)

/-- A Lorentzian orthonormal basis of `TangentSpace I₅ p` with signature `(-, +, +, +, +)`. -/
def IsLorentzOrthonormal (g : LorentzianMetric I₅ M) (p : M)
    (e : Module.Basis (Fin 5) ℝ (TangentSpace I₅ p)) : Prop :=
  ∀ a b : Fin 5, g.form p (e a) (e b) = if a = b then eta5 a else 0

/-- Representation coordinates of a tangent vector in a Lorentzian orthonormal basis:
`e.repr w a = eta5 a * g.form p w (e a)`. -/
theorem lorentzOrthonormal_repr {g : LorentzianMetric I₅ M} {p : M}
    {e : Module.Basis (Fin 5) ℝ (TangentSpace I₅ p)} (he : IsLorentzOrthonormal g p e)
    (w : TangentSpace I₅ p) (a : Fin 5) :
    e.repr w a = eta5 a * g.form p w (e a) := by
  have hsum : w = ∑ b : Fin 5, e.repr w b • e b := (e.sum_repr w).symm
  have hpair : g.form p w (e a) = eta5 a * e.repr w a := by
    conv_lhs => rw [hsum]
    rw [map_sum]
    simp only [FunLike.coe_sum, Finset.sum_apply, map_smul, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · rw [he a a]; simp [mul_comm]
    · intro b _ hba; rw [he b a]; simp [hba]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [hpair, ← mul_assoc, eta5_mul_self, one_mul]

/-- §3.4 Killing-Ricci divergence identity on a 5D Lorentzian manifold:
for any smooth intrinsic Killing field `K` and point-normal orthonormal extensions `e_ext`,
the divergence `∑ u, η_u * g(∇_{e_u} ∇_{e_u} K, e_d)` equals `-ricciTensor(K, e_d)`.
In vacuum (`ricciTensor = 0`), this divergence vanishes identically. -/
theorem killing_divergence_eq_neg_ricci
    (g : LorentzianMetric I₅ M) (D : Conn5)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn Model5 ∞ D.toFun U)
    (hc : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (K : Field5) {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (hK : ContMDiffOn I₅ (I₅).tangent ∞ (T% K) U) (hk : g.toPseudoRiemannianMetric.IsIntrinsicKillingOn K U)
    (e : Module.Basis (Fin 5) ℝ (TangentSpace I₅ p)) (he : IsLorentzOrthonormal g p e)
    (e_ext : Fin 5 → Field5) (he_val : ∀ a, e_ext a p = e a)
    (he_sm : ∀ a, ContMDiffOn I₅ (I₅).tangent ∞ (T% (e_ext a)) U) (d : Fin 5) :
    ∑ u : Fin 5, eta5 u * g.form p (secondCovariant D K (e_ext u) (e_ext u) p) (e d) =
      - ricciTensor D hreg ht p (K p) (e d) := by
  have hterm : ∀ u : Fin 5,
      g.form p (secondCovariant D K (e_ext u) (e_ext u) p) (e d) =
        - g.form p (curvatureTensor D hreg ht p (e u) (K p) (e d)) (e u) := by
    intro u
    rw [killing_second_covariant_derivative g.toPseudoRiemannianMetric D hreg hc ht
        K (e_ext u) (e_ext u) hU hp hK hk (he_sm u) (he_sm u), he_val u]
    exact curvatureTensor_metric_skew g.toPseudoRiemannianMetric D hc hreg ht p
      (e u) (K p) (e u) (e d)
  simp_rw [hterm, mul_neg, Finset.sum_neg_distrib]
  congr 1
  -- Compute `ricciTensor D hreg ht p (e d) (K p)` via trace in basis `e`
  rw [ricciTensor_symmetric D hreg ht p g.toPseudoRiemannianMetric hc (K p) (e d)]
  change _ = (LinearMap.trace ℝ (TangentSpace I₅ p))
    (((curvatureTensor D hreg ht p).flip (K p)).flip (e d) : TangentSpace I₅ p →ₗ[ℝ] TangentSpace I₅ p)
  rw [LinearMap.trace_eq_matrix_trace ℝ e]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.flip_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [lorentzOrthonormal_repr he]

/-- §3.4 Killing Lie invariance of the Killing 2-form `F_i(u, v) = g(∇_u K_i, v)`:
if `K_r` and `K_i` are commuting smooth intrinsic Killing fields (`∇_{K_r} K_i = ∇_{K_i} K_r`),
then in any point-normal orthonormal frame at `p`, `(ℒ_{K_r} F_i)(e_a, e_b) = 0`. -/
theorem killing_lie_invariance_F
    (g : LorentzianMetric I₅ M) (D : Conn5)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn Model5 ∞ D.toFun U)
    (hc : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (Kr Ki : Field5) {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (hKr : ContMDiffOn I₅ (I₅).tangent ∞ (T% Kr) U) (hKi : ContMDiffOn I₅ (I₅).tangent ∞ (T% Ki) U)
    (hkr : g.toPseudoRiemannianMetric.IsIntrinsicKillingOn Kr U)
    (hki : g.toPseudoRiemannianMetric.IsIntrinsicKillingOn Ki U)
    (hComm : ∀ q ∈ U, D Ki q (Kr q) = D Kr q (Ki q))
    (e : Module.Basis (Fin 5) ℝ (TangentSpace I₅ p)) (he : IsLorentzOrthonormal g p e)
    (e_ext : Fin 5 → Field5) (he_val : ∀ a, e_ext a p = e a)
    (he_sm : ∀ a, ContMDiffOn I₅ (I₅).tangent ∞ (T% (e_ext a)) U) (a b : Fin 5) :
    g.form p (secondCovariant D Ki Kr (e_ext a) p) (e b) +
    (∑ w : Fin 5, eta5 w * g.form p (D Kr p (e a)) (e w) * g.form p (D Ki p (e w)) (e b)) +
    (∑ w : Fin 5, eta5 w * g.form p (D Kr p (e b)) (e w) * g.form p (D Ki p (e a)) (e w)) = 0 := by
  -- Step 1: Collapse the two sums via basis expansion of `D Kr p (e a)` and `D Kr p (e b)`
  have hsum1 : (∑ w : Fin 5, eta5 w * g.form p (D Kr p (e a)) (e w) * g.form p (D Ki p (e w)) (e b)) =
      g.form p (D Ki p (D Kr p (e a))) (e b) := by
    have hexp : D Kr p (e a) = ∑ w : Fin 5, (eta5 w * g.form p (D Kr p (e a)) (e w)) • e w := by
      conv_lhs => rw [← e.sum_repr (D Kr p (e a))]
      refine Finset.sum_congr rfl fun w _ => by rw [lorentzOrthonormal_repr he]
    conv_rhs => rw [hexp, map_sum, map_sum]
    simp only [FunLike.coe_sum, Finset.sum_apply, map_smul,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hsum2 : (∑ w : Fin 5, eta5 w * g.form p (D Kr p (e b)) (e w) * g.form p (D Ki p (e a)) (e w)) =
      g.form p (D Ki p (e a)) (D Kr p (e b)) := by
    have hexp : D Kr p (e b) = ∑ w : Fin 5, (eta5 w * g.form p (D Kr p (e b)) (e w)) • e w := by
      conv_lhs => rw [← e.sum_repr (D Kr p (e b))]
      refine Finset.sum_congr rfl fun w _ => by rw [lorentzOrthonormal_repr he]
    conv_rhs => rw [hexp, map_sum]
    simp only [map_smul, smul_eq_mul]
  rw [hsum1, hsum2]
  -- Step 2: Differentiate `D Ki q (Kr q) = D Kr q (Ki q)` along `e_ext a` at `p`!
  have hdiff_comm :
      secondCovariant D Ki (e_ext a) Kr p + D Ki p (D Kr p (e a)) =
      secondCovariant D Kr (e_ext a) Ki p + D Kr p (D Ki p (e a)) := by
    have heq_on : ∀ᶠ q in 𝓝 p,
        along D Kr Ki q = along D Ki Kr q := by
      filter_upwards [hU.mem_nhds hp] with q hq
      exact hComm q hq
    have hmd_Kr : MDifferentiableAt I₅ (I₅).tangent (T% Kr) p :=
      (hKr.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
    have hmd_Ki : MDifferentiableAt I₅ (I₅).tangent (T% Ki) p :=
      (hKi.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
    have hmd_DKi := covAction_mdifferentiable D hU (hreg U hU) hp Ki hKi
    have hmd_DKr := covAction_mdifferentiable D hU (hreg U hU) hp Kr hKr
    have hmd_along1 : MDifferentiableAt I₅ (I₅).tangent (T% (along D Kr Ki)) p :=
      hmd_DKi.clm_bundle_apply hmd_Kr
    have hmd_along2 : MDifferentiableAt I₅ (I₅).tangent (T% (along D Ki Kr)) p :=
      hmd_DKr.clm_bundle_apply hmd_Ki
    have hD_eq : D (along D Kr Ki) p (e a) = D (along D Ki Kr) p (e a) := by
      have hloc := D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        hmd_along1 hmd_along2 Filter.univ_mem heq_on
      exact DFunLike.congr_fun hloc (e a)
    unfold secondCovariant
    rw [he_val a]
    have hl : (D (along D Kr Ki) p (e a) - D Ki p (D Kr p (e a))) + D Ki p (D Kr p (e a)) =
        D (along D Kr Ki) p (e a) := by abel
    have hr : (D (along D Ki Kr) p (e a) - D Kr p (D Ki p (e a))) + D Kr p (D Ki p (e a)) =
        D (along D Ki Kr) p (e a) := by abel
    rw [hl, hr, hD_eq]
  -- Step 3: Substitute `killing_second_covariant_derivative`, Bianchi identity, and Killing skew-symmetry
  have hK1 := killing_second_covariant_derivative g.toPseudoRiemannianMetric D hreg hc ht
    Ki Kr (e_ext a) hU hp hKi hki hKr (he_sm a)
  have hK2 := killing_second_covariant_derivative g.toPseudoRiemannianMetric D hreg hc ht
    Ki (e_ext a) Kr hU hp hKi hki (he_sm a) hKr
  have hK3 := killing_second_covariant_derivative g.toPseudoRiemannianMetric D hreg hc ht
    Kr (e_ext a) Ki hU hp hKr hkr (he_sm a) hKi
  have hskew_Kr : g.form p (D Kr p (D Ki p (e a))) (e b) + g.form p (D Kr p (e b)) (D Ki p (e a)) = 0 := by
    have hmd : ∀ q ∈ U, MDifferentiableAt I₅ (I₅).tangent (T% Kr) q := fun q hq =>
      (hKr.contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt (by simp)
    have hdef := (g.toPseudoRiemannianMetric.isIntrinsicKillingOn_iff_deformation D hc ht Kr U hmd).mp hkr p hp
    have := DFunLike.congr_fun (DFunLike.congr_fun hdef (D Ki p (e a))) (e b)
    simpa [PseudoRiemannianMetric.deformation] using this
  have hsymm_pair : g.form p (D Ki p (e a)) (D Kr p (e b)) = g.form p (D Kr p (e b)) (D Ki p (e a)) :=
    g.symmetric p _ _
  have hbianchi := curvatureTensor_bianchi D hreg ht p (Kr p) (Ki p) (e a)
  have hskew_R : curvatureTensor D hreg ht p (Ki p) (e a) (Kr p) =
      - curvatureTensor D hreg ht p (e a) (Ki p) (Kr p) := by
    have h1 := curvatureTensor_apply D hreg ht hU hp Ki (e_ext a) Kr hKi (he_sm a) hKr
    have h2 := curvatureTensor_apply D hreg ht hU hp (e_ext a) Ki Kr (he_sm a) hKi hKr
    rw [he_val a] at h1 h2
    rw [h1, h2]
    exact curvature_skew D Ki (e_ext a) Kr p
  have hcurv_sum :
      curvatureTensor D hreg ht p (Kr p) (Ki p) (e a) +
      curvatureTensor D hreg ht p (e a) (Kr p) (Ki p) -
      curvatureTensor D hreg ht p (e a) (Ki p) (Kr p) = 0 := by
    rw [hskew_R] at hbianchi
    have : curvatureTensor D hreg ht p (Kr p) (Ki p) (e a) +
        (- curvatureTensor D hreg ht p (e a) (Ki p) (Kr p)) +
        curvatureTensor D hreg ht p (e a) (Kr p) (Ki p) = 0 := hbianchi
    abel_nf at this ⊢
    exact this
  have hD_from_comm :
      D Ki p (D Kr p (e a)) =
        (curvatureTensor D hreg ht p (e a) (Kr p) (Ki p) -
          curvatureTensor D hreg ht p (e a) (Ki p) (Kr p)) +
        D Kr p (D Ki p (e a)) := by
    rw [hK2, hK3, he_val a] at hdiff_comm
    apply eq_of_sub_eq_zero
    have h0 := sub_eq_zero.mpr hdiff_comm
    abel_nf at h0 ⊢
    exact h0
  rw [hK1, he_val a, hD_from_comm, map_add, map_sub, _root_.add_apply,
      _root_.sub_apply, hsymm_pair]
  have hR0 : g.form p (curvatureTensor D hreg ht p (Kr p) (Ki p) (e a) +
      curvatureTensor D hreg ht p (e a) (Kr p) (Ki p) -
      curvatureTensor D hreg ht p (e a) (Ki p) (Kr p)) (e b) = 0 := by
    rw [hcurv_sum, map_zero, _root_.zero_apply]
  rw [map_sub, map_add, _root_.sub_apply, _root_.add_apply] at hR0
  linarith

/-- §3.4 Frobenius involutivity of the orthogonal 2-plane distribution:
at any point `p` where the `3×3` Killing Gram matrix `G_{rs} = g(K_r p, K_s p)` is
nondegenerate (`det G ≠ 0`), vanishing of the circularity 5-form
`K₀^♭ ∧ K₁^♭ ∧ K₂^♭ ∧ dK_i^♭ = 0` for all `i : Fin 3` implies that for any two vectors
`u, v` orthogonal to `K₀, K₁, K₂`, we have `dK_i^♭(u, v) = 0`.
Equivalently, for smooth vector fields `U, V` orthogonal to `K₀, K₁, K₂`, their Lie bracket
`[U, V] = D V p (U p) - D U p (V p)` is orthogonal to `K₀, K₁, K₂`. -/
theorem frobenius_involutivity_of_circularity
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : V → V → ℝ) (hgsymm : ∀ x y, g x y = g y x)
    (K : Fin 3 → V) (F : Fin 3 → V → V → ℝ)
    (hFskew : ∀ i x y, F i x y = - F i y x)
    (u v : V)
    (hu : ∀ r : Fin 3, g (K r) u = 0)
    (hv : ∀ r : Fin 3, g (K r) v = 0)
    (hGramDet : (Matrix.of fun r s : Fin 3 => g (K r) (K s)).det ≠ 0)
    (hCirc : ∀ i : Fin 3,
      wedge5 (fun x => g (K 0) x) (fun x => g (K 1) x) (fun x => g (K 2) x) (F i)
        ![K 0, K 1, K 2, u, v] = 0) :
    ∀ i : Fin 3, F i u v = 0 := by
  intro i
  let G : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r s => g (K r) (K s)
  let w : Fin 5 → V := ![K 0, K 1, K 2, u, v]
  have hw0 : ∀ r : Fin 3, g (K r) (w 3) = 0 := hu
  have hw1 : ∀ r : Fin 3, g (K r) (w 4) = 0 := hv
  -- Evaluate `wedge5` on `![K 0, K 1, K 2, u, v]`: only permutations mapping `{0,1,2}` to `{0,1,2}`
  -- and `{3,4}` to `{3,4}` contribute!
  have hval : wedge5 (fun x => g (K 0) x) (fun x => g (K 1) x) (fun x => g (K 2) x) (F i) w =
      2 * G.det * F i u v := by
    unfold wedge5
    let good : Finset (Equiv.Perm (Fin 5)) :=
      Finset.univ.filter fun σ => (σ 0).val < 3 ∧ (σ 1).val < 3 ∧ (σ 2).val < 3
    have hzero_bad : ∀ σ : Equiv.Perm (Fin 5), σ ∉ good →
        (Equiv.Perm.sign σ : ℝ) * g (K 0) (w (σ 0)) * g (K 1) (w (σ 1)) *
          g (K 2) (w (σ 2)) * F i (w (σ 3)) (w (σ 4)) = 0 := by
      intro σ hσ
      simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hσ
      have hge3 : ∀ x : Fin 5, 3 ≤ x.val → x = 3 ∨ x = 4 := by
        intro x hx
        fin_cases x
        · exact absurd hx (by decide)
        · exact absurd hx (by decide)
        · exact absurd hx (by decide)
        · left; rfl
        · right; rfl
      rcases hσ with h | h | h
      · rcases hge3 (σ 0) h with h3 | h4
        · simp [h3, hw0]
        · simp [h4, hw1]
      · rcases hge3 (σ 1) h with h3 | h4
        · simp [h3, hw0]
        · simp [h4, hw1]
      · rcases hge3 (σ 2) h with h3 | h4
        · simp [h3, hw0]
        · simp [h4, hw1]
    rw [← Finset.sum_subset (Finset.subset_univ good) (fun σ _ hσ => hzero_bad σ hσ)]
    -- Embed `Perm (Fin 3) × Perm (Fin 2)` into `good`
    let emb : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 2) → Equiv.Perm (Fin 5) := fun ⟨τ, ρ⟩ =>
      { toFun := fun x =>
          if h : x.val < 3 then ⟨(τ ⟨x.val, h⟩).val, by omega⟩
          else ⟨(ρ ⟨x.val - 3, by omega⟩).val + 3, by omega⟩
        invFun := fun x =>
          if h : x.val < 3 then ⟨(τ.symm ⟨x.val, h⟩).val, by omega⟩
          else ⟨(ρ.symm ⟨x.val - 3, by omega⟩).val + 3, by omega⟩
        left_inv := fun x => by
          by_cases hx : x.val < 3
          · have hlt : (τ ⟨x.val, hx⟩).val < 3 := (τ ⟨x.val, hx⟩).isLt
            ext; simp [hx, hlt]
          · have hge : ¬ ((ρ ⟨x.val - 3, by omega⟩).val + 3 < 3) := by omega
            ext; simp [hx, hge]; omega
        right_inv := fun x => by
          by_cases hx : x.val < 3
          · have hlt : (τ.symm ⟨x.val, hx⟩).val < 3 := (τ.symm ⟨x.val, hx⟩).isLt
            ext; simp [hx, hlt]
          · have hge : ¬ ((ρ.symm ⟨x.val - 3, by omega⟩).val + 3 < 3) := by omega
            ext; simp [hx, hge]; omega }
    have hemb_inj : Function.Injective emb := by
      rintro ⟨τ₁, ρ₁⟩ ⟨τ₂, ρ₂⟩ heq
      ext x
      · have h := congrArg (fun σ => (σ ⟨x.val, by omega⟩).val) heq
        simpa [emb, x.isLt] using h
      · have h := congrArg (fun σ => (σ ⟨x.val + 3, by omega⟩).val) heq
        have hlt : ¬ (x.val + 3 < 3) := by omega
        simp [emb, hlt] at h
        exact h
    have hemb_img : Finset.univ.image emb = good := by
      ext σ
      simp only [Finset.mem_image, Finset.mem_univ, true_and, good, Finset.mem_filter]
      constructor
      · rintro ⟨⟨τ, ρ⟩, rfl⟩
        refine ⟨?_, ?_, ?_⟩ <;> simp [emb]
      · rintro ⟨h0, h1, h2⟩
        have hlt3 : ∀ x : Fin 5, x.val < 3 → (σ x).val < 3 := by
          intro x hx; fin_cases x; exact h0; exact h1; exact h2; exact absurd hx (by decide); exact absurd hx (by decide)
        have hge3 : ∀ x : Fin 5, 3 ≤ x.val → 3 ≤ (σ x).val := by
          intro x hx
          by_contra hlt
          push Not at hlt
          -- Then σ maps 4 elements `{0,1,2,x}` into `{0,1,2}`, impossible by pigeonhole!
          let S : Finset (Fin 5) := {0, 1, 2, x}
          have hcardS : S.card = 4 := by
            have hx0 : x ≠ 0 := by intro h; subst h; omega
            have hx1 : x ≠ 1 := by intro h; subst h; omega
            have hx2 : x ≠ 2 := by intro h; subst h; omega
            simp [S, hx0.symm, hx1.symm, hx2.symm]
          have himg : S.image σ ⊆ {0, 1, 2} := by
            intro y hy
            obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
            have hzlt : (σ z).val < 3 := by
              simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl | rfl
              · exact h0
              · exact h1
              · exact h2
              · exact hlt
            have : σ z = 0 ∨ σ z = 1 ∨ σ z = 2 := by
              generalize σ z = y' at hzlt
              fin_cases y'
              · left; rfl
              · right; left; rfl
              · right; right; rfl
              · exact absurd hzlt (by decide)
              · exact absurd hzlt (by decide)
            simp [this]
          have hle := Finset.card_le_card himg
          rw [Finset.card_image_of_injective S σ.injective, hcardS] at hle
          norm_num at hle
        have hτ_inj : Function.Injective (fun x : Fin 3 => (⟨(σ ⟨x.val, by omega⟩).val, hlt3 _ x.isLt⟩ : Fin 3)) := by
          intro x y hxy
          have hv : (σ ⟨x.val, by omega⟩).val = (σ ⟨y.val, by omega⟩).val := by simpa using congrArg Fin.val hxy
          have hσeq : σ ⟨x.val, by omega⟩ = σ ⟨y.val, by omega⟩ := Fin.ext hv
          have hinj := congrArg Fin.val (σ.injective hσeq)
          exact Fin.ext hinj
        let τ : Equiv.Perm (Fin 3) :=
          Equiv.ofBijective _ ⟨hτ_inj, Finite.injective_iff_surjective.mp hτ_inj⟩
        have hρ_inj : Function.Injective (fun x : Fin 2 => (⟨(σ ⟨x.val + 3, by omega⟩).val - 3, by
            have := hge3 ⟨x.val + 3, by omega⟩ (show 3 ≤ (⟨x.val + 3, by omega⟩ : Fin 5).val by dsimp; omega)
            omega⟩ : Fin 2)) := by
          intro x y hxy
          have hx := hge3 ⟨x.val + 3, by omega⟩ (show 3 ≤ (⟨x.val + 3, by omega⟩ : Fin 5).val by dsimp; omega)
          have hy := hge3 ⟨y.val + 3, by omega⟩ (show 3 ≤ (⟨y.val + 3, by omega⟩ : Fin 5).val by dsimp; omega)
          have hv : (σ ⟨x.val + 3, by omega⟩).val - 3 = (σ ⟨y.val + 3, by omega⟩).val - 3 := by
            simpa using congrArg Fin.val hxy
          have hσeq : σ ⟨x.val + 3, by omega⟩ = σ ⟨y.val + 3, by omega⟩ := Fin.ext (by omega)
          have hinj := congrArg Fin.val (σ.injective hσeq)
          exact Fin.ext (by dsimp at hinj; omega)
        let ρ : Equiv.Perm (Fin 2) :=
          Equiv.ofBijective _ ⟨hρ_inj, Finite.injective_iff_surjective.mp hρ_inj⟩
        refine ⟨(τ, ρ), ?_⟩
        ext x
        by_cases hx : x.val < 3
        · simp [emb, τ, hx]
        · have hx3 : 3 ≤ x.val := by omega
          have hσx := hge3 x hx3
          have hx' : x.val - 3 + 3 = x.val := by omega
          simp [emb, ρ, hx, hx']
          omega
    -- Sign of `emb (τ, ρ)` is `sign τ * sign ρ` (by checking on `Perm (Fin 3) × Perm (Fin 2)`,
    -- which has only 12 elements, via `decide`!)
    have hsign : ∀ p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 2),
        Equiv.Perm.sign (emb p) = Equiv.Perm.sign p.1 * Equiv.Perm.sign p.2 := by
      decide
    rw [← hemb_img, Finset.sum_image (fun x _ y _ h => hemb_inj h), Fintype.sum_prod_type]
    -- Factor out the `Perm (Fin 2)` sum (`= 2 * F i u v`) and the `Perm (Fin 3)` sum (`= G.det`)
    have hinner : ∀ τ : Equiv.Perm (Fin 3),
        (∑ ρ : Equiv.Perm (Fin 2),
          (Equiv.Perm.sign (emb (τ, ρ)) : ℝ) *
            g (K 0) (w (emb (τ, ρ) 0)) * g (K 1) (w (emb (τ, ρ) 1)) *
            g (K 2) (w (emb (τ, ρ) 2)) * F i (w (emb (τ, ρ) 3)) (w (emb (τ, ρ) 4))) =
        ((Equiv.Perm.sign τ : ℝ) * G 0 (τ 0) * G 1 (τ 1) * G 2 (τ 2)) * (2 * F i u v) := by
      intro τ
      have hwK : ∀ j : Fin 3, w ⟨j.val, by omega⟩ = K j := fun j => by fin_cases j <;> rfl
      have hrho : (∑ ρ : Equiv.Perm (Fin 2),
          (Equiv.Perm.sign ρ : ℝ) * F i (w (emb (τ, ρ) 3)) (w (emb (τ, ρ) 4))) = 2 * F i u v := by
        have huniv2 : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
          decide
        rw [huniv2, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1)]
        have h13 : emb (τ, 1) 3 = 3 := by ext; simp [emb]
        have h14 : emb (τ, 1) 4 = 4 := by ext; simp [emb]
        have hs3 : emb (τ, Equiv.swap 0 1) 3 = 4 := by ext; simp [emb]
        have hs4 : emb (τ, Equiv.swap 0 1) 4 = 3 := by ext; simp [emb]
        rw [h13, h14, hs3, hs4, Equiv.Perm.sign_one,
            Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
        have hw3 : w 3 = u := rfl
        have hw4 : w 4 = v := rfl
        rw [hw3, hw4]
        push_cast
        rw [hFskew i v u]
        ring
      calc ∑ ρ : Equiv.Perm (Fin 2),
            (Equiv.Perm.sign (emb (τ, ρ)) : ℝ) *
              g (K 0) (w (emb (τ, ρ) 0)) * g (K 1) (w (emb (τ, ρ) 1)) *
              g (K 2) (w (emb (τ, ρ) 2)) * F i (w (emb (τ, ρ) 3)) (w (emb (τ, ρ) 4))
          = ((Equiv.Perm.sign τ : ℝ) * G 0 (τ 0) * G 1 (τ 1) * G 2 (τ 2)) *
              (∑ ρ : Equiv.Perm (Fin 2),
                (Equiv.Perm.sign ρ : ℝ) * F i (w (emb (τ, ρ) 3)) (w (emb (τ, ρ) 4))) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ρ _ => ?_
              rw [hsign (τ, ρ)]
              have he0 : w (emb (τ, ρ) 0) = K (τ 0) := hwK (τ 0)
              have he1 : w (emb (τ, ρ) 1) = K (τ 1) := hwK (τ 1)
              have he2 : w (emb (τ, ρ) 2) = K (τ 2) := hwK (τ 2)
              rw [he0, he1, he2]
              simp only [Units.val_mul, Int.cast_mul, G, Matrix.of_apply]
              ring
        _ = _ := by rw [hrho]
    simp_rw [hinner, ← Finset.sum_mul]
    have hdet : (∑ τ : Equiv.Perm (Fin 3),
        (Equiv.Perm.sign τ : ℝ) * G 0 (τ 0) * G 1 (τ 1) * G 2 (τ 2)) = G.det := by
      rw [Matrix.det_apply']
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Fin.prod_univ_three]
      simp only [G, Matrix.of_apply]
      rw [hgsymm (K (τ 0)) (K 0), hgsymm (K (τ 1)) (K 1), hgsymm (K (τ 2)) (K 2)]
      ring
    rw [hdet]
    ring
  have hzero := hCirc i
  rw [hval] at hzero
  have h2G : 2 * G.det ≠ 0 := mul_ne_zero two_ne_zero hGramDet
  exact (mul_eq_zero.mp hzero).resolve_left h2G


/-- §3.4 Unifying 5D vacuum circularity vanishing of twist derivatives:
on a 5D vacuum Lorentzian manifold (`ricciTensor = 0` at `p ∈ U`) with three commuting smooth
intrinsic Killing fields `K : Fin 3 → Field5`, in any point-normal Lorentzian orthonormal frame
`e_ext` at `p`, the frame derivative of the twist contraction `★(dK_i^♭)(K₀, K₁, K₂)` along
every basis direction `e_m` vanishes identically. -/
theorem vacuum_circularity_twist_deriv_zero
    (g : LorentzianMetric I₅ M) (D : Conn5)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn Model5 ∞ D.toFun U)
    (hc : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (K : Fin 3 → Field5) {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (hK : ∀ r, ContMDiffOn I₅ (I₅).tangent ∞ (T% (K r)) U)
    (hk : ∀ r, g.toPseudoRiemannianMetric.IsIntrinsicKillingOn (K r) U)
    (hComm : ∀ r s : Fin 3, ∀ q ∈ U, D (K s) q (K r q) = D (K r) q (K s q))
    (hVac : ∀ u v : TangentSpace I₅ p, ricciTensor D hreg ht p u v = 0)
    (e : Module.Basis (Fin 5) ℝ (TangentSpace I₅ p)) (he : IsLorentzOrthonormal g p e)
    (e_ext : Fin 5 → Field5) (he_val : ∀ a, e_ext a p = e a)
    (he_sm : ∀ a, ContMDiffOn I₅ (I₅).tangent ∞ (T% (e_ext a)) U)
    (i : Fin 3) (m : Fin 5) :
    let Kc : Fin 3 → Fin 5 → ℝ := fun r a => e.repr (K r p) a
    let dKc : Fin 3 → Fin 5 → Fin 5 → ℝ := fun r a b => eta5 b * g.form p (D (K r) p (e a)) (e b)
    let Fi : Fin 5 → Fin 5 → ℝ := fun u v => g.form p (D (K i) p (e u)) (e v)
    let dFi : Fin 5 → Fin 5 → Fin 5 → ℝ := fun q u v =>
      g.form p (secondCovariant D (K i) (e_ext q) (e_ext u) p) (e v)
    let η : Fin 5 → Fin 5 → Fin 5 → ℝ := fun a b c =>
      (1 / 2 : ℝ) * ∑ u : Fin 5, ∑ v : Fin 5, eps5 ![u, v, a, b, c] * eta5 u * eta5 v * Fi u v
    let dη : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ := fun q a b c =>
      hodge3Deriv (fun q' u v => eta5 u * eta5 v * dFi q' u v) q a b c
    (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5,
      (dKc 0 m a * Kc 1 b * Kc 2 c + Kc 0 a * dKc 1 m b * Kc 2 c + Kc 0 a * Kc 1 b * dKc 2 m c) *
        η a b c) +
    (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, Kc 0 a * Kc 1 b * Kc 2 c * dη m a b c) = 0 := by
  intro Kc dKc Fi dFi η dη
  -- 1. Skew-symmetry of `Fi` and `dFi` from the Killing equation
  have hKillingSkew : ∀ (r : Fin 3) (u v : TangentSpace I₅ p),
      g.form p (D (K r) p u) v + g.form p (D (K r) p v) u = 0 := by
    intro r u v
    have hmd : ∀ q ∈ U, MDifferentiableAt I₅ (I₅).tangent (T% (K r)) q := fun q hq =>
      ((hK r).contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt (by simp)
    have hdef := (g.toPseudoRiemannianMetric.isIntrinsicKillingOn_iff_deformation D hc ht (K r) U hmd).mp (hk r) p hp
    simpa [PseudoRiemannianMetric.deformation] using DFunLike.congr_fun (DFunLike.congr_fun hdef u) v
  have hdFi_skew : ∀ q u v, eta5 u * eta5 v * dFi q u v = -(eta5 v * eta5 u * dFi q v u) := by
    intro q u v
    have h1 := killing_second_covariant_derivative g.toPseudoRiemannianMetric D hreg hc ht
      (K i) (e_ext q) (e_ext u) hU hp (hK i) (hk i) (he_sm q) (he_sm u)
    have h2 := killing_second_covariant_derivative g.toPseudoRiemannianMetric D hreg hc ht
      (K i) (e_ext q) (e_ext v) hU hp (hK i) (hk i) (he_sm q) (he_sm v)
    have hsk := curvatureTensor_metric_skew g.toPseudoRiemannianMetric D hc hreg ht p
      (e q) (K i p) (e u) (e v)
    simp only [dFi, h1, h2, he_val]
    rw [hsk]
    ring
  -- 2. Coordinate commutation `∑ u, Kc r u * dKc s u w = ∑ u, Kc s u * dKc r u w`
  have hComm_coord : ∀ (r s : Fin 3) (w : Fin 5),
      ∑ u : Fin 5, Kc r u * dKc s u w = ∑ u : Fin 5, Kc s u * dKc r u w := by
    intro r s w
    have hre : ∀ r' s', ∑ u : Fin 5, Kc r' u * dKc s' u w =
        eta5 w * g.form p (D (K s') p (K r' p)) (e w) := by
      intro r' s'
      have hexp : K r' p = ∑ u : Fin 5, Kc r' u • e u := (e.sum_repr (K r' p)).symm
      conv_rhs => rw [hexp, map_sum, map_sum]
      simp only [FunLike.coe_sum, Finset.sum_apply, map_smul, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul, Finset.mul_sum, dKc]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [hre r s, hre s r, hComm r s p hp]
  -- 3. `η` is skew in `(1,2)` and `(2,3)`
  have hη12 : ∀ a b c, η b a c = -η a b c := by
    intro a b c
    dsimp only [η]
    rw [← mul_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hsw : ![u, v, b, a, c] = ![u, v, a, b, c] ∘ Equiv.swap (2 : Fin 5) 3 := by
      ext x; fin_cases x <;> rfl
    rw [hsw, eps5_comp_swap _ (by decide : (2 : Fin 5) ≠ 3)]; ring
  have hη23 : ∀ a b c, η a c b = -η a b c := by
    intro a b c
    dsimp only [η]
    rw [← mul_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hsw : ![u, v, a, c, b] = ![u, v, a, b, c] ∘ Equiv.swap (3 : Fin 5) 4 := by
      ext x; fin_cases x <;> rfl
    rw [hsw, eps5_comp_swap _ (by decide : (3 : Fin 5) ≠ 4)]; ring
  -- 4. Lie invariance of `η` along every `K r` via `killing_lie_invariance_F` + `lie_invariance_hodge3`
  have hLie_η : ∀ (r : Fin 3) (a b c : Fin 5),
      (∑ u : Fin 5, Kc r u * dη u a b c) +
      (∑ w : Fin 5, dKc r a w * η w b c) +
      (∑ w : Fin 5, dKc r b w * η a w c) +
      (∑ w : Fin 5, dKc r c w * η a b w) = 0 := by
    intro r a b c
    let Ar : Fin 5 → Fin 5 → ℝ := fun u v => g.form p (D (K r) p (e u)) (e v)
    have hAskew : ∀ u v, Ar u v = -Ar v u := fun u v => by
      have := hKillingSkew r (e u) (e v); simp only [Ar]; linarith
    let dFi_Kr : Fin 5 → Fin 5 → ℝ := fun u v =>
      g.form p (secondCovariant D (K i) (K r) (e_ext u) p) (e v)
    have hLieF : ∀ u v, dFi_Kr u v +
        (∑ w, eta5 w * Ar u w * Fi w v) + (∑ w, eta5 w * Ar v w * Fi u w) = 0 := fun u v =>
      killing_lie_invariance_F g D hreg hc ht (K r) (K i) hU hp (hK r) (hK i) (hk r) (hk i)
        (hComm r i) e he e_ext he_val he_sm u v
    have hlin : ∑ u : Fin 5, Kc r u * dη u a b c =
        (1 / 2 : ℝ) * ∑ u : Fin 5, ∑ v : Fin 5, eps5 ![u, v, a, b, c] * eta5 u * eta5 v * dFi_Kr u v := by
      -- Expand `secondCovariant D (K i) (K r) (e_ext u) p = ∑ q, Kc r q • secondCovariant D (K i) (e_ext q) (e_ext u) p`
      have hsc_lin : ∀ u v : Fin 5, dFi_Kr u v = ∑ q : Fin 5, Kc r q * dFi q u v := by
        intro u v
        have h1 := killing_second_covariant_derivative g.toPseudoRiemannianMetric D hreg hc ht
          (K i) (K r) (e_ext u) hU hp (hK i) (hk i) (hK r) (he_sm u)
        have hq : ∀ q, secondCovariant D (K i) (e_ext q) (e_ext u) p =
            curvatureTensor D hreg ht p (e q) (K i p) (e u) := fun q => by
          simpa [he_val] using killing_second_covariant_derivative g.toPseudoRiemannianMetric D hreg hc ht
            (K i) (e_ext q) (e_ext u) hU hp (hK i) (hk i) (he_sm q) (he_sm u)
        simp only [dFi_Kr, dFi, h1, hq, he_val]
        have hexp : K r p = ∑ q : Fin 5, Kc r q • e q := (e.sum_repr (K r p)).symm
        conv_lhs => rw [hexp, map_sum, _root_.sum_apply, _root_.sum_apply, map_sum]
        simp only [FunLike.coe_sum, Finset.sum_apply, map_smul, _root_.smul_apply,
          FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      let E0 : Fin 5 → Fin 5 → ℝ := fun u v => eps5 ![u, v, a, b, c]
      change ∑ q, Kc r q * ((1 / 2 : ℝ) * ∑ u, ∑ v, E0 u v * (eta5 u * eta5 v * dFi q u v)) =
        (1 / 2 : ℝ) * ∑ u, ∑ v, E0 u v * eta5 u * eta5 v * dFi_Kr u v
      simp_rw [hsc_lin, Finset.mul_sum]
      calc ∑ q, ∑ u, ∑ v, Kc r q * ((1 / 2 : ℝ) * (E0 u v * (eta5 u * eta5 v * dFi q u v)))
          = ∑ u, ∑ q, ∑ v, Kc r q * ((1 / 2 : ℝ) * (E0 u v * (eta5 u * eta5 v * dFi q u v))) :=
              Finset.sum_comm
        _ = ∑ u, ∑ v, ∑ q, Kc r q * ((1 / 2 : ℝ) * (E0 u v * (eta5 u * eta5 v * dFi q u v))) :=
              Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = ∑ u, ∑ v, ∑ q, (1 / 2 : ℝ) * (E0 u v * eta5 u * eta5 v * (Kc r q * dFi q u v)) :=
              Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
                Finset.sum_congr rfl fun q _ => by ring
    rw [hlin]
    exact lie_invariance_hodge3 Fi dFi_Kr Ar hAskew hLieF a b c
  -- 5. Apply Cartan's magic formula and `hodge3_extDeriv_eq_neg_div` + vacuum divergence vanishing
  have hreord :
      (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5,
        (dKc 0 m a * Kc 1 b * Kc 2 c + Kc 0 a * dKc 1 m b * Kc 2 c + Kc 0 a * Kc 1 b * dKc 2 m c) *
          η a b c) +
      (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, Kc 0 a * Kc 1 b * Kc 2 c * dη m a b c) =
      (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, Kc 0 a * Kc 1 b * Kc 2 c * dη m a b c) +
      (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, dKc 0 m a * Kc 1 b * Kc 2 c * η a b c) +
      (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, Kc 0 a * dKc 1 m b * Kc 2 c * η a b c) +
      (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, Kc 0 a * Kc 1 b * dKc 2 m c * η a b c) := by
    simp only [add_mul, Finset.sum_add_distrib]
    ring
  rw [hreord, cartan_magic_3form_deriv η hη12 hη23 dη Kc dKc hComm_coord hLie_η m]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
  have hd_zero : dη m a b c - dη a m b c + dη b m a c - dη c m a b = 0 := by
    rw [hodge3_extDeriv_eq_neg_div _ hdFi_skew m a b c]
    have hdiv : ∀ d : Fin 5, ∑ u : Fin 5, eta5 u * eta5 d * dFi u u d = 0 := by
      intro d
      have hdiv0 := killing_divergence_eq_neg_ricci g D hreg hc ht (K i) hU hp (hK i) (hk i)
        e he e_ext he_val he_sm d
      rw [hVac (K i p) (e d), neg_zero] at hdiv0
      have hfact : (∑ u : Fin 5, eta5 u * eta5 d * dFi u u d) =
          eta5 d * (∑ u : Fin 5, eta5 u * dFi u u d) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [hfact, hdiv0, mul_zero]
    simp [hdiv]
  rw [hd_zero, mul_zero]

omit [ChartedSpace Model5 M] [IsManifold 𝓘(ℝ, Model5) ∞ M] in
/-- §3.4 Connected-domain axis vanishing of circularity scalars:
if a continuous scalar `c : M → ℝ` is locally constant on an open connected subset `U ⊆ M`
and vanishes at one axis point `p₀ ∈ U`, then `c` vanishes identically on `U`. -/
theorem circularity_const_zero_of_axis_vanishing
    {U : Set M} (hU_conn : IsPreconnected U)
    {c : M → ℝ} (hLocConst : ∀ p ∈ U, ∀ᶠ q in 𝓝 p, c q = c p)
    {p₀ : M} (hp₀ : p₀ ∈ U) (haxis : c p₀ = 0) :
    ∀ p ∈ U, c p = 0 := by
  let S₀ : Set M := {p | c p = 0}
  let S₁ : Set M := {p | c p ≠ 0}
  have hopen₀ : ∀ p ∈ U ∩ S₀, ∃ V, IsOpen V ∧ p ∈ V ∧ V ⊆ S₀ := by
    rintro p ⟨hpU, hp0⟩
    obtain ⟨V, hVsub, hVo, hpV⟩ := mem_nhds_iff.mp (hLocConst p hpU)
    exact ⟨V, hVo, hpV, fun q hq => (hVsub hq).trans hp0⟩
  have hopen₁ : ∀ p ∈ U ∩ S₁, ∃ V, IsOpen V ∧ p ∈ V ∧ V ⊆ S₁ := by
    rintro p ⟨hpU, hp1⟩
    obtain ⟨V, hVsub, hVo, hpV⟩ := mem_nhds_iff.mp (hLocConst p hpU)
    refine ⟨V, hVo, hpV, fun q hq => ?_⟩
    change c q ≠ 0
    have hcq : c q = c p := hVsub hq
    rw [hcq]
    exact hp1
  choose V₀ hV₀o hpV₀ hV₀sub using hopen₀
  choose V₁ hV₁o hpV₁ hV₁sub using hopen₁
  let W₀ : Set M := ⋃ p : ↑(U ∩ S₀), V₀ p.1 p.2
  let W₁ : Set M := ⋃ p : ↑(U ∩ S₁), V₁ p.1 p.2
  have hW₀o : IsOpen W₀ := isOpen_iUnion fun p => hV₀o p.1 p.2
  have hW₁o : IsOpen W₁ := isOpen_iUnion fun p => hV₁o p.1 p.2
  have hUW : U ⊆ W₀ ∪ W₁ := fun p hp => by
    by_cases h0 : c p = 0
    · left; exact Set.mem_iUnion.mpr ⟨⟨p, hp, h0⟩, hpV₀ p ⟨hp, h0⟩⟩
    · right; exact Set.mem_iUnion.mpr ⟨⟨p, hp, h0⟩, hpV₁ p ⟨hp, h0⟩⟩
  have hW₀_sub : W₀ ⊆ S₀ := Set.iUnion_subset fun p => hV₀sub p.1 p.2
  have hW₁_sub : W₁ ⊆ S₁ := Set.iUnion_subset fun p => hV₁sub p.1 p.2
  have hne₀ : (U ∩ W₀).Nonempty :=
    ⟨p₀, hp₀, Set.mem_iUnion.mpr ⟨⟨p₀, hp₀, haxis⟩, hpV₀ p₀ ⟨hp₀, haxis⟩⟩⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨p₁, hp₁U, hp₁ne⟩ := hnot
  have hne₁ : (U ∩ W₁).Nonempty :=
    ⟨p₁, hp₁U, Set.mem_iUnion.mpr ⟨⟨p₁, hp₁U, hp₁ne⟩, hpV₁ p₁ ⟨hp₁U, hp₁ne⟩⟩⟩
  obtain ⟨q, _, hqW₀, hqW₁⟩ := hU_conn W₀ W₁ hW₀o hW₁o hUW hne₀ hne₁
  exact hW₁_sub hqW₁ (hW₀_sub hqW₀)

end ManifoldCircularity

end

end TruthMines.Results.VacuumBlackLensNonexistence.OrbitSpace
