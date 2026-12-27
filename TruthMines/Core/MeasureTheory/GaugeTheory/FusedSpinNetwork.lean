module

public import TruthMines.Core.MeasureTheory.GaugeTheory.FusedSpinCone
public import Mathlib.Analysis.Normed.Group.Constructions

/-!
# Two local tests for a finite spin network with boundary values

The matrix entries are general linear maps bounded by their scalar
weights. In the Gaussian application each nonzero bond is a multiple
of an isometry, and parallel bonds may be combined.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.FusedSpin

open scoped InnerProductSpace

structure Network (ι E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  H : ι → E
  J : ι → ι → E →ₗ[ℝ] E
  w : ι → ι → ℝ
  nonneg : ∀ i j, 0 ≤ w i j
  bound : ∀ i j u, ‖J i j u‖ ≤ w i j * ‖u‖
  symm : ∀ i j, w i j = w j i
  adj : ∀ i j u v, ⟪u, J i j v⟫_ℝ = ⟪v, J j i u⟫_ℝ

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Network

variable (M : Network ι E)

def row (i : ι) := ∑ j, M.w i j

def near (z : ι → E) (i : ι) := ∑ j, M.J i j (z j)

def force (z : ι → E) (i : ι) := M.H i + M.near z i

def slack (x : ι → E) (i : ι) := M.row i - ⟪x i,M.near x i⟫_ℝ

def base (c : ℝ) (x : ι → E) (i : ι) := c • M.H i + M.near x i

theorem row_nonneg (i : ι) : 0 ≤ M.row i :=
  Finset.sum_nonneg fun j _ => M.nonneg i j

theorem diff (i : ι) (z u : ι → E) (a r : ℝ)
    (h : ∀ j, ‖z j - a • u j‖ ≤ r) :
    ‖M.near z i - a • M.near u i‖ ≤ r * M.row i := by
  rw [near, near, Finset.smul_sum, ← Finset.sum_sub_distrib, row, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← map_smul, ← map_sub, mul_comm r]
  exact (M.bound i j _).trans (mul_le_mul_of_nonneg_left (h j) (M.nonneg i j))

theorem dist_force (i : ι) (z u : ι → E) :
    dist (M.force z i) (M.force u i) ≤ dist z u * M.row i := by
  have h (j : ι) : ‖z j - (1:ℝ) • u j‖ ≤ dist z u := by
    rw [one_smul, ← dist_eq_norm]
    exact dist_le_pi_dist z u j
  rw [force, force, dist_eq_norm, add_sub_add_left_eq_sub]
  simpa only [one_smul] using M.diff i z u 1 (dist z u) h

end Network

/-- Numerical data for a pair of cap and radial tests.
Here m includes the inverse coupling. -/
structure Params where
  c : ℝ
  s : ℝ
  D : ℝ
  K : ℝ
  m : ℝ
  ρ : ℝ
  cpos : 0 < c
  cle : c ≤ 1
  sn : 0 ≤ s
  circle : s^2+c^2 = 1
  Dn : 0 ≤ D
  Kn : 0 ≤ K
  chord : 1+D^2-2*D*c ≤ K^2
  mpos : 0 < m
  extra : 0 < ρ

/-- Both tests refer only to the configuration x, evaluated at active sites.
Spins outside A are fixed to x throughout. -/
structure Cert (M : Network ι E) (p : Params) (A : Set ι) (x : ι → E) : Prop where
  unit : ∀ i, ‖x i‖ = 1
  cone : ∀ i ∈ A, p.c * ‖side (x i) (M.base p.c x i)‖ ≤
    p.s * (p.c * ⟪x i,M.H i⟫_ℝ - M.slack x i)
  radial : ∀ i ∈ A, p.m + (1+p.ρ+p.K-p.D) * M.row i + p.D * M.slack x i ≤
    ⟪x i,M.H i⟫_ℝ

def caps (p : Params) (A : Set ι) (x : ι → E) : Set (ι → E) :=
  {z | ∀ i, ‖z i‖ = 1 ∧ p.c ≤ ⟪x i,z i⟫_ℝ ∧ (i ∉ A → z i = x i)}

namespace Cert

variable {M : Network ι E} {p : Params} {A : Set ι} {x z : ι → E} (H : Cert M p A x)

include H

theorem mem_caps : x ∈ caps p A x := by
  intro i
  refine ⟨H.unit i, ?_, fun _ => rfl⟩
  rw [real_inner_self_eq_norm_sq, H.unit, one_pow]
  exact p.cle

theorem project (hz : z ∈ caps p A x) {i : ι} (hi : i ∈ A) :
    p.m + (1+p.ρ) * M.row i ≤ ⟪x i,M.force z i⟫_ℝ := by
  have h (j : ι) : ‖z j-p.D • x j‖ ≤ p.K :=
    cap_error (H.unit j) (hz j).1 (hz j).2.1 p.Dn p.Kn p.chord
  have hn := M.diff i z x p.D p.K h
  have hu := neg_le_of_abs_le (abs_real_inner_le_norm (x i) (M.near z i - p.D • M.near x i))
  rw [H.unit, one_mul, inner_sub_right, real_inner_smul_right] at hu
  have htest := H.radial i hi
  rw [Network.slack] at htest
  rw [Network.force, inner_add_right]
  linarith only [hu, hn, htest]

theorem lower (hz : z ∈ caps p A x) {i : ι} (hi : i ∈ A) :
    p.m + (1+p.ρ) * M.row i ≤ ‖M.force z i‖ := by
  simpa only [H.unit, one_mul] using
    (H.project hz hi).trans (real_inner_le_norm _ _)

theorem dir_cap (hz : z ∈ caps p A x) {i : ι} (hi : i ∈ A) :
    p.c ≤ ⟪x i, dir (M.force z i)⟫_ℝ := by
  have h (j : ι) : ‖x j-p.c • z j‖ ≤ p.s := by
    have he := (hz j).2.1
    rw [real_inner_comm] at he
    exact cap_error (hz j).1 (H.unit j) he p.cpos.le p.sn (by linarith only [p.circle])
  have hn : ‖M.base p.c x i - p.c • M.force z i‖ ≤ p.s * M.row i := by
    rw [Network.base, Network.force, smul_add, add_sub_add_left_eq_sub]
    exact M.diff i x z p.c p.s h
  have htest := H.cone i hi
  rw [Network.slack] at htest
  have ha : 0 < p.m + (1+p.ρ)*M.row i :=
    add_pos_of_pos_of_nonneg p.mpos (mul_nonneg (by linarith only [p.extra]) (M.row_nonneg i))
  refine cone_dir (H.unit i) p.cpos p.circle (ha.trans_le (H.project hz hi)) ?_ hn
  rw [Network.base, inner_add_right, real_inner_smul_right]
  rw [Network.base] at htest
  linarith only [htest]

end Cert

end TruthMines.Core.MeasureTheory.GaugeTheory.FusedSpin
