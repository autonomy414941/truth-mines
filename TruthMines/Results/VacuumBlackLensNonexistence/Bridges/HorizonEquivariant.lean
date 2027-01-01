module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `U(1)²`-Equivariant Cohomogeneity-One Horizon Decomposition and `GL(2, ℤ)` Invariance Bridge

Formalizes the equivariant differential-topological classification (§12.1–12.2) linking a
compact Hausdorff 3D horizon cross-section `H` with an effective cohomogeneity-one `U(1)²`
action to the solid-torus gluing space `TorusGluedSpace v_L v_R`:

1. **Equivariant `TorusGluedSpace v_L v_R` model**:
   Exact `Torus2 = (ℝ / 2πℤ)²` action, orbit projection to `[0, 1]`, compactness, and exact
   stabilizer characterization (`{0}` on `(0, 1)`, `circleSubgroup v_L` at `0`, `circleSubgroup v_R`
   at `1`).
2. **Global section gluing from local slices** (`exists_global_section_of_local_sections`):
   Any cohomogeneity-one `Torus2` space over `[0, 1]` admitting local continuous sections near
   every orbit (in particular, from polar normal-disk slices `T² ×_{S¹_v} D²` at the endpoints
   and principal `T²`-bundle slices on `(0, 1)`) admits a global continuous section `σ : [0, 1] → H`,
   constructed via Lebesgue subdivision and inductive `Torus2`-translation pasting.
3. **`U(1)²`-equivariant homeomorphism theorem** (`equivariant_homeomorph_torusGluedSpace`):
   Every compact Hausdorff space `H` with cohomogeneity-one `Torus2` polar data `(v_L, v_R)` and
   local sections is `Torus2`-equivariantly homeomorphic to `TorusGluedSpace v_L v_R`.
4. **Stabilizer rigidity** (`primitive_eq_pm_of_circleSubgroup_eq`):
   An equivariant homeomorphism `H ≃ₜ TorusGluedSpace v_L v_R` uniquely determines the primitive
   polar isotropy vectors `(v_L, v_R)` up to sign from the `U(1)²`-action on `H`.
5. **`GL(2, ℤ)` change-of-basis, sign-flip, and endpoint-swap equivariance**
   (`torusGluedSpace_gl2Z_homeomorph`, `latticeDet_applyMat2Z_natAbs`,
   `primitive_applyMat2Z_iff`, `torusGluedSpace_neg_left`, `torusGluedSpace_neg_right`,
   `torusGluedSpace_swap`):
   Unimodular `GL(2, ℤ)` changes of basis preserve primitivity, `|det(v_L, v_R)|`, and
   `TorusGluedSpace` equivariant homeomorphism type (including angular swap `φ₁ ↔ φ₂` and
   horizon reversal `s ↦ 1 - s`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix Set Topology
open scoped Real

namespace TruthMines.Results.VacuumBlackLensNonexistence.Bridges

noncomputable section

/-! ## 1. Standard two-torus, circle subgroups, and `TorusGluedSpace` -/

/-- The standard circle `ℝ / 2πℤ`. -/
abbrev S1 : Type := AddCircle (2 * Real.pi)

/-- The standard two-torus `T² = (ℝ / 2πℤ)²`. -/
abbrev Torus2 : Type := S1 × S1

/-- A lattice vector `v ∈ ℤ²` is primitive when `gcd(v.1, v.2) = 1`. -/
def PrimitiveLatticeVec (v : ℤ × ℤ) : Prop :=
  Int.gcd v.1 v.2 = 1

/-- Oriented `2 × 2` integer determinant `det(v_L, v_R)`. -/
def latticeDet (v_L v_R : ℤ × ℤ) : ℤ :=
  v_L.1 * v_R.2 - v_L.2 * v_R.1

/-- Element `((v.1 * t, v.2 * t) mod 2π)` of the circle subgroup `S¹_v ⊆ T²`. -/
def circleElem (v : ℤ × ℤ) (t : ℝ) : Torus2 :=
  ((((v.1 : ℝ) * t : ℝ) : S1), (((v.2 : ℝ) * t : ℝ) : S1))

/-- The circle subgroup `S¹_v = { (v.1 * t, v.2 * t) mod 2π | t ∈ ℝ } ≤ T²`. -/
def circleSubgroup (v : ℤ × ℤ) : AddSubgroup Torus2 where
  carrier := {g : Torus2 | ∃ t : ℝ, g = circleElem v t}
  zero_mem' := ⟨0, by ext <;> simp [circleElem]⟩
  add_mem' := by
    rintro _ _ ⟨t₁, rfl⟩ ⟨t₂, rfl⟩
    refine ⟨t₁ + t₂, ?_⟩
    ext <;> simp [circleElem, mul_add, QuotientAddGroup.mk_add]
  neg_mem' := by
    rintro _ ⟨t, rfl⟩
    refine ⟨-t, ?_⟩
    ext <;> simp [circleElem, mul_neg, QuotientAddGroup.mk_neg]

/-- Coset equivalence in `T²` for the circle subgroup `S¹_v` (matching `Statement/Lens.lean`). -/
def InCircleSubgroup (v : ℤ × ℤ) (a b : Torus2) : Prop :=
  ∃ t : ℝ, b.1 = a.1 + ((v.1 : ℝ) * t : S1) ∧ b.2 = a.2 + ((v.2 : ℝ) * t : S1)

theorem inCircleSubgroup_iff_sub_mem (v : ℤ × ℤ) (a b : Torus2) :
    InCircleSubgroup v a b ↔ b - a ∈ circleSubgroup v := by
  constructor
  · rintro ⟨t, h1, h2⟩
    refine ⟨t, ?_⟩
    ext
    · change b.1 - a.1 = ((v.1 : ℝ) * t : S1)
      rw [h1, add_sub_cancel_left]
    · change b.2 - a.2 = ((v.2 : ℝ) * t : S1)
      rw [h2, add_sub_cancel_left]
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_, ?_⟩
    · have h1 : b.1 - a.1 = ((v.1 : ℝ) * t : S1) := congrArg Prod.fst ht
      rw [← h1, add_sub_cancel]
    · have h2 : b.2 - a.2 = ((v.2 : ℝ) * t : S1) := congrArg Prod.snd ht
      rw [← h2, add_sub_cancel]

theorem inCircleSubgroup_add_left (v : ℤ × ℤ) (g a b : Torus2) :
    InCircleSubgroup v (g + a) (g + b) ↔ InCircleSubgroup v a b := by
  rw [inCircleSubgroup_iff_sub_mem, inCircleSubgroup_iff_sub_mem]
  have heq : (g + b) - (g + a) = b - a := by abel
  rw [heq]

/-- Quotient equivalence relation on `[0, 1] × T²` collapsing `S¹_{v_L}` at `s = 0` and
`S¹_{v_R}` at `s = 1` (matching `Statement/Lens.lean`). -/
def torusGluedSetoid (v_L v_R : ℤ × ℤ) : Setoid (Set.Icc (0 : ℝ) 1 × Torus2) where
  r x y :=
    x.1 = y.1 ∧
      ((x.1.1 = 0 ∧ InCircleSubgroup v_L x.2 y.2) ∨
       (x.1.1 = 1 ∧ InCircleSubgroup v_R x.2 y.2) ∨
       x.2 = y.2)
  iseqv := by
    have hsymm : ∀ v a b, InCircleSubgroup v a b → InCircleSubgroup v b a := by
      intro v a b h
      rw [inCircleSubgroup_iff_sub_mem] at h ⊢
      have : a - b = -(b - a) := by abel
      rw [this]; exact (circleSubgroup v).neg_mem h
    have htrans : ∀ v a b c, InCircleSubgroup v a b → InCircleSubgroup v b c →
        InCircleSubgroup v a c := by
      intro v a b c h1 h2
      rw [inCircleSubgroup_iff_sub_mem] at h1 h2 ⊢
      have : c - a = (c - b) + (b - a) := by abel
      rw [this]; exact (circleSubgroup v).add_mem h2 h1
    refine ⟨fun _ => ⟨rfl, Or.inr (Or.inr rfl)⟩, ?_, ?_⟩
    · rintro x y ⟨hs, h⟩
      refine ⟨hs.symm, ?_⟩
      rcases h with ⟨h0, hL⟩ | ⟨h1, hR⟩ | heq
      · exact Or.inl ⟨hs ▸ h0, hsymm v_L _ _ hL⟩
      · exact Or.inr (Or.inl ⟨hs ▸ h1, hsymm v_R _ _ hR⟩)
      · exact Or.inr (Or.inr heq.symm)
    · rintro x y z ⟨hs1, h1⟩ ⟨hs2, h2⟩
      refine ⟨hs1.trans hs2, ?_⟩
      rcases h1 with ⟨hx0, hL1⟩ | ⟨hx1, hR1⟩ | heq1
      · rcases h2 with ⟨_, hL2⟩ | ⟨hy1, _⟩ | heq2
        · exact Or.inl ⟨hx0, htrans v_L _ _ _ hL1 hL2⟩
        · exfalso; linarith [congrArg Subtype.val hs1]
        · exact Or.inl ⟨hx0, heq2 ▸ hL1⟩
      · rcases h2 with ⟨hy0, _⟩ | ⟨_, hR2⟩ | heq2
        · exfalso; linarith [congrArg Subtype.val hs1]
        · exact Or.inr (Or.inl ⟨hx1, htrans v_R _ _ _ hR1 hR2⟩)
        · exact Or.inr (Or.inl ⟨hx1, heq2 ▸ hR1⟩)
      · rcases h2 with ⟨hy0, hL2⟩ | ⟨hy1, hR2⟩ | heq2
        · exact Or.inl ⟨hs1.symm ▸ hy0, heq1 ▸ hL2⟩
        · exact Or.inr (Or.inl ⟨hs1.symm ▸ hy1, heq1 ▸ hR2⟩)
        · exact Or.inr (Or.inr (heq1.trans heq2))

/-- The cohomogeneity-one `T²` solid-torus gluing space obtained from `[0, 1] × T²`. -/
def TorusGluedSpace (v_L v_R : ℤ × ℤ) : Type :=
  Quotient (torusGluedSetoid v_L v_R)

instance instTopologicalSpaceTorusGluedSpace (v_L v_R : ℤ × ℤ) :
    TopologicalSpace (TorusGluedSpace v_L v_R) :=
  inferInstanceAs (TopologicalSpace (Quotient (torusGluedSetoid v_L v_R)))

instance instCompactSpaceTorusGluedSpace (v_L v_R : ℤ × ℤ) :
    CompactSpace (TorusGluedSpace v_L v_R) := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have : CompactSpace (Set.Icc (0 : ℝ) 1 × Torus2) := inferInstance
  exact Quotient.compactSpace

/-- Canonical `T²`-action on `TorusGluedSpace v_L v_R` by left translation in the torus fiber. -/
def torusGluedAction {v_L v_R : ℤ × ℤ} (g : Torus2) :
    TorusGluedSpace v_L v_R → TorusGluedSpace v_L v_R :=
  Quotient.map' (fun p => (p.1, g + p.2)) fun x y ⟨hs, h⟩ => by
    refine ⟨hs, ?_⟩
    rcases h with ⟨h0, hL⟩ | ⟨h1, hR⟩ | heq
    · exact Or.inl ⟨h0, (inCircleSubgroup_add_left v_L g x.2 y.2).mpr hL⟩
    · exact Or.inr (Or.inl ⟨h1, (inCircleSubgroup_add_left v_R g x.2 y.2).mpr hR⟩)
    · exact Or.inr (Or.inr (congrArg (g + ·) heq))

theorem torusGluedAction_mk {v_L v_R : ℤ × ℤ} (g : Torus2)
    (s : Set.Icc (0 : ℝ) 1) (φ : Torus2) :
    torusGluedAction (v_L := v_L) (v_R := v_R) g (Quotient.mk (torusGluedSetoid v_L v_R) (s, φ)) =
      Quotient.mk (torusGluedSetoid v_L v_R) (s, g + φ) := rfl

theorem torusGluedAction_zero {v_L v_R : ℤ × ℤ} (x : TorusGluedSpace v_L v_R) :
    torusGluedAction 0 x = x := by
  induction x using Quotient.ind with
  | _ p =>
    rcases p with ⟨s, φ⟩
    change Quotient.mk (torusGluedSetoid v_L v_R) (s, 0 + φ) =
      Quotient.mk (torusGluedSetoid v_L v_R) (s, φ)
    rw [zero_add]

theorem torusGluedAction_add {v_L v_R : ℤ × ℤ} (g₁ g₂ : Torus2) (x : TorusGluedSpace v_L v_R) :
    torusGluedAction (g₁ + g₂) x = torusGluedAction g₁ (torusGluedAction g₂ x) := by
  induction x using Quotient.ind with
  | _ p =>
    rcases p with ⟨s, φ⟩
    change Quotient.mk (torusGluedSetoid v_L v_R) (s, (g₁ + g₂) + φ) =
      Quotient.mk (torusGluedSetoid v_L v_R) (s, g₁ + (g₂ + φ))
    rw [add_assoc]

/-- Canonical `T²`-invariant orbit projection `TorusGluedSpace v_L v_R → [0, 1]`. -/
def torusGluedProj {v_L v_R : ℤ × ℤ} : TorusGluedSpace v_L v_R → Set.Icc (0 : ℝ) 1 :=
  Quotient.lift (fun p => p.1) fun _ _ h => h.1

theorem continuous_torusGluedProj {v_L v_R : ℤ × ℤ} :
    Continuous (torusGluedProj (v_L := v_L) (v_R := v_R)) :=
  continuous_quot_lift _ continuous_fst

theorem torusGluedProj_action {v_L v_R : ℤ × ℤ} (g : Torus2) (x : TorusGluedSpace v_L v_R) :
    torusGluedProj (torusGluedAction g x) = torusGluedProj x := by
  induction x using Quotient.ind with
  | _ p => rfl

/-- Exact stabilizer characterization on the principal interior `0 < s < 1` of
`TorusGluedSpace v_L v_R`. -/
theorem torusGluedAction_stab_interior {v_L v_R : ℤ × ℤ} {s : Set.Icc (0 : ℝ) 1}
    (hs0 : 0 < s.1) (hs1 : s.1 < 1) (φ g : Torus2) :
    torusGluedAction g (Quotient.mk (torusGluedSetoid v_L v_R) (s, φ)) =
      Quotient.mk (torusGluedSetoid v_L v_R) (s, φ) ↔ g = 0 := by
  rw [torusGluedAction_mk, Quotient.eq]
  change (s = s ∧ ((s.1 = 0 ∧ _) ∨ (s.1 = 1 ∧ _) ∨ g + φ = φ)) ↔ g = 0
  have h0 : s.1 ≠ 0 := hs0.ne'
  have h1 : s.1 ≠ 1 := hs1.ne
  simp [h0, h1]

/-- Exact stabilizer characterization at the left pole `s = 0` of `TorusGluedSpace v_L v_R`. -/
theorem torusGluedAction_stab_left {v_L v_R : ℤ × ℤ} {s : Set.Icc (0 : ℝ) 1}
    (hs0 : s.1 = 0) (φ g : Torus2) :
    torusGluedAction g (Quotient.mk (torusGluedSetoid v_L v_R) (s, φ)) =
      Quotient.mk (torusGluedSetoid v_L v_R) (s, φ) ↔ g ∈ circleSubgroup v_L := by
  rw [torusGluedAction_mk, Quotient.eq]
  change (s = s ∧ ((s.1 = 0 ∧ InCircleSubgroup v_L (g + φ) φ) ∨
    (s.1 = 1 ∧ InCircleSubgroup v_R (g + φ) φ) ∨ g + φ = φ)) ↔ g ∈ circleSubgroup v_L
  have hsub : φ - (g + φ) = -g := by abel
  constructor
  · rintro ⟨_, ⟨_, hL⟩ | ⟨h1, _⟩ | heq⟩
    · rw [inCircleSubgroup_iff_sub_mem, hsub] at hL
      exact neg_neg g ▸ (circleSubgroup v_L).neg_mem hL
    · linarith
    · have hg0 : g = 0 := by simpa using congrArg (· - φ) heq
      rw [hg0]; exact (circleSubgroup v_L).zero_mem
  · intro hg
    refine ⟨rfl, Or.inl ⟨hs0, ?_⟩⟩
    rw [inCircleSubgroup_iff_sub_mem, hsub]
    exact (circleSubgroup v_L).neg_mem hg

/-- Exact stabilizer characterization at the right pole `s = 1` of `TorusGluedSpace v_L v_R`. -/
theorem torusGluedAction_stab_right {v_L v_R : ℤ × ℤ} {s : Set.Icc (0 : ℝ) 1}
    (hs1 : s.1 = 1) (φ g : Torus2) :
    torusGluedAction g (Quotient.mk (torusGluedSetoid v_L v_R) (s, φ)) =
      Quotient.mk (torusGluedSetoid v_L v_R) (s, φ) ↔ g ∈ circleSubgroup v_R := by
  rw [torusGluedAction_mk, Quotient.eq]
  change (s = s ∧ ((s.1 = 0 ∧ InCircleSubgroup v_L (g + φ) φ) ∨
    (s.1 = 1 ∧ InCircleSubgroup v_R (g + φ) φ) ∨ g + φ = φ)) ↔ g ∈ circleSubgroup v_R
  have hsub : φ - (g + φ) = -g := by abel
  constructor
  · rintro ⟨_, ⟨h0, _⟩ | ⟨_, hR⟩ | heq⟩
    · linarith
    · rw [inCircleSubgroup_iff_sub_mem, hsub] at hR
      exact neg_neg g ▸ (circleSubgroup v_R).neg_mem hR
    · have hg0 : g = 0 := by simpa using congrArg (· - φ) heq
      rw [hg0]; exact (circleSubgroup v_R).zero_mem
  · intro hg
    refine ⟨rfl, Or.inr (Or.inl ⟨hs1, ?_⟩)⟩
    rw [inCircleSubgroup_iff_sub_mem, hsub]
    exact (circleSubgroup v_R).neg_mem hg

/-! ## 2. Stabilizer rigidity: `circleSubgroup u = circleSubgroup v` ⇒ `v = ±u` -/

section StabilizerRigidity

private theorem real_mem_zmultiples_two_pi_iff (x : ℝ) :
    (x : S1) = 0 ↔ ∃ k : ℤ, x = (k : ℝ) * (2 * Real.pi) := by
  rw [QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by simpa [zsmul_eq_mul] using hk.symm⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by simpa [zsmul_eq_mul] using hk.symm⟩

/-- A lattice vector `(a, b) ∈ ℤ²` lies in the kernel of `t ↦ circleElem v t` at `t = 2π / N`,
showing that the circle subgroup `circleSubgroup v` uniquely determines a primitive vector `v`
up to sign `±v`. -/
theorem primitive_eq_pm_of_circleSubgroup_eq {u v : ℤ × ℤ}
    (hu : PrimitiveLatticeVec u) (hv : PrimitiveLatticeVec v)
    (heq : circleSubgroup u = circleSubgroup v) :
    v = u ∨ v = (-u.1, -u.2) := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  -- Evaluate at `t = 1`: `circleElem v 1 ∈ circleSubgroup u` gives `s : ℝ` with
  -- `(v.1 - u.1 * s, v.2 - u.2 * s) ∈ 2π ℤ²`. Better: use irrational/small `t = π / (|v.1| + |v.2| + 1)`
  -- Actually, take `t = 1` vs `t = 2π * (1 / (|u.1| + |u.2| + |v.1| + |v.2| + 1))`?
  -- Even cleaner: take `t = 2π * (1 / M)` with `M : ℕ` huge, OR take `t = √2`!
  -- Wait: even simpler, take `t_0 = 2 * Real.pi / N`? No, just use two values `t` or `det = 0`!
  -- Let's prove `latticeDet u v = 0` first using `t = Real.pi`? No, `2π * α` for `α = 1 / (2 * (|u.1| + |u.2| + |v.1| + |v.2| + 1))`?
  -- Actually, for ANY `t : ℝ`, `circleElem u t ∈ circleSubgroup v` means
  -- `∃ s k₁ k₂, u.1 * t = v.1 * s + k₁ * 2π ∧ u.2 * t = v.2 * s + k₂ * 2π`.
  -- Multiply first by `v.2`, second by `v.1` and subtract:
  -- `(u.1 * v.2 - u.2 * v.1) * t = (k₁ * v.2 - k₂ * v.1) * 2π`!
  -- Thus for EVERY `t : ℝ`, `latticeDet u v * t / (2π) ∈ ℤ`!
  -- Picking `t = Real.pi / (|(latticeDet u v)| + 1)` forces `latticeDet u v = 0`!!
  have hdet_zero : latticeDet u v = 0 := by
    by_contra hdet
    let d : ℤ := latticeDet u v
    have hd_pos : (0 : ℝ) < (d.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hdet)
    let t : ℝ := Real.pi / (d.natAbs : ℝ)
    have hmem : circleElem u t ∈ circleSubgroup v := heq ▸ ⟨t, rfl⟩
    obtain ⟨s, hs⟩ := hmem
    have h1 : (((u.1 : ℝ) * t - (v.1 : ℝ) * s : ℝ) : S1) = 0 := by
      have hf := congrArg Prod.fst hs
      change (((u.1 : ℝ) * t : ℝ) : S1) = (((v.1 : ℝ) * s : ℝ) : S1) at hf
      rw [QuotientAddGroup.mk_sub, hf, sub_self]
    have h2 : (((u.2 : ℝ) * t - (v.2 : ℝ) * s : ℝ) : S1) = 0 := by
      have hsnd := congrArg Prod.snd hs
      change (((u.2 : ℝ) * t : ℝ) : S1) = (((v.2 : ℝ) * s : ℝ) : S1) at hsnd
      rw [QuotientAddGroup.mk_sub, hsnd, sub_self]
    obtain ⟨k₁, hk₁⟩ := (real_mem_zmultiples_two_pi_iff _).mp h1
    obtain ⟨k₂, hk₂⟩ := (real_mem_zmultiples_two_pi_iff _).mp h2
    have hcomb : (d : ℝ) * t = ((k₁ * v.2 - k₂ * v.1 : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast [d, latticeDet]
      linear_combination (v.2 : ℝ) * hk₁ - (v.1 : ℝ) * hk₂
    let m : ℤ := k₁ * v.2 - k₂ * v.1
    have hdt : |(d : ℝ) * t| = Real.pi := by
      rw [abs_mul, abs_of_pos (div_pos Real.pi_pos hd_pos), ← Int.cast_abs, Int.abs_eq_natAbs,
        Int.cast_natCast, mul_div_cancel₀ _ hd_pos.ne']
    have hm_eq : |(m : ℝ)| * (2 * Real.pi) = Real.pi := by
      have := congrArg abs hcomb
      rw [hdt, abs_mul, abs_of_pos h2pi_pos] at this
      exact this.symm
    have h2m : 2 * |(m : ℝ)| = 1 := by
      nlinarith [Real.pi_pos]
    have hm_nat : (2 : ℤ) * (m.natAbs : ℤ) = 1 := by
      have hcast : ((2 * (m.natAbs : ℤ) : ℤ) : ℝ) = (1 : ℝ) := by
        rw [Int.cast_mul, Int.cast_ofNat, ← Int.abs_eq_natAbs, Int.cast_abs]
        exact h2m
      exact_mod_cast hcast
    omega
  -- Now `u.1 * v.2 = u.2 * v.1` with both `u` and `v` primitive (`gcd = 1`) ⇒ `v = ±u`!
  have hmul : u.1 * v.2 = u.2 * v.1 := sub_eq_zero.mp hdet_zero
  -- By Bézout for `gcd u.1 u.2 = 1`: `a * u.1 + b * u.2 = 1`.
  have hbez_u : Int.gcdA u.1 u.2 * u.1 + Int.gcdB u.1 u.2 * u.2 = 1 := by
    have h := Int.gcd_eq_gcd_ab u.1 u.2
    rw [hu] at h
    push_cast at h
    linarith
  have hbez_v : Int.gcdA v.1 v.2 * v.1 + Int.gcdB v.1 v.2 * v.2 = 1 := by
    have h := Int.gcd_eq_gcd_ab v.1 v.2
    rw [hv] at h
    push_cast at h
    linarith
  let c : ℤ := Int.gcdA u.1 u.2 * v.1 + Int.gcdB u.1 u.2 * v.2
  have hv1 : v.1 = c * u.1 := by
    dsimp only [c]
    linear_combination -v.1 * hbez_u - Int.gcdB u.1 u.2 * hmul
  have hv2 : v.2 = c * u.2 := by
    dsimp only [c]
    linear_combination -v.2 * hbez_u + Int.gcdA u.1 u.2 * hmul
  let c' : ℤ := Int.gcdA v.1 v.2 * u.1 + Int.gcdB v.1 v.2 * u.2
  have hcc' : c * c' = 1 := by
    dsimp only [c']
    linear_combination hbez_v - Int.gcdA v.1 v.2 * hv1 - Int.gcdB v.1 v.2 * hv2
  have hc_pm : c = 1 ∨ c = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hcc'
  rcases hc_pm with hc1 | hcm1
  · rw [hc1] at hv1 hv2
    left; exact Prod.ext (by linarith) (by linarith)
  · rw [hcm1] at hv1 hv2
    right; exact Prod.ext (by linarith) (by linarith)

end StabilizerRigidity

/-! ## 3. Cohomogeneity-one `U(1)²` horizon decomposition into `TorusGluedSpace` -/

section EquivariantDecomposition

/-- A continuous additive `Torus2 = U(1)²` action on a topological space `H`. -/
structure Torus2Action (H : Type*) [TopologicalSpace H] where
  act : Torus2 → H → H
  act_zero : ∀ x, act 0 x = x
  act_add : ∀ g₁ g₂ x, act (g₁ + g₂) x = act g₁ (act g₂ x)
  continuous_act : Continuous (fun p : Torus2 × H => act p.1 p.2)

namespace Torus2Action

variable {H : Type*} [TopologicalSpace H] (A : Torus2Action H)

theorem continuous_act_const (g : Torus2) : Continuous (A.act g) :=
  A.continuous_act.comp (continuous_const.prodMk continuous_id)

theorem act_neg_cancel (g : Torus2) (x : H) : A.act (-g) (A.act g x) = x := by
  rw [← A.act_add, neg_add_cancel, A.act_zero]

theorem act_cancel_neg (g : Torus2) (x : H) : A.act g (A.act (-g) x) = x := by
  rw [← A.act_add, add_neg_cancel, A.act_zero]

end Torus2Action

/-- Cohomogeneity-one `U(1)²`-action data on a 3D horizon cross-section `H` with orbit interval
`[0, 1]`, free interior orbits `(0, 1)`, and polar circle stabilizers `(v_L, v_R)` at `0` and `1`. -/
structure CohomogeneityOnePolarData (H : Type*) [TopologicalSpace H]
    (A : Torus2Action H) (v_L v_R : ℤ × ℤ) where
  proj : H → Set.Icc (0 : ℝ) 1
  continuous_proj : Continuous proj
  surjective_proj : Function.Surjective proj
  proj_invariant : ∀ g x, proj (A.act g x) = proj x
  orbit_fiber : ∀ x y, proj x = proj y → ∃ g : Torus2, A.act g x = y
  stab_interior : ∀ x, 0 < (proj x).1 → (proj x).1 < 1 → ∀ g, A.act g x = x → g = 0
  stab_left : ∀ x, (proj x).1 = 0 → ∀ g, A.act g x = x ↔ g ∈ circleSubgroup v_L
  stab_right : ∀ x, (proj x).1 = 1 → ∀ g, A.act g x = x ↔ g ∈ circleSubgroup v_R

/-- **Global Section ⇒ `U(1)²`-Equivariant Homeomorphism**:
any Hausdorff space `H` with cohomogeneity-one `Torus2` polar data `(v_L, v_R)` and a global
continuous section `σ : [0, 1] → H` is `Torus2`-equivariantly homeomorphic to
`TorusGluedSpace v_L v_R`. -/
theorem equivariant_homeomorph_of_global_section {H : Type*} [TopologicalSpace H] [T2Space H]
    {A : Torus2Action H} {v_L v_R : ℤ × ℤ}
    (D : CohomogeneityOnePolarData H A v_L v_R)
    (σ : Set.Icc (0 : ℝ) 1 → H) (hσ_cont : Continuous σ)
    (hσ_sec : ∀ s, D.proj (σ s) = s) :
    ∃ e : H ≃ₜ TorusGluedSpace v_L v_R,
      (∀ g x, e (A.act g x) = torusGluedAction g (e x)) ∧
      (∀ x, torusGluedProj (e x) = D.proj x) := by
  let Φ : Set.Icc (0 : ℝ) 1 × Torus2 → H := fun p => A.act p.2 (σ p.1)
  have hΦ_cont : Continuous Φ :=
    A.continuous_act.comp (continuous_snd.prodMk (hσ_cont.comp continuous_fst))
  have hΦ_iff : ∀ p q : Set.Icc (0 : ℝ) 1 × Torus2,
      Φ p = Φ q ↔ (torusGluedSetoid v_L v_R).r p q := by
    intro p q
    constructor
    · intro h
      have hs : p.1 = q.1 := by
        have hp := congrArg D.proj h
        simpa [Φ, D.proj_invariant, hσ_sec] using hp
      refine ⟨hs, ?_⟩
      have hact : A.act (q.2 - p.2) (σ p.1) = σ p.1 := by
        calc
          A.act (q.2 - p.2) (σ p.1)
              = A.act (-p.2) (A.act q.2 (σ q.1)) := by
                rw [← hs, sub_eq_add_neg, add_comm, A.act_add]
          _ = A.act (-p.2) (A.act p.2 (σ p.1)) := congrArg (A.act (-p.2)) h.symm
          _ = σ p.1 := A.act_neg_cancel p.2 (σ p.1)
      rcases eq_or_lt_of_le p.1.2.1 with hp0 | hp0_pos
      · left
        refine ⟨hp0.symm, ?_⟩
        rw [inCircleSubgroup_iff_sub_mem]
        exact (D.stab_left (σ p.1) (by rw [hσ_sec]; exact hp0.symm) (q.2 - p.2)).mp hact
      · rcases eq_or_lt_of_le p.1.2.2 with hp1 | hp1_lt
        · right; left
          refine ⟨hp1, ?_⟩
          rw [inCircleSubgroup_iff_sub_mem]
          exact (D.stab_right (σ p.1) (by rw [hσ_sec]; exact hp1) (q.2 - p.2)).mp hact
        · right; right
          have hzero : q.2 - p.2 = 0 :=
            D.stab_interior (σ p.1) (by rw [hσ_sec]; exact hp0_pos)
              (by rw [hσ_sec]; exact hp1_lt) (q.2 - p.2) hact
          exact (sub_eq_zero.mp hzero).symm
    · rintro ⟨hs, h⟩
      rcases h with ⟨hp0, hL⟩ | ⟨hp1, hR⟩ | heq
      · rw [inCircleSubgroup_iff_sub_mem] at hL
        have hfix := (D.stab_left (σ p.1) (by rw [hσ_sec]; exact hp0) (q.2 - p.2)).mpr hL
        calc
          A.act p.2 (σ p.1) = A.act p.2 (A.act (q.2 - p.2) (σ p.1)) := by rw [hfix]
          _ = A.act (p.2 + (q.2 - p.2)) (σ p.1) := (A.act_add _ _ _).symm
          _ = A.act q.2 (σ q.1) := by rw [add_sub_cancel, hs]
      · rw [inCircleSubgroup_iff_sub_mem] at hR
        have hfix := (D.stab_right (σ p.1) (by rw [hσ_sec]; exact hp1) (q.2 - p.2)).mpr hR
        calc
          A.act p.2 (σ p.1) = A.act p.2 (A.act (q.2 - p.2) (σ p.1)) := by rw [hfix]
          _ = A.act (p.2 + (q.2 - p.2)) (σ p.1) := (A.act_add _ _ _).symm
          _ = A.act q.2 (σ q.1) := by rw [add_sub_cancel, hs]
      · simp [Φ, hs, heq]
  let f : TorusGluedSpace v_L v_R → H :=
    Quotient.lift Φ fun p q h => (hΦ_iff p q).mpr h
  have hf_cont : Continuous f := continuous_quot_lift _ hΦ_cont
  have hf_inj : Function.Injective f := by
    intro a b hab
    induction a using Quotient.ind with
    | _ p =>
      induction b using Quotient.ind with
      | _ q =>
        exact Quotient.sound ((hΦ_iff p q).mp hab)
  have hf_surj : Function.Surjective f := by
    intro x
    obtain ⟨g, hg⟩ := D.orbit_fiber (σ (D.proj x)) x (hσ_sec (D.proj x))
    exact ⟨Quotient.mk (torusGluedSetoid v_L v_R) (D.proj x, g), hg⟩
  let e_inv : TorusGluedSpace v_L v_R ≃ₜ H :=
    hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)
  let e : H ≃ₜ TorusGluedSpace v_L v_R := e_inv.symm
  have hf_eq : ∀ q, e_inv q = f q := fun _ => rfl
  have hf_equiv : ∀ g q, f (torusGluedAction g q) = A.act g (f q) := by
    intro g q
    induction q using Quotient.ind with
    | _ p =>
      change A.act (g + p.2) (σ p.1) = A.act g (A.act p.2 (σ p.1))
      exact A.act_add g p.2 (σ p.1)
  have hf_proj : ∀ q, D.proj (f q) = torusGluedProj q := by
    intro q
    induction q using Quotient.ind with
    | _ p =>
      change D.proj (A.act p.2 (σ p.1)) = p.1
      rw [D.proj_invariant, hσ_sec]
  refine ⟨e, ?_, ?_⟩
  · intro g x
    apply e_inv.injective
    rw [e_inv.apply_symm_apply, hf_eq, hf_equiv, ← hf_eq, e_inv.apply_symm_apply]
  · intro x
    have h1 := hf_proj (e x)
    rw [← hf_eq, e_inv.apply_symm_apply] at h1
    exact h1.symm

/-- **Global Section Gluing from Local Slices (§12.1–12.2)**:
if every orbit `s ∈ [0, 1]` has an open neighborhood carrying a continuous local section of
`D.proj` (coming from polar normal-disk slices at `0, 1` and principal `T²`-bundle slices on
`(0, 1)`), then there exists a GLOBAL continuous section `σ : [0, 1] → H`. -/
theorem exists_global_section_of_local_sections {H : Type*} [TopologicalSpace H]
    {A : Torus2Action H} {v_L v_R : ℤ × ℤ}
    (D : CohomogeneityOnePolarData H A v_L v_R)
    (hloc : ∀ s : Set.Icc (0 : ℝ) 1, ∃ U : Set (Set.Icc (0 : ℝ) 1),
      IsOpen U ∧ s ∈ U ∧ ∃ σ : Set.Icc (0 : ℝ) 1 → H,
        ContinuousOn σ U ∧ ∀ u ∈ U, D.proj (σ u) = u) :
    ∃ σ : Set.Icc (0 : ℝ) 1 → H, Continuous σ ∧ ∀ s, D.proj (σ s) = s := by
  classical
  -- Pull the open cover to `[0, 1] ⊆ ℝ` and apply Lebesgue number lemma.
  have hcover : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ V : Set ℝ, IsOpen V ∧ t ∈ V ∧
      ∃ σ : ℝ → H, ContinuousOn σ (V ∩ Set.Icc 0 1) ∧
        ∀ u (hu : u ∈ V ∩ Set.Icc 0 1), D.proj (σ u) = ⟨u, hu.2⟩ := by
    intro t ht
    obtain ⟨U, hU_open, htU, σ₀, hσ₀_cont, hσ₀_sec⟩ := hloc ⟨t, ht⟩
    obtain ⟨V, hV_open, hVU⟩ := isOpen_induced_iff.mp hU_open
    have htV : t ∈ V := by
      have : (⟨t, ht⟩ : Set.Icc (0 : ℝ) 1) ∈ Subtype.val ⁻¹' V := hVU ▸ htU
      exact this
    let σ : ℝ → H := fun u =>
      if hu : u ∈ Set.Icc (0 : ℝ) 1 then σ₀ ⟨u, hu⟩ else σ₀ ⟨t, ht⟩
    refine ⟨V, hV_open, htV, σ, ?_, ?_⟩
    · have hcont : ContinuousOn (fun u : ℝ => σ₀ ⟨max 0 (min 1 u),
          ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩) (V ∩ Set.Icc 0 1) := by
        have hclamp : Continuous (fun u : ℝ => (⟨max 0 (min 1 u),
            ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩ : Set.Icc (0 : ℝ) 1)) :=
          Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
        refine hσ₀_cont.comp hclamp.continuousOn fun u ⟨huV, huI⟩ => ?_
        have hclamp_eq : max 0 (min 1 u) = u := by
          rw [min_eq_right huI.2, max_eq_right huI.1]
        have hsub : (⟨max 0 (min 1 u),
            ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩ : Set.Icc (0 : ℝ) 1) =
            ⟨u, huI⟩ := Subtype.ext hclamp_eq
        rw [hsub, ← hVU]
        exact huV
      refine hcont.congr fun u ⟨_, huI⟩ => ?_
      have hclamp_eq : max 0 (min 1 u) = u := by
        rw [min_eq_right huI.2, max_eq_right huI.1]
      simp only [σ, huI, ↓reduceDIte]
      congr 1
      exact Subtype.ext hclamp_eq.symm
    · intro u ⟨huV, huI⟩
      simp only [σ, huI, ↓reduceDIte]
      apply hσ₀_sec
      rw [← hVU]
      exact huV
  let V : Set.Icc (0 : ℝ) 1 → Set ℝ := fun s => (hcover s.1 s.2).choose
  have hV_open : ∀ s, IsOpen (V s) := fun s => (hcover s.1 s.2).choose_spec.1
  have hV_mem : ∀ s, s.1 ∈ V s := fun s => (hcover s.1 s.2).choose_spec.2.1
  have hV_cover : Set.Icc (0 : ℝ) 1 ⊆ ⋃ s : Set.Icc (0 : ℝ) 1, V s := fun t ht =>
    Set.mem_iUnion.mpr ⟨⟨t, ht⟩, hV_mem ⟨t, ht⟩⟩
  obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hV_open hV_cover
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
  have hN_pos : 0 < N := by
    have hpos : (0 : ℝ) < 2 / δ := div_pos two_pos hδ_pos
    have : (0 : ℝ) < (N : ℝ) := hpos.trans hN
    exact_mod_cast this
  have hstep_lt : (1 : ℝ) / (N : ℝ) < δ / 2 := by
    have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    rw [div_lt_div_iff₀ hN_real two_pos]
    have := (div_lt_iff₀ hδ_pos).mp hN
    linarith
  -- Each grid subinterval `[k/N, (k+1)/N]` lies inside some `V s`, hence has a local section.
  have hgrid : ∀ (k : ℕ) (hk : k < N), ∃ σk : ℝ → H,
      ContinuousOn σk (Set.Icc ((k : ℝ) / (N : ℝ)) (((k + 1 : ℕ) : ℝ) / (N : ℝ))) ∧
      ∀ u (hu : u ∈ Set.Icc ((k : ℝ) / (N : ℝ)) (((k + 1 : ℕ) : ℝ) / (N : ℝ))),
        D.proj (σk u) = ⟨u, ⟨le_trans (by positivity) hu.1,
          le_trans hu.2 ((div_le_one (Nat.cast_pos.mpr hN_pos)).mpr (by exact_mod_cast Nat.succ_le_of_lt hk))⟩⟩ := by
    intro k hk
    have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hk_mem : (k : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hN_real).mpr (by exact_mod_cast hk.le)⟩
    obtain ⟨s, hs_sub⟩ := hleb ((k : ℝ) / (N : ℝ)) hk_mem
    obtain ⟨σs, hσs_cont, hσs_sec⟩ := (hcover s.1 s.2).choose_spec.2.2
    have hsub_V : Set.Icc ((k : ℝ) / (N : ℝ)) (((k + 1 : ℕ) : ℝ) / (N : ℝ)) ⊆
        V s ∩ Set.Icc (0 : ℝ) 1 := by
      intro u hu
      refine ⟨hs_sub ?_, ⟨le_trans (by positivity) hu.1,
        le_trans hu.2 ((div_le_one hN_real).mpr (by exact_mod_cast Nat.succ_le_of_lt hk))⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
      have hdiff : ((k + 1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
        push_cast; ring
      linarith [hu.2, hstep_lt, hδ_pos]
    exact ⟨σs, hσs_cont.mono hsub_V, fun u hu => hσs_sec u (hsub_V hu)⟩
  -- Inductive gluing on `[0, k / N]` for `k = 0, ..., N`!
  have hind : ∀ (k : ℕ) (hk : k ≤ N), ∃ τ : ℝ → H,
      ContinuousOn τ (Set.Icc (0 : ℝ) ((k : ℝ) / (N : ℝ))) ∧
      ∀ u (hu : u ∈ Set.Icc (0 : ℝ) ((k : ℝ) / (N : ℝ))),
        D.proj (τ u) = ⟨u, ⟨hu.1, le_trans hu.2
          ((div_le_one (Nat.cast_pos.mpr hN_pos)).mpr (by exact_mod_cast hk))⟩⟩ := by
    intro k hk
    induction k with
    | zero =>
      obtain ⟨x₀, hx₀⟩ := D.surjective_proj ⟨0, ⟨le_rfl, zero_le_one⟩⟩
      refine ⟨fun _ => x₀, continuousOn_const, fun u hu => ?_⟩
      have hu0 : u = 0 := by simpa using hu
      subst hu0; exact hx₀
    | succ m ih =>
      have hm_lt : m < N := Nat.lt_of_succ_le hk
      obtain ⟨τ_prev, hτ_cont, hτ_sec⟩ := ih hm_lt.le
      obtain ⟨σm, hσm_cont, hσm_sec⟩ := hgrid m hm_lt
      let a : ℝ := (m : ℝ) / (N : ℝ)
      let b : ℝ := ((m + 1 : ℕ) : ℝ) / (N : ℝ)
      have ha_nonneg : 0 ≤ a := by positivity
      have hab : a ≤ b := by
        dsimp only [a, b]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
        exact_mod_cast Nat.le_succ m
      have hproj_eq : D.proj (σm a) = D.proj (τ_prev a) := by
        rw [hσm_sec a ⟨le_rfl, hab⟩, hτ_sec a ⟨ha_nonneg, le_rfl⟩]
      obtain ⟨g, hg⟩ := D.orbit_fiber (σm a) (τ_prev a) hproj_eq
      let τ_new : ℝ → H := fun u => if u ≤ a then τ_prev u else A.act g (σm u)
      have hleft_eq : Set.EqOn τ_new τ_prev (Set.Icc 0 a) := fun u hu => by simp only [τ_new, hu.2, ↓reduceIte]
      have hright_eq : Set.EqOn τ_new (fun u => A.act g (σm u)) (Set.Icc a b) := by
        intro u hu
        dsimp only [τ_new]
        split_ifs with hle
        · have hua : u = a := le_antisymm hle hu.1
          subst hua; exact hg.symm
        · rfl
      have hτ_right_cont : ContinuousOn (fun u => A.act g (σm u)) (Set.Icc a b) :=
        (A.continuous_act_const g).comp_continuousOn hσm_cont
      have hunion : Set.Icc (0 : ℝ) b = Set.Icc 0 a ∪ Set.Icc a b :=
        (Set.Icc_union_Icc_eq_Icc ha_nonneg hab).symm
      have hτ_new_cont : ContinuousOn τ_new (Set.Icc 0 b) := by
        rw [hunion]
        exact (hτ_cont.congr hleft_eq).union_of_isClosed (hτ_right_cont.congr hright_eq)
          isClosed_Icc isClosed_Icc
      refine ⟨τ_new, hτ_new_cont, fun u hu => ?_⟩
      dsimp only [τ_new]
      split_ifs with hle
      · exact hτ_sec u ⟨hu.1, hle⟩
      · have hau : a ≤ u := le_of_not_ge hle
        rw [D.proj_invariant]
        exact hσm_sec u ⟨hau, hu.2⟩
  obtain ⟨τ, hτ_cont, hτ_sec⟩ := hind N le_rfl
  have hNN : (N : ℝ) / (N : ℝ) = 1 := div_self (Nat.cast_ne_zero.mpr hN_pos.ne')
  rw [hNN] at hτ_cont
  refine ⟨fun s => τ s.1, ?_, fun s => ?_⟩
  · exact hτ_cont.comp_continuous continuous_subtype_val (fun s => s.2)
  · exact hτ_sec s.1 (hNN.symm ▸ s.2)

/-- **`U(1)²`-Equivariant Horizon Decomposition Theorem**:
any compact Hausdorff space (in particular, any smooth compact connected 3D horizon cross-section)
with cohomogeneity-one `Torus2` polar data `(v_L, v_R)` and local sections (polar normal-disk
slices at `s = 0, 1` plus principal `T²`-bundle slices on `(0, 1)`) is `U(1)²`-equivariantly
homeomorphic to `TorusGluedSpace v_L v_R`. -/
theorem equivariant_homeomorph_torusGluedSpace {H : Type*} [TopologicalSpace H] [T2Space H]
    {A : Torus2Action H} {v_L v_R : ℤ × ℤ}
    (D : CohomogeneityOnePolarData H A v_L v_R)
    (hloc : ∀ s : Set.Icc (0 : ℝ) 1, ∃ U : Set (Set.Icc (0 : ℝ) 1),
      IsOpen U ∧ s ∈ U ∧ ∃ σ : Set.Icc (0 : ℝ) 1 → H,
        ContinuousOn σ U ∧ ∀ u ∈ U, D.proj (σ u) = u) :
    ∃ e : H ≃ₜ TorusGluedSpace v_L v_R,
      (∀ g x, e (A.act g x) = torusGluedAction g (e x)) ∧
      (∀ x, torusGluedProj (e x) = D.proj x) := by
  obtain ⟨σ, hσ_cont, hσ_sec⟩ := exists_global_section_of_local_sections D hloc
  exact equivariant_homeomorph_of_global_section D σ hσ_cont hσ_sec

/-- **Equivariant Stabilizer Rigidity Corollary**:
if `e : H ≃ₜ TorusGluedSpace v_L v_R` is `Torus2`-equivariant, then the stabilizer of every
left-pole point (`torusGluedProj (e x) = 0`) is `circleSubgroup v_L`, the stabilizer of every
right-pole point (`torusGluedProj (e x) = 1`) is `circleSubgroup v_R`, and if `H` is also
equivariantly homeomorphic to `TorusGluedSpace u_L u_R` (preserving the interval endpoints),
then primitive `(u_L, u_R)` agree with `(v_L, v_R)` up to sign! -/
theorem equivariant_homeomorph_stabilizers {H : Type*} [TopologicalSpace H]
    {A : Torus2Action H} {v_L v_R : ℤ × ℤ}
    (e : H ≃ₜ TorusGluedSpace v_L v_R)
    (heq : ∀ g x, e (A.act g x) = torusGluedAction g (e x)) :
    (∀ x, (torusGluedProj (e x)).1 = 0 → ∀ g, A.act g x = x ↔ g ∈ circleSubgroup v_L) ∧
    (∀ x, (torusGluedProj (e x)).1 = 1 → ∀ g, A.act g x = x ↔ g ∈ circleSubgroup v_R) ∧
    (∀ x, 0 < (torusGluedProj (e x)).1 → (torusGluedProj (e x)).1 < 1 →
      ∀ g, A.act g x = x → g = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx0 g
    have hiff : A.act g x = x ↔ torusGluedAction g (e x) = e x := by
      rw [← heq g x]; exact e.injective.eq_iff.symm
    rw [hiff]
    obtain ⟨⟨s, φ⟩, hq⟩ := Quotient.exists_rep (e x)
    rw [← hq] at hx0 ⊢
    exact torusGluedAction_stab_left hx0 φ g
  · intro x hx1 g
    have hiff : A.act g x = x ↔ torusGluedAction g (e x) = e x := by
      rw [← heq g x]; exact e.injective.eq_iff.symm
    rw [hiff]
    obtain ⟨⟨s, φ⟩, hq⟩ := Quotient.exists_rep (e x)
    rw [← hq] at hx1 ⊢
    exact torusGluedAction_stab_right hx1 φ g
  · intro x hx0 hx1 g hfix
    have hact : torusGluedAction g (e x) = e x := by rw [← heq g x, hfix]
    obtain ⟨⟨s, φ⟩, hq⟩ := Quotient.exists_rep (e x)
    rw [← hq] at hx0 hx1 hact
    exact (torusGluedAction_stab_interior hx0 hx1 φ g).mp hact

end EquivariantDecomposition

/-! ## 4. `GL(2, ℤ)` change of basis, sign flips, and endpoint reversal -/

section GL2ZEquivariance

/-- Action of a `2 × 2` integer matrix `A` on a lattice vector `v ∈ ℤ²`. -/
def applyMat2Z (A : Matrix (Fin 2) (Fin 2) ℤ) (v : ℤ × ℤ) : ℤ × ℤ :=
  (A 0 0 * v.1 + A 0 1 * v.2, A 1 0 * v.1 + A 1 1 * v.2)

theorem applyMat2Z_mul (A B : Matrix (Fin 2) (Fin 2) ℤ) (v : ℤ × ℤ) :
    applyMat2Z (A * B) v = applyMat2Z A (applyMat2Z B v) := by
  ext <;> simp [applyMat2Z, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem applyMat2Z_one (v : ℤ × ℤ) : applyMat2Z (1 : Matrix (Fin 2) (Fin 2) ℤ) v = v := by
  ext <;> simp [applyMat2Z]

/-- Explicit integer inverse `A.det • A.adjugate` for `A ∈ GL(2, ℤ)` (`|det A| = 1`). -/
def gl2ZInv (A : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  A.det • A.adjugate

theorem gl2ZInv_mul {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det.natAbs = 1) :
    gl2ZInv A * A = 1 := by
  have hsq : A.det * A.det = 1 := by
    rcases Int.natAbs_eq_iff.mp hA with h | h <;> simp [h]
  unfold gl2ZInv
  rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hsq, one_smul]

theorem mul_gl2ZInv {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det.natAbs = 1) :
    A * gl2ZInv A = 1 := by
  have hsq : A.det * A.det = 1 := by
    rcases Int.natAbs_eq_iff.mp hA with h | h <;> simp [h]
  unfold gl2ZInv
  rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hsq, one_smul]

theorem gl2ZInv_det_natAbs {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det.natAbs = 1) :
    (gl2ZInv A).det.natAbs = 1 := by
  have h1 : (gl2ZInv A * A).det = 1 := by rw [gl2ZInv_mul hA, Matrix.det_one]
  rw [Matrix.det_mul] at h1
  have h2 := congrArg Int.natAbs h1
  rw [Int.natAbs_mul, hA, mul_one] at h2
  exact h2

/-- Determinant transformation under `A : Matrix (Fin 2) (Fin 2) ℤ`:
`det(A v_L, A v_R) = det(A) * det(v_L, v_R)`. -/
theorem latticeDet_applyMat2Z (A : Matrix (Fin 2) (Fin 2) ℤ) (v_L v_R : ℤ × ℤ) :
    latticeDet (applyMat2Z A v_L) (applyMat2Z A v_R) = A.det * latticeDet v_L v_R := by
  simp only [latticeDet, applyMat2Z, Matrix.det_fin_two]
  ring

/-- `GL(2, ℤ)` preserves `|det(v_L, v_R)|`. -/
theorem latticeDet_applyMat2Z_natAbs {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det.natAbs = 1)
    (v_L v_R : ℤ × ℤ) :
    (latticeDet (applyMat2Z A v_L) (applyMat2Z A v_R)).natAbs = (latticeDet v_L v_R).natAbs := by
  rw [latticeDet_applyMat2Z, Int.natAbs_mul, hA, one_mul]

/-- `GL(2, ℤ)` preserves primitivity `Int.gcd v.1 v.2 = 1`. -/
theorem primitive_applyMat2Z_iff {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det.natAbs = 1)
    (v : ℤ × ℤ) :
    PrimitiveLatticeVec (applyMat2Z A v) ↔ PrimitiveLatticeVec v := by
  have hdir : ∀ (M : Matrix (Fin 2) (Fin 2) ℤ) (w : ℤ × ℤ),
      PrimitiveLatticeVec (applyMat2Z M w) → PrimitiveLatticeVec w := by
    intro M w hMw
    unfold PrimitiveLatticeVec at hMw ⊢
    apply Nat.eq_one_of_dvd_one
    rw [← hMw]
    have hd1 : (Int.gcd w.1 w.2 : ℤ) ∣ (applyMat2Z M w).1 :=
      dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left w.1 w.2) _)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right w.1 w.2) _)
    have hd2 : (Int.gcd w.1 w.2 : ℤ) ∣ (applyMat2Z M w).2 :=
      dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left w.1 w.2) _)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right w.1 w.2) _)
    exact_mod_cast Int.dvd_gcd hd1 hd2
  refine ⟨hdir A v, fun hv => ?_⟩
  apply hdir (gl2ZInv A) (applyMat2Z A v)
  rw [← applyMat2Z_mul, gl2ZInv_mul hA, applyMat2Z_one]
  exact hv

/-- Linear torus endomorphism induced by an integer `2 × 2` matrix `A`. -/
def torusEnd (A : Matrix (Fin 2) (Fin 2) ℤ) (φ : Torus2) : Torus2 :=
  (A 0 0 • φ.1 + A 0 1 • φ.2, A 1 0 • φ.1 + A 1 1 • φ.2)

theorem torusEnd_continuous (A : Matrix (Fin 2) (Fin 2) ℤ) : Continuous (torusEnd A) :=
  ((continuous_zsmul (A 0 0) |>.comp continuous_fst).add
    (continuous_zsmul (A 0 1) |>.comp continuous_snd)).prodMk
  ((continuous_zsmul (A 1 0) |>.comp continuous_fst).add
    (continuous_zsmul (A 1 1) |>.comp continuous_snd))

theorem torusEnd_add (A : Matrix (Fin 2) (Fin 2) ℤ) (a b : Torus2) :
    torusEnd A (a + b) = torusEnd A a + torusEnd A b := by
  ext <;> simp [torusEnd, smul_add] <;> abel

theorem torusEnd_mul (A B : Matrix (Fin 2) (Fin 2) ℤ) (φ : Torus2) :
    torusEnd (A * B) φ = torusEnd A (torusEnd B φ) := by
  ext
  · simp only [torusEnd, Matrix.mul_apply, Fin.sum_univ_two, add_smul, smul_add, mul_smul]
    abel
  · simp only [torusEnd, Matrix.mul_apply, Fin.sum_univ_two, add_smul, smul_add, mul_smul]
    abel

theorem torusEnd_one (φ : Torus2) : torusEnd (1 : Matrix (Fin 2) (Fin 2) ℤ) φ = φ := by
  ext <;> simp [torusEnd]

theorem torusEnd_circleElem (A : Matrix (Fin 2) (Fin 2) ℤ) (v : ℤ × ℤ) (t : ℝ) :
    torusEnd A (circleElem v t) = circleElem (applyMat2Z A v) t := by
  have hzsmul : ∀ (n : ℤ) (x : ℝ), n • (x : S1) = (((n : ℝ) * x : ℝ) : S1) := fun n x => by
    rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
  ext
  · change A 0 0 • (((v.1 : ℝ) * t : ℝ) : S1) + A 0 1 • (((v.2 : ℝ) * t : ℝ) : S1) =
      ((((A 0 0 * v.1 + A 0 1 * v.2 : ℤ) : ℝ) * t : ℝ) : S1)
    rw [hzsmul, hzsmul, ← QuotientAddGroup.mk_add]
    congr 1; push_cast; ring
  · change A 1 0 • (((v.1 : ℝ) * t : ℝ) : S1) + A 1 1 • (((v.2 : ℝ) * t : ℝ) : S1) =
      ((((A 1 0 * v.1 + A 1 1 * v.2 : ℤ) : ℝ) * t : ℝ) : S1)
    rw [hzsmul, hzsmul, ← QuotientAddGroup.mk_add]
    congr 1; push_cast; ring

/-- Continuous torus automorphism `Torus2 ≃ₜ Torus2` induced by `A ∈ GL(2, ℤ)`. -/
def torusAuto (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det.natAbs = 1) : Torus2 ≃ₜ Torus2 where
  toFun := torusEnd A
  invFun := torusEnd (gl2ZInv A)
  left_inv := fun φ => by rw [← torusEnd_mul, gl2ZInv_mul hA, torusEnd_one]
  right_inv := fun φ => by rw [← torusEnd_mul, mul_gl2ZInv hA, torusEnd_one]
  continuous_toFun := torusEnd_continuous A
  continuous_invFun := torusEnd_continuous (gl2ZInv A)

theorem inCircleSubgroup_torusAuto {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det.natAbs = 1)
    (v : ℤ × ℤ) (a b : Torus2) :
    InCircleSubgroup (applyMat2Z A v) (torusAuto A hA a) (torusAuto A hA b) ↔
      InCircleSubgroup v a b := by
  have hfwd : ∀ (M : Matrix (Fin 2) (Fin 2) ℤ) (w : ℤ × ℤ) (x y : Torus2),
      InCircleSubgroup w x y → InCircleSubgroup (applyMat2Z M w) (torusEnd M x) (torusEnd M y) := by
    intro M w x y h
    rw [inCircleSubgroup_iff_sub_mem] at h ⊢
    obtain ⟨t, ht⟩ := h
    have hxy : y = x + circleElem w t := by
      rw [← ht, add_sub_cancel]
    refine ⟨t, ?_⟩
    rw [hxy, torusEnd_add, add_sub_cancel_left, torusEnd_circleElem]
  constructor
  · intro h
    have h2 := hfwd (gl2ZInv A) (applyMat2Z A v) (torusEnd A a) (torusEnd A b) h
    rw [← applyMat2Z_mul, gl2ZInv_mul hA, applyMat2Z_one,
      ← torusEnd_mul, gl2ZInv_mul hA, torusEnd_one,
      ← torusEnd_mul, gl2ZInv_mul hA, torusEnd_one] at h2
    exact h2
  · exact hfwd A v a b

/-- **`GL(2, ℤ)`-Equivariant Homeomorphism of `TorusGluedSpace`**:
every `A ∈ GL(2, ℤ)` induces a homeomorphism
`TorusGluedSpace v_L v_R ≃ₜ TorusGluedSpace (A v_L) (A v_R)` intertwining `torusGluedAction`
via `torusAuto A` and preserving `|det(v_L, v_R)|`. -/
def torusGluedSpace_gl2Z_homeomorph (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det.natAbs = 1)
    (v_L v_R : ℤ × ℤ) :
    TorusGluedSpace v_L v_R ≃ₜ TorusGluedSpace (applyMat2Z A v_L) (applyMat2Z A v_R) :=
  let fwd : TorusGluedSpace v_L v_R → TorusGluedSpace (applyMat2Z A v_L) (applyMat2Z A v_R) :=
    Quotient.map' (fun p => (p.1, torusAuto A hA p.2)) fun x y ⟨hs, h⟩ => by
      refine ⟨hs, ?_⟩
      rcases h with ⟨h0, hL⟩ | ⟨h1, hR⟩ | heq
      · exact Or.inl ⟨h0, (inCircleSubgroup_torusAuto hA v_L x.2 y.2).mpr hL⟩
      · exact Or.inr (Or.inl ⟨h1, (inCircleSubgroup_torusAuto hA v_R x.2 y.2).mpr hR⟩)
      · exact Or.inr (Or.inr (congrArg (torusAuto A hA) heq))
  let inv : TorusGluedSpace (applyMat2Z A v_L) (applyMat2Z A v_R) → TorusGluedSpace v_L v_R :=
    Quotient.map' (fun p => (p.1, (torusAuto A hA).symm p.2)) fun x y ⟨hs, h⟩ => by
      refine ⟨hs, ?_⟩
      rcases h with ⟨h0, hL⟩ | ⟨h1, hR⟩ | heq
      · left; refine ⟨h0, ?_⟩
        rw [← inCircleSubgroup_torusAuto hA v_L ((torusAuto A hA).symm x.2) ((torusAuto A hA).symm y.2),
          (torusAuto A hA).apply_symm_apply, (torusAuto A hA).apply_symm_apply]
        exact hL
      · right; left; refine ⟨h1, ?_⟩
        rw [← inCircleSubgroup_torusAuto hA v_R ((torusAuto A hA).symm x.2) ((torusAuto A hA).symm y.2),
          (torusAuto A hA).apply_symm_apply, (torusAuto A hA).apply_symm_apply]
        exact hR
      · exact Or.inr (Or.inr (congrArg (torusAuto A hA).symm heq))
  { toFun := fwd
    invFun := inv
    left_inv := fun q => by
      induction q using Quotient.ind with
      | _ p =>
        change Quotient.mk _ (p.1, (torusAuto A hA).symm (torusAuto A hA p.2)) = Quotient.mk _ p
        rw [(torusAuto A hA).symm_apply_apply]
    right_inv := fun q => by
      induction q using Quotient.ind with
      | _ p =>
        change Quotient.mk _ (p.1, torusAuto A hA ((torusAuto A hA).symm p.2)) = Quotient.mk _ p
        rw [(torusAuto A hA).apply_symm_apply]
    continuous_toFun := continuous_quot_lift _
      (continuous_quot_mk.comp (continuous_fst.prodMk ((torusAuto A hA).continuous.comp continuous_snd)))
    continuous_invFun := continuous_quot_lift _
      (continuous_quot_mk.comp (continuous_fst.prodMk ((torusAuto A hA).symm.continuous.comp continuous_snd))) }

theorem torusGluedSpace_gl2Z_equivariant (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det.natAbs = 1)
    (v_L v_R : ℤ × ℤ) (g : Torus2) (x : TorusGluedSpace v_L v_R) :
    torusGluedSpace_gl2Z_homeomorph A hA v_L v_R (torusGluedAction g x) =
      torusGluedAction (torusAuto A hA g) (torusGluedSpace_gl2Z_homeomorph A hA v_L v_R x) := by
  induction x using Quotient.ind with
  | _ p =>
    change Quotient.mk _ (p.1, torusEnd A (g + p.2)) =
      Quotient.mk _ (p.1, torusEnd A g + torusEnd A p.2)
    rw [torusEnd_add]

/-- Sign-flip invariance of `InCircleSubgroup`. -/
theorem inCircleSubgroup_neg (v : ℤ × ℤ) (a b : Torus2) :
    InCircleSubgroup (-v.1, -v.2) a b ↔ InCircleSubgroup v a b := by
  constructor
  · rintro ⟨t, h1, h2⟩
    refine ⟨-t, ?_, ?_⟩
    · simpa [Int.cast_neg, neg_mul, mul_neg] using h1
    · simpa [Int.cast_neg, neg_mul, mul_neg] using h2
  · rintro ⟨t, h1, h2⟩
    refine ⟨-t, ?_, ?_⟩
    · simpa [Int.cast_neg, neg_mul, mul_neg] using h1
    · simpa [Int.cast_neg, neg_mul, mul_neg] using h2

/-- `Torus2`-equivariant sign-flip homeomorphism on the left polar generator `v_L ↦ -v_L`. -/
def torusGluedSpace_neg_left (v_L v_R : ℤ × ℤ) :
    TorusGluedSpace v_L v_R ≃ₜ TorusGluedSpace (-v_L.1, -v_L.2) v_R where
  toFun := Quotient.map' id fun x y ⟨hs, h⟩ => ⟨hs, by
    rcases h with ⟨h0, hL⟩ | ⟨h1, hR⟩ | heq
    · exact Or.inl ⟨h0, (inCircleSubgroup_neg v_L x.2 y.2).mpr hL⟩
    · exact Or.inr (Or.inl ⟨h1, hR⟩)
    · exact Or.inr (Or.inr heq)⟩
  invFun := Quotient.map' id fun x y ⟨hs, h⟩ => ⟨hs, by
    rcases h with ⟨h0, hL⟩ | ⟨h1, hR⟩ | heq
    · exact Or.inl ⟨h0, (inCircleSubgroup_neg v_L x.2 y.2).mp hL⟩
    · exact Or.inr (Or.inl ⟨h1, hR⟩)
    · exact Or.inr (Or.inr heq)⟩
  left_inv := fun q => by induction q using Quotient.ind with | _ p => rfl
  right_inv := fun q => by induction q using Quotient.ind with | _ p => rfl
  continuous_toFun := continuous_quot_lift _ continuous_quot_mk
  continuous_invFun := continuous_quot_lift _ continuous_quot_mk

/-- `Torus2`-equivariant sign-flip homeomorphism on the right polar generator `v_R ↦ -v_R`. -/
def torusGluedSpace_neg_right (v_L v_R : ℤ × ℤ) :
    TorusGluedSpace v_L v_R ≃ₜ TorusGluedSpace v_L (-v_R.1, -v_R.2) where
  toFun := Quotient.map' id fun x y ⟨hs, h⟩ => ⟨hs, by
    rcases h with ⟨h0, hL⟩ | ⟨h1, hR⟩ | heq
    · exact Or.inl ⟨h0, hL⟩
    · exact Or.inr (Or.inl ⟨h1, (inCircleSubgroup_neg v_R x.2 y.2).mpr hR⟩)
    · exact Or.inr (Or.inr heq)⟩
  invFun := Quotient.map' id fun x y ⟨hs, h⟩ => ⟨hs, by
    rcases h with ⟨h0, hL⟩ | ⟨h1, hR⟩ | heq
    · exact Or.inl ⟨h0, hL⟩
    · exact Or.inr (Or.inl ⟨h1, (inCircleSubgroup_neg v_R x.2 y.2).mp hR⟩)
    · exact Or.inr (Or.inr heq)⟩
  left_inv := fun q => by induction q using Quotient.ind with | _ p => rfl
  right_inv := fun q => by induction q using Quotient.ind with | _ p => rfl
  continuous_toFun := continuous_quot_lift _ continuous_quot_mk
  continuous_invFun := continuous_quot_lift _ continuous_quot_mk

/-- `Torus2`-equivariant endpoint-reversal homeomorphism `s ↦ 1 - s` swapping `(v_L, v_R)`. -/
def torusGluedSpace_swap (v_L v_R : ℤ × ℤ) :
    TorusGluedSpace v_L v_R ≃ₜ TorusGluedSpace v_R v_L :=
  let rev : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
    fun s => ⟨1 - s.1, ⟨sub_nonneg.mpr s.2.2, by linarith [s.2.1]⟩⟩
  have hrev_cont : Continuous rev :=
    Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _
  have hrev_inv : ∀ s, rev (rev s) = s := fun s => Subtype.ext (by change 1 - (1 - s.1) = s.1; ring)
  let mapSwap : ∀ (u w : ℤ × ℤ), TorusGluedSpace u w → TorusGluedSpace w u := fun u w =>
    Quotient.map' (fun p => (rev p.1, p.2)) fun x y ⟨hs, h⟩ => by
      refine ⟨congrArg rev hs, ?_⟩
      rcases h with ⟨h0, hL⟩ | ⟨h1, hR⟩ | heq
      · exact Or.inr (Or.inl ⟨by change 1 - x.1.1 = 1; linarith, hL⟩)
      · exact Or.inl ⟨by change 1 - x.1.1 = 0; linarith, hR⟩
      · exact Or.inr (Or.inr heq)
  { toFun := mapSwap v_L v_R
    invFun := mapSwap v_R v_L
    left_inv := fun q => by
      induction q using Quotient.ind with
      | _ p =>
        change Quotient.mk _ (rev (rev p.1), p.2) = Quotient.mk _ p
        rw [hrev_inv]
    right_inv := fun q => by
      induction q using Quotient.ind with
      | _ p =>
        change Quotient.mk _ (rev (rev p.1), p.2) = Quotient.mk _ p
        rw [hrev_inv]
    continuous_toFun := continuous_quot_lift _
      (continuous_quot_mk.comp ((hrev_cont.comp continuous_fst).prodMk continuous_snd))
    continuous_invFun := continuous_quot_lift _
      (continuous_quot_mk.comp ((hrev_cont.comp continuous_fst).prodMk continuous_snd)) }

theorem torusGluedSpace_swap_equivariant (v_L v_R : ℤ × ℤ) (g : Torus2)
    (x : TorusGluedSpace v_L v_R) :
    torusGluedSpace_swap v_L v_R (torusGluedAction g x) =
      torusGluedAction g (torusGluedSpace_swap v_L v_R x) := by
  induction x using Quotient.ind with | _ p => rfl

/-- Angular basis swap matrix `!![0, 1; 1, 0] ∈ GL(2, ℤ)` matching `WeylMap.swapAngular` /
`WeylMap.reflectWeyl`. -/
def angularSwapMat : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]

theorem angularSwapMat_det_natAbs : angularSwapMat.det.natAbs = 1 := by
  have hd : angularSwapMat.det = -1 := by simp [angularSwapMat, Matrix.det_fin_two]
  rw [hd]; rfl

/-- Combined angular-swap + horizon-reversal homeomorphism matching Weyl orientation reflection:
maps `TorusGluedSpace v_L v_R` equivariantly to `TorusGluedSpace (v_R.2, v_R.1) (v_L.2, v_L.1)`
while preserving `|det(v_L, v_R)|`. -/
def torusGluedSpace_reflect_weyl (v_L v_R : ℤ × ℤ) :
    TorusGluedSpace v_L v_R ≃ₜ
      TorusGluedSpace (applyMat2Z angularSwapMat v_R) (applyMat2Z angularSwapMat v_L) :=
  (torusGluedSpace_swap v_L v_R).trans
    (torusGluedSpace_gl2Z_homeomorph angularSwapMat angularSwapMat_det_natAbs v_R v_L)

theorem latticeDet_reflect_weyl_natAbs (v_L v_R : ℤ × ℤ) :
    (latticeDet (applyMat2Z angularSwapMat v_R) (applyMat2Z angularSwapMat v_L)).natAbs =
      (latticeDet v_L v_R).natAbs := by
  rw [latticeDet_applyMat2Z_natAbs angularSwapMat_det_natAbs]
  have hswap : latticeDet v_R v_L = -latticeDet v_L v_R := by
    simp only [latticeDet]; ring
  rw [hswap, Int.natAbs_neg]

end GL2ZEquivariance

end

end TruthMines.Results.VacuumBlackLensNonexistence.Bridges
