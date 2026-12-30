module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three-dimensional horizon cross-sections, lens spaces, and cohomogeneity-one `T²` gluings

Defines the standard three-manifolds `S³`, `S¹ × S²`, the genuine topological lens spaces
`L(p, q) = S³ / ℤ_p` (`p ≥ 1`, `gcd(p, q) = 1`) as quotient spaces of `S³ ⊂ ℝ⁴ ≅ ℂ²`, and
the cohomogeneity-one `T²` solid-torus gluing `TorusGluedSpace v_L v_R` obtained from
`[0, 1] × T²` by collapsing the primitive circle subgroups `S¹_{v_L}` at `s = 0` and
`S¹_{v_R}` at `s = 1`, together with its canonical `U(1)²` translation action
`torusGluedAct`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.VacuumBlackLensNonexistence

noncomputable section

/-- The standard circle `ℝ / 2πℤ`. -/
abbrev S1 : Type := AddCircle (2 * Real.pi)

/-- The standard two-torus `T² = (ℝ / 2πℤ)²`. -/
abbrev Torus2 : Type := S1 × S1

/-- Ambient three-dimensional Euclidean space `ℝ³`. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Ambient four-dimensional Euclidean space `ℝ⁴ ≅ ℂ²`. -/
abbrev Vec4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit two-sphere `S² ⊂ ℝ³`. -/
abbrev S2 : Type := Metric.sphere (0 : Vec3) 1

/-- The unit three-sphere `S³ ⊂ ℝ⁴ ≅ ℂ²`. -/
abbrev S3 : Type := Metric.sphere (0 : Vec4) 1

/-- The standard ring cross-section `S¹ × S²`. -/
abbrev S1xS2 : Type := S1 × S2

/-- Simultaneous orthogonal rotation of the `(0, 1)` and `(2, 3)` coordinate planes in `ℝ⁴`. -/
def rot4 (θ₁ θ₂ : ℝ) (x : Vec4) : Vec4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm
    ![Real.cos θ₁ * x 0 - Real.sin θ₁ * x 1,
      Real.sin θ₁ * x 0 + Real.cos θ₁ * x 1,
      Real.cos θ₂ * x 2 - Real.sin θ₂ * x 3,
      Real.sin θ₂ * x 2 + Real.cos θ₂ * x 3]

/-- Simultaneous rotation restricted to the unit three-sphere `S³ ⊂ ℝ⁴`. -/
def rotS3 (θ₁ θ₂ : ℝ) (x : S3) : S3 :=
  ⟨rot4 θ₁ θ₂ x.1, by
    have hx : ‖x.1‖ = 1 := by simp
    have hsq : ∑ i : Fin 4, (x.1 i) ^ 2 = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq x.1
      rw [hx, one_pow] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1.symm
    have hrot : ‖rot4 θ₁ θ₂ x.1‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [rot4, WithLp.equiv_symm_apply, Real.norm_eq_abs, sq_abs, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have h1 : Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₁
      have h2 : Real.cos θ₂ ^ 2 + Real.sin θ₂ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₂
      have hx4 : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 + x.1 3 ^ 2 = 1 := by
        simpa [Fin.sum_univ_four] using hsq
      nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1), sq_nonneg (x.1 2), sq_nonneg (x.1 3)]
    have hnorm : ‖rot4 θ₁ θ₂ x.1‖ = 1 := by
      nlinarith [norm_nonneg (rot4 θ₁ θ₂ x.1)]
    rw [Metric.mem_sphere, dist_zero_right]
    exact hnorm⟩

/-- Standard `ℤ / pℤ` action on `S³ ⊂ ℂ²` defining the lens space `L(p, q)`:
`k · (z₁, z₂) = (e^{2π i k / p} z₁, e^{2π i k q / p} z₂)`. -/
def lensStep (p q : ℕ) (k : ZMod p) (x : S3) : S3 :=
  rotS3 (2 * Real.pi * (k.val : ℝ) / (p : ℝ))
    (2 * Real.pi * (k.val : ℝ) * (q : ℝ) / (p : ℝ)) x

/-- Orbit equivalence relation of the standard `ℤ / pℤ` action on `S³`. -/
def lensSetoid (p q : ℕ) [NeZero p] : Setoid S3 where
  r x y := ∃ k : ZMod p, lensStep p q k x = y
  iseqv := by
    have hrot_zero : ∀ x : S3, rotS3 0 0 x = x := by
      intro x
      apply Subtype.ext
      ext i
      change rot4 0 0 x.1 i = x.1 i
      fin_cases i <;> simp [rot4]
    have hrot_add : ∀ a₁ a₂ b₁ b₂ x, rotS3 (a₁ + b₁) (a₂ + b₂) x = rotS3 a₁ a₂ (rotS3 b₁ b₂ x) := by
      intro a₁ a₂ b₁ b₂ x
      apply Subtype.ext
      ext i
      change rot4 (a₁ + b₁) (a₂ + b₂) x.1 i = rot4 a₁ a₂ (rot4 b₁ b₂ x.1) i
      fin_cases i <;>
        simp [rot4, Real.cos_add, Real.sin_add] <;> ring
    have hrot_per : ∀ (m₁ m₂ : ℤ) (a₁ a₂ : ℝ) (x : S3),
        rotS3 (a₁ + m₁ * (2 * Real.pi)) (a₂ + m₂ * (2 * Real.pi)) x = rotS3 a₁ a₂ x := by
      intro m₁ m₂ a₁ a₂ x
      apply Subtype.ext
      ext i
      change rot4 (a₁ + m₁ * (2 * Real.pi)) (a₂ + m₂ * (2 * Real.pi)) x.1 i = rot4 a₁ a₂ x.1 i
      fin_cases i <;>
        simp [rot4, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
    have hstep_add : ∀ (k₁ k₂ : ZMod p) (x : S3),
        lensStep p q (k₁ + k₂) x = lensStep p q k₁ (lensStep p q k₂ x) := by
      intro k₁ k₂ x
      unfold lensStep
      rw [← hrot_add]
      have hdiv : ((k₁ + k₂).val : ℤ) + ((k₁.val + k₂.val) / p : ℕ) * (p : ℤ) =
          (k₁.val : ℤ) + (k₂.val : ℤ) := by
        have h := Nat.mod_add_div (k₁.val + k₂.val) p
        rw [ZMod.val_add]
        exact_mod_cast (by linarith : (k₁.val + k₂.val) % p + (k₁.val + k₂.val) / p * p =
          k₁.val + k₂.val)
      have hdivR : (((k₁ + k₂).val : ℝ) + (((k₁.val + k₂.val) / p : ℕ) : ℝ) * (p : ℝ)) =
          (k₁.val : ℝ) + (k₂.val : ℝ) := by exact_mod_cast hdiv
      let m : ℤ := -(((k₁.val + k₂.val) / p : ℕ) : ℤ)
      have h1 : 2 * Real.pi * ((k₁ + k₂).val : ℝ) / (p : ℝ) =
          (2 * Real.pi * (k₁.val : ℝ) / (p : ℝ) + 2 * Real.pi * (k₂.val : ℝ) / (p : ℝ)) +
            (m : ℝ) * (2 * Real.pi) := by
        simp only [m, Int.cast_neg, Int.cast_natCast]
        field_simp [hp]
        linarith
      have h2 : 2 * Real.pi * ((k₁ + k₂).val : ℝ) * (q : ℝ) / (p : ℝ) =
          (2 * Real.pi * (k₁.val : ℝ) * (q : ℝ) / (p : ℝ) +
            2 * Real.pi * (k₂.val : ℝ) * (q : ℝ) / (p : ℝ)) +
            ((m * (q : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
        simp only [m, Int.cast_mul, Int.cast_neg, Int.cast_natCast]
        field_simp [hp]
        nlinarith
      rw [h1, h2]
      exact hrot_per m (m * (q : ℤ)) _ _ x
    refine ⟨?_, ?_, ?_⟩
    · intro x
      refine ⟨0, ?_⟩
      simp [lensStep, hrot_zero]
    · rintro x y ⟨k, rfl⟩
      refine ⟨-k, ?_⟩
      rw [← hstep_add, neg_add_cancel]
      simp [lensStep, hrot_zero]
    · rintro x y z ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
      exact ⟨k₂ + k₁, hstep_add k₂ k₁ x⟩

/-- The topological lens space `L(p, q) = S³ / ℤ_p` with its quotient topology. -/
def LensSpace (p q : ℕ) [NeZero p] : Type :=
  Quotient (lensSetoid p q)

instance instTopologicalSpaceLensSpace (p q : ℕ) [NeZero p] :
    TopologicalSpace (LensSpace p q) :=
  inferInstanceAs (TopologicalSpace (Quotient (lensSetoid p q)))

/-- A lattice vector `v ∈ ℤ²` is primitive when its coordinates are coprime. -/
def PrimitiveLatticeVec (v : ℤ × ℤ) : Prop :=
  Int.gcd v.1 v.2 = 1

/-- Oriented `2 × 2` integer determinant `det(v_L, v_R)`. -/
def latticeDet (v_L v_R : ℤ × ℤ) : ℤ :=
  v_L.1 * v_R.2 - v_L.2 * v_R.1

/-- Equivalence on `T² = (ℝ / 2πℤ)²` identifying points in the same coset of the
circle subgroup `S¹_v = { (v.1 * t, v.2 * t) mod 2π | t ∈ ℝ }`. -/
def InCircleSubgroup (v : ℤ × ℤ) (a b : Torus2) : Prop :=
  ∃ t : ℝ, b.1 = a.1 + ((v.1 : ℝ) * t : S1) ∧ b.2 = a.2 + ((v.2 : ℝ) * t : S1)

/-- Quotient equivalence relation on `[0, 1] × T²` collapsing the circle subgroup
`S¹_{v_L}` at `s = 0` and `S¹_{v_R}` at `s = 1`. -/
def torusGluedSetoid (v_L v_R : ℤ × ℤ) : Setoid (Set.Icc (0 : ℝ) 1 × Torus2) where
  r x y :=
    x.1 = y.1 ∧
      ((x.1.1 = 0 ∧ InCircleSubgroup v_L x.2 y.2) ∨
       (x.1.1 = 1 ∧ InCircleSubgroup v_R x.2 y.2) ∨
       x.2 = y.2)
  iseqv := by
    have hrefl : ∀ v a, InCircleSubgroup v a a := fun v a => ⟨0, by simp, by simp⟩
    have hsymm : ∀ v a b, InCircleSubgroup v a b → InCircleSubgroup v b a := by
      rintro v a b ⟨t, h1, h2⟩
      refine ⟨-t, ?_, ?_⟩
      · rw [h1, mul_neg, QuotientAddGroup.mk_neg, add_neg_cancel_right]
      · rw [h2, mul_neg, QuotientAddGroup.mk_neg, add_neg_cancel_right]
    have htrans : ∀ v a b c, InCircleSubgroup v a b → InCircleSubgroup v b c →
        InCircleSubgroup v a c := by
      rintro v a b c ⟨t₁, h1, h2⟩ ⟨t₂, h3, h4⟩
      refine ⟨t₁ + t₂, ?_, ?_⟩
      · rw [h3, h1, mul_add, QuotientAddGroup.mk_add, add_assoc]
      · rw [h4, h2, mul_add, QuotientAddGroup.mk_add, add_assoc]
    refine ⟨fun x => ⟨rfl, Or.inr (Or.inr rfl)⟩, ?_, ?_⟩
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

/-- The cohomogeneity-one `T²` solid-torus gluing space obtained from `[0, 1] × T²`
by collapsing `S¹_{v_L}` at `s = 0` and `S¹_{v_R}` at `s = 1`. -/
def TorusGluedSpace (v_L v_R : ℤ × ℤ) : Type :=
  Quotient (torusGluedSetoid v_L v_R)

instance instTopologicalSpaceTorusGluedSpace (v_L v_R : ℤ × ℤ) :
    TopologicalSpace (TorusGluedSpace v_L v_R) :=
  inferInstanceAs (TopologicalSpace (Quotient (torusGluedSetoid v_L v_R)))

/-- Standard `2π`-periodic `U(1)²` translation action on `TorusGluedSpace v_L v_R`,
sending `[s, (φ₁, φ₂)]` to `[s, (φ₁ + θ₁, φ₂ + θ₂)]`. -/
def torusGluedAct (v_L v_R : ℤ × ℤ) (θ₁ θ₂ : ℝ) :
    TorusGluedSpace v_L v_R → TorusGluedSpace v_L v_R :=
  Quotient.lift
    (fun x => Quotient.mk (torusGluedSetoid v_L v_R)
      (x.1, (x.2.1 + (θ₁ : S1), x.2.2 + (θ₂ : S1))))
    (by
      intro x y ⟨hs, h⟩
      apply Quotient.sound
      refine ⟨hs, ?_⟩
      have hshift : ∀ (v : ℤ × ℤ) (a b : Torus2), InCircleSubgroup v a b →
          InCircleSubgroup v (a.1 + (θ₁ : S1), a.2 + (θ₂ : S1))
            (b.1 + (θ₁ : S1), b.2 + (θ₂ : S1)) := by
        rintro v a b ⟨t, h1, h2⟩
        refine ⟨t, ?_, ?_⟩
        · dsimp only; rw [h1]; abel
        · dsimp only; rw [h2]; abel
      rcases h with ⟨h0, hL⟩ | ⟨h1, hR⟩ | heq
      · exact Or.inl ⟨h0, hshift v_L x.2 y.2 hL⟩
      · exact Or.inr (Or.inl ⟨h1, hshift v_R x.2 y.2 hR⟩)
      · exact Or.inr (Or.inr (by rw [heq])))

end

end TruthMines.Results.VacuumBlackLensNonexistence
