module

public import TruthMines.Core.Analysis.FiniteDimensionalIsometry.InvariantForm
public import TruthMines.Results.MazurRotationFiniteRankIsometry.AdjointPairs

/-!
# An invariant form on the range of a minimal idempotent

Let `e` be a minimal idempotent of the adjoint algebra `𝒜` of the finite-rank isometries of `E`, and
let `Y` be its (finite-dimensional) range. The full isometry group does not act on `Y`, but every
isometry `S` has a compression `e S e`, whose formal adjoint is `e S⁻¹ e`. We construct a positive
definite form on `Y` for which `e S e` and `e S⁻¹ e` are mutually adjoint, for *all* isometries `S`
(`exists_isCornerForm`).

The compressions satisfy `(e S⁻¹ e) (e S e) = μ e` with `μ ≥ 0`, and `‖e S y‖ ^ 2 ≤ C μ ‖y‖ ^ 2` on
`Y` with `C` independent of `S`: the relevant self-adjoint operators act on a space of dimension at
most `2 dim M`, where `M` carries `e`. The normalised compressions, together with the unitary group
of the finite-dimensional algebra `e 𝒜 e`, therefore generate a bounded group, and Auerbach's
theorem applies to it.
-/

@[expose] public section

open Module
open TruthMines.Core.Analysis.FiniteDimensionalIsometry

namespace TruthMines.Results.MazurRotationFiniteRankIsometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {e r r' : E →L[ℝ] E}

/-- Operators `r = c S` and `r' = S⁻¹ c'` in the corner of `e`, where `S` is an isometry and
`(c, c')` an adjoint pair. -/
structure IsCornerPair (e r r' : E →L[ℝ] E) : Prop where
  mem : ∃ S : E ≃ₗᵢ[ℝ] E, (r * toOp S⁻¹, toOp S * r') ∈ adjointPairs E
  left : e * r = r
  right : r * e = r
  left' : e * r' = r'
  right' : r' * e = r'

namespace IsCornerPair

theorem swap (h : IsCornerPair e r r') : IsCornerPair e r' r := by
  obtain ⟨S, hS⟩ := h.mem
  refine ⟨⟨S⁻¹, ?_⟩, h.left', h.right', h.left, h.right⟩
  convert adjointPairs_conj S⁻¹ (adjointPairs_swap hS) using 2
  · rw [← mul_assoc, toOp_inv_mul, one_mul]
  · rw [inv_inv, mul_assoc, mul_assoc, toOp_inv_mul, mul_one]

theorem mul {s s' : E →L[ℝ] E} (h : IsCornerPair e r r') (h' : IsCornerPair e s s') :
    IsCornerPair e (r * s) (s' * r') := by
  obtain ⟨S, hS⟩ := h.mem
  obtain ⟨T, hT⟩ := h'.mem
  refine ⟨⟨S * T, ?_⟩, by rw [← mul_assoc, h.left], by rw [mul_assoc, h'.right],
    by rw [← mul_assoc, h'.left'], by rw [mul_assoc, h.right']⟩
  convert adjointPairs_mul hS (adjointPairs_conj S hT) using 2
  · calc r * s * toOp (S * T)⁻¹ = r * 1 * s * toOp T⁻¹ * toOp S⁻¹ := by
          rw [mul_inv_rev, map_mul]; simp only [mul_assoc, mul_one]
      _ = _ := by rw [← toOp_inv_mul S]; simp only [mul_assoc]
  · calc toOp (S * T) * (s' * r') = toOp S * toOp T * s' * 1 * r' := by
          rw [map_mul]; simp only [mul_assoc, one_mul]
      _ = _ := by rw [← toOp_inv_mul S]; simp only [mul_assoc]

theorem smul (c : ℝ) (h : IsCornerPair e r r') : IsCornerPair e (c • r) (c • r') := by
  obtain ⟨S, hS⟩ := h.mem
  exact ⟨⟨S, by simpa using Submodule.smul_mem _ c hS⟩, by rw [mul_smul_comm, h.left],
    by rw [smul_mul_assoc, h.right], by rw [mul_smul_comm, h.left'],
    by rw [smul_mul_assoc, h.right']⟩

end IsCornerPair

namespace IsMinimalIdempotent

theorem apply_apply (he : IsMinimalIdempotent e) (x : E) : e (e x) = e x :=
  congrArg (fun a : E →L[ℝ] E => a x) he.idem

/-- The range of a minimal idempotent contains a nonzero vector. -/
theorem exists_fixed (he : IsMinimalIdempotent e) : ∃ y, e y = y ∧ y ≠ 0 := by
  obtain ⟨v, hv⟩ : ∃ v, e v ≠ 0 := by
    by_contra h
    push Not at h
    exact he.ne_zero (ContinuousLinearMap.ext h)
  exact ⟨e v, he.apply_apply v, hv⟩

theorem isCornerPair_self (he : IsMinimalIdempotent e) : IsCornerPair e e e :=
  ⟨⟨1, by simpa using he.selfAdjoint⟩, he.idem, he.idem, he.idem, he.idem⟩

/-- The compression of an isometry to the range of `e`. -/
theorem isCornerPair_isometry (he : IsMinimalIdempotent e) (S : E ≃ₗᵢ[ℝ] E) :
    IsCornerPair e (e * toOp S * e) (e * toOp S⁻¹ * e) := by
  refine ⟨⟨S, ?_⟩, by simp only [← mul_assoc, he.idem], by rw [mul_assoc, he.idem],
    by simp only [← mul_assoc, he.idem], by rw [mul_assoc, he.idem]⟩
  convert adjointPairs_mul he.selfAdjoint (adjointPairs_conj S he.selfAdjoint) using 2
  · simp only [mul_assoc]
  · simp only [mul_assoc]

/-- `r' r = ν e` with `ν ≥ 0`, and `ν = 0` only if `r = 0`. -/
theorem exists_scalar (he : IsMinimalIdempotent e) (h : IsCornerPair e r r') :
    ∃ ν : ℝ, r' * r = ν • e ∧ 0 ≤ ν ∧ (ν = 0 → r = 0) := by
  obtain ⟨S, hS⟩ := h.mem
  have h1 := adjointPairs_conj S⁻¹ (adjointPairs_mul (adjointPairs_swap hS) hS)
  have h2 : toOp S⁻¹ * (toOp S * r' * (r * toOp S⁻¹)) * toOp S⁻¹⁻¹ = r' * r := by
    calc _ = (toOp S⁻¹ * toOp S) * r' * r * (toOp S⁻¹ * toOp S) := by
          rw [inv_inv]; simp only [mul_assoc]
      _ = _ := by rw [toOp_inv_mul, one_mul, mul_one]
  rw [h2] at h1
  obtain ⟨ν, hν⟩ := he.scalar _ h1 (by rw [← mul_assoc, h.left', mul_assoc, h.right])
  obtain ⟨y, hy, hy0⟩ := he.exists_fixed
  have hry : r' (r y) = ν • y := by
    have := congrArg (fun a : E →L[ℝ] E => a y) hν
    change r' (r y) = ν • e y at this
    rwa [hy] at this
  have hSy : S⁻¹ (S y) = y := by simp
  have h3 := nonneg_of_apply_apply hS (y := S y) (r := ν)
    (fun h0 => hy0 ((map_eq_zero_iff _ S.injective).mp h0)) (by
      change S (r' (r (S⁻¹ (S y)))) = _
      rw [hSy, hry, map_smul])
  refine ⟨ν, hν, h3.1, ?_⟩
  rintro rfl
  have h4 : r * toOp S⁻¹ = 0 := eq_zero_of_mul_eq_zero hS (by
    calc toOp S * r' * (r * toOp S⁻¹) = toOp S * (r' * r) * toOp S⁻¹ := by simp only [mul_assoc]
      _ = 0 := by rw [hν, zero_smul, mul_zero, zero_mul])
  calc r = r * toOp S⁻¹ * toOp S := by rw [mul_assoc, toOp_inv_mul, mul_one]
    _ = 0 := by rw [h4, zero_mul]

/-- The scalars attached to `(r, r')` and to `(r', r)` agree. -/
theorem mul_eq_smul_swap (he : IsMinimalIdempotent e) (h : IsCornerPair e r r') {ν : ℝ}
    (hν : r' * r = ν • e) : r * r' = ν • e := by
  obtain ⟨ν', hν', -, h0⟩ := he.exists_scalar h.swap
  by_cases hr : r = 0
  · have h1 : ν = 0 := by
      rw [hr, mul_zero] at hν
      exact (smul_eq_zero.mp hν.symm).resolve_right he.ne_zero
    rw [hr, h1, zero_mul, zero_smul]
  · have h1 : ν' • r = ν • r := by
      calc ν' • r = r * r' * r := by rw [hν', smul_mul_assoc, h.left]
        _ = ν • r := by rw [mul_assoc, hν, mul_smul_comm, h.right]
    rw [hν', smul_left_injective ℝ hr h1]

/-- The compressions of isometries are bounded in terms of their scalars. -/
theorem exists_bound_isometry (he : IsMinimalIdempotent e) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : E ≃ₗᵢ[ℝ] E) (μ : ℝ), (e * toOp S⁻¹ * e) * (e * toOp S * e) = μ • e →
      ∀ y, e y = y → C * ‖(e * toOp S * e) y‖ ^ 2 ≤ μ * ‖y‖ ^ 2 := by
  obtain ⟨M, hM, h⟩ := he.selfAdjoint
  refine ⟨auerbachConst (2 * finrank ℝ M), auerbachConst_pos _, fun S μ hμ y hy => ?_⟩
  have hw := pairsOn_conj S⁻¹ h
  set w := toOp S⁻¹ * e * toOp S⁻¹⁻¹ with hwdef
  set N := M ⊔ M.map ((S⁻¹).toLinearEquiv : E →ₗ[ℝ] E) with hN
  have hdim : finrank ℝ N ≤ 2 * finrank ℝ M := by
    have h1 := Submodule.finrank_add_le_finrank_add_finrank M
      (M.map ((S⁻¹).toLinearEquiv : E →ₗ[ℝ] E))
    have h2 := Submodule.finrank_map_le ((S⁻¹).toLinearEquiv : E →ₗ[ℝ] E) M
    rw [← hN] at h1
    omega
  have hyN : y ∈ N := Submodule.mem_sup_left (hy ▸ apply_mem_of_mem_pairsOn h y)
  have hwe : w * e = toOp S⁻¹ * (e * toOp S * e) := by
    rw [hwdef, inv_inv]; simp only [mul_assoc]
  have hww : w * w = w := by
    calc w * w = toOp S⁻¹ * e * (toOp S * toOp S⁻¹) * e * toOp S := by
          rw [hwdef, inv_inv]; simp only [mul_assoc]
      _ = toOp S⁻¹ * (e * e) * toOp S := by rw [toOp_mul_inv, mul_one, mul_assoc (toOp S⁻¹) e e]
      _ = w := by rw [he.idem, hwdef, inv_inv]
  have hewwe : e * w * (w * e) = μ • e := by
    calc e * w * (w * e) = e * (w * w) * e := by simp only [mul_assoc]
      _ = (e * toOp S⁻¹ * e) * (e * toOp S * e) := by
          rw [hww, mul_assoc, hwe]
          simp only [← mul_assoc]
          rw [mul_assoc (e * toOp S⁻¹) e e, he.idem]
      _ = μ • e := hμ
  have h1 := norm_sq_apply_le (M := N) (pairsOn_mul (pairsOn_mono le_sup_right hw)
    (pairsOn_mono le_sup_left h)) hyN (r := μ) (by
      have := congrArg (fun a : E →L[ℝ] E => a y) hewwe
      change (e * w) ((w * e) y) = μ • e y at this
      rwa [hy] at this)
  have h2 : ‖(w * e) y‖ = ‖(e * toOp S * e) y‖ := by
    rw [hwe]
    exact (S⁻¹).norm_map _
  rw [h2] at h1
  exact le_trans (mul_le_mul_of_nonneg_right (auerbachConst_anti hdim) (sq_nonneg _)) h1

/-- The corner `e 𝒜 e`, as a space of adjoint pairs. -/
def cornerPairs (e : E →L[ℝ] E) : Submodule ℝ ((E →L[ℝ] E) × (E →L[ℝ] E)) where
  carrier := {p | p ∈ adjointPairs E ∧ e * p.1 = p.1 ∧ p.1 * e = p.1}
  add_mem' := fun {p q} hp hq => ⟨Submodule.add_mem _ hp.1 hq.1,
    by rw [Prod.fst_add, mul_add, hp.2.1, hq.2.1], by rw [Prod.fst_add, add_mul, hp.2.2, hq.2.2]⟩
  zero_mem' := ⟨Submodule.zero_mem _, mul_zero _, zero_mul _⟩
  smul_mem' := fun c p hp => ⟨Submodule.smul_mem _ c hp.1,
    by rw [Prod.smul_fst, mul_smul_comm, hp.2.1], by rw [Prod.smul_fst, smul_mul_assoc, hp.2.2]⟩

/-- The corner `e 𝒜 e` acts faithfully on the range of `e`, so it is finite-dimensional. -/
theorem finiteDimensional_cornerPairs (he : IsMinimalIdempotent e) :
    FiniteDimensional ℝ (cornerPairs e) := by
  have := finiteDimensional_range he.selfAdjoint
  let Y := LinearMap.range (e : E →ₗ[ℝ] E)
  let eY : E →ₗ[ℝ] Y := (e : E →ₗ[ℝ] E).rangeRestrict
  let φ : cornerPairs e →ₗ[ℝ] (Y →ₗ[ℝ] Y) :=
    { toFun := fun p => eY ∘ₗ (p.1.1 : E →ₗ[ℝ] E) ∘ₗ Y.subtype
      map_add' := fun p q => by ext; simp
      map_smul' := fun c p => by ext; simp }
  refine FiniteDimensional.of_injective φ ?_
  rw [injective_iff_map_eq_zero]
  rintro ⟨⟨d, d'⟩, h, h1, h2⟩ h0
  replace h1 : e * d = d := h1
  replace h2 : d * e = d := h2
  have hd : d = 0 := by
    rw [← h2, ← h1]
    ext x
    have h3 := congrArg (fun a : Y →ₗ[ℝ] Y => ((a ⟨e x, x, rfl⟩ : Y) : E)) h0
    exact h3
  subst hd
  obtain rfl : d' = 0 := eq_zero_of_zero_left h
  rfl

/-- The elements of the corner `e 𝒜 e` are bounded in terms of their scalars. -/
theorem exists_bound_corner (he : IsMinimalIdempotent e) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d d' : E →L[ℝ] E) (κ : ℝ), (d, d') ∈ adjointPairs E → e * d = d →
      d * e = d → d' * d = κ • e → ∀ y, e y = y → C * ‖d y‖ ^ 2 ≤ κ * ‖y‖ ^ 2 := by
  have := he.finiteDimensional_cornerPairs
  obtain ⟨M, hM, h⟩ := exists_le_pairsOn (D := cornerPairs e)
    (Submodule.fg_iff_finiteDimensional _ |>.mpr this) fun p hp => hp.1
  refine ⟨auerbachConst (finrank ℝ M), auerbachConst_pos _, fun d d' κ hd h1 h2 hκ y hy => ?_⟩
  have hyM : y ∈ M :=
    hy ▸ apply_mem_of_mem_pairsOn (h (x := (e, e)) ⟨he.selfAdjoint, he.idem, he.idem⟩) y
  refine norm_sq_apply_le (h (x := (d, d')) ⟨hd, h1, h2⟩) hyM ?_
  have := congrArg (fun a : E →L[ℝ] E => a y) hκ
  change d' (d y) = κ • e y at this
  rwa [hy] at this

/-- **Uniform bound.** Every corner pair `(r, r')` with `r' r = ν e` satisfies
`C ‖r y‖ ^ 2 ≤ ν ‖y‖ ^ 2` on the range of `e`, with `C > 0` independent of the pair. -/
theorem exists_uniform_bound (he : IsMinimalIdempotent e) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r r' : E →L[ℝ] E) (ν : ℝ), IsCornerPair e r r' → r' * r = ν • e →
      ∀ y, e y = y → C * ‖r y‖ ^ 2 ≤ ν * ‖y‖ ^ 2 := by
  obtain ⟨C₁, hC₁, h₁⟩ := he.exists_bound_isometry
  obtain ⟨C₂, hC₂, h₂⟩ := he.exists_bound_corner
  refine ⟨C₂ * C₁, mul_pos hC₂ hC₁, fun r r' ν hr hν y hy => ?_⟩
  obtain ⟨ν', hν', hν0, -⟩ := he.exists_scalar hr
  obtain rfl : ν' = ν := smul_left_injective ℝ he.ne_zero (hν'.symm.trans hν)
  rcases eq_or_ne r 0 with rfl | hr0
  · simpa using mul_nonneg hν0 (sq_nonneg ‖y‖)
  obtain ⟨S, hS⟩ := hr.mem
  -- some finite-rank isometry `g` satisfies `e g S e ≠ 0`
  obtain ⟨g, hg, hgS⟩ : ∃ g : E ≃ₗᵢ[ℝ] E, (toOp g⁻¹ * e, e * toOp g) ∈ adjointPairs E ∧
      e * toOp (g * S) * e ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have key : ∀ a b, (a, b) ∈ adjointPairs E → e * a * toOp S * e = 0 := by
      rintro a b ⟨M, hM, h⟩
      induction h using pairsOn_induction with
      | gen g hg =>
        have hge : (toOp g⁻¹ * e, e * toOp g) ∈ adjointPairs E := by
          have := Submodule.add_mem _ (adjointPairs_mul (adjointPairs_swap
            (mem_adjointPairs ⟨M, hM, hg⟩)) he.selfAdjoint) he.selfAdjoint
          simpa [sub_mul, mul_sub] using this
        have h1 := hcon g hge
        have h2 := hcon 1 (by simpa using he.selfAdjoint)
        rw [map_mul] at h1
        rw [one_mul] at h2
        calc e * (toOp g - 1) * toOp S * e = e * (toOp g * toOp S) * e - e * toOp S * e := by
              noncomm_ring
          _ = 0 := by rw [h1, h2, sub_zero]
      | zero => simp
      | add _ _ _ _ _ _ h h' => simp [mul_add, add_mul, h, h']
      | smul c _ _ _ h => simp [h]
    refine hr0 ?_
    calc r = e * r * 1 * e := by rw [mul_one, hr.left, hr.right]
      _ = e * (r * toOp S⁻¹) * toOp S * e := by
          rw [← toOp_inv_mul S]; simp only [mul_assoc]
      _ = 0 := key _ _ hS
  set R := e * toOp (g * S) * e with hR
  set R' := e * toOp (g * S)⁻¹ * e with hR'
  have hRR : IsCornerPair e R R' := he.isCornerPair_isometry (g * S)
  obtain ⟨μ, hμ, hμ0, hμ1⟩ := he.exists_scalar hRR
  have hμpos : 0 < μ := lt_of_le_of_ne hμ0 fun h => hgS (hμ1 h.symm)
  have hμ' : R * R' = μ • e := he.mul_eq_smul_swap hRR hμ
  -- `r R'` lies in the corner `e 𝒜 e`, and `(r R') R = μ r`
  have hd : (r * R', R * r') ∈ adjointPairs E := by
    convert adjointPairs_mul hS (adjointPairs_mul (adjointPairs_conj S he.selfAdjoint) hg) using 2
    · calc r * R' = r * 1 * e * toOp S⁻¹ * toOp g⁻¹ * e := by
            rw [hR', mul_inv_rev, map_mul]; simp only [mul_assoc, mul_one]
        _ = _ := by rw [← toOp_inv_mul S]; simp only [mul_assoc]
    · calc R * r' = e * toOp g * toOp S * e * 1 * r' := by
            rw [hR, map_mul]; simp only [mul_assoc, one_mul]
        _ = _ := by rw [← toOp_inv_mul S]; simp only [mul_assoc]
  have hdd : R * r' * (r * R') = (ν' * μ) • e := by
    calc R * r' * (r * R') = R * (r' * r) * R' := by simp only [mul_assoc]
      _ = (ν' * μ) • e := by rw [hν, mul_smul_comm, hRR.right, smul_mul_assoc, hμ', smul_smul]
  have h3 := h₂ _ _ _ hd (by rw [← mul_assoc, hr.left]) (by rw [mul_assoc, hRR.right']) hdd (R y)
    (congrArg (fun a : E →L[ℝ] E => a y) hRR.left)
  have h4 : (r * R') (R y) = μ • r y := by
    have h5 : r * R' * R = μ • r := by rw [mul_assoc, hμ, mul_smul_comm, hr.right]
    exact congrArg (fun a : E →L[ℝ] E => a y) h5
  have h5 := h₁ (g * S) μ hμ y hy
  rw [h4, norm_smul, Real.norm_of_nonneg hμ0, mul_pow] at h3
  have h6 : μ ^ 2 * (C₂ * C₁ * ‖r y‖ ^ 2) ≤ μ ^ 2 * (ν' * ‖y‖ ^ 2) := by
    calc μ ^ 2 * (C₂ * C₁ * ‖r y‖ ^ 2) = C₁ * (C₂ * (μ ^ 2 * ‖r y‖ ^ 2)) := by ring
      _ ≤ C₁ * (ν' * μ * ‖R y‖ ^ 2) := mul_le_mul_of_nonneg_left h3 hC₁.le
      _ = ν' * μ * (C₁ * ‖R y‖ ^ 2) := by ring
      _ ≤ ν' * μ * (μ * ‖y‖ ^ 2) := mul_le_mul_of_nonneg_left h5 (mul_nonneg hν0 hμ0)
      _ = _ := by ring
  exact le_of_mul_le_mul_left h6 (by positivity)

end IsMinimalIdempotent

/-- A positive semidefinite form `β` which is definite on the range of `e` and for which the
compressions `e S e` and `e S⁻¹ e` are mutually adjoint, for every isometry `S` of `E`. -/
structure IsCornerForm (e : E →L[ℝ] E) (β : E →ₗ[ℝ] E →L[ℝ] ℝ) : Prop where
  symm : ∀ x y, β x y = β y x
  nonneg : ∀ x, 0 ≤ β x x
  pos : ∀ x, e x ≠ 0 → 0 < β x x
  adjoint : ∀ (S : E ≃ₗᵢ[ℝ] E) x y, β (S (e x)) y = β x (S⁻¹ (e y))

/-- The range of a minimal idempotent carries a form adapted to all isometries of `E`. -/
theorem IsMinimalIdempotent.exists_isCornerForm (he : IsMinimalIdempotent e) :
    ∃ β : E →ₗ[ℝ] E →L[ℝ] ℝ, IsCornerForm e β := by
  obtain ⟨C, hC, hbound⟩ := he.exists_uniform_bound
  have := finiteDimensional_range he.selfAdjoint
  let Y := LinearMap.range (e : E →ₗ[ℝ] E)
  have hY : ∀ y : Y, e y = y := by rintro ⟨_, x, rfl⟩; exact he.apply_apply x
  -- corner pairs act on `Y`
  have act : ∀ r r', IsCornerPair e r r' → ∃ v : Y →ₗ[ℝ] Y, ∀ y, ((v y : Y) : E) = r y :=
    fun r r' h => ⟨(r : E →ₗ[ℝ] E).restrict (p := Y) (q := Y) fun y _ =>
      ⟨r y, congrArg (fun a : E →L[ℝ] E => a y) h.left⟩, fun y => rfl⟩
  have hprod : ∀ {r r'}, r' * r = e → ∀ y : Y, r' (r y) = y := fun h y =>
    (congrArg (fun a : E →L[ℝ] E => a y) h).trans (hY y)
  let Γ : Set (Y →ₗ[ℝ] Y) :=
    {v | ∃ r r', IsCornerPair e r r' ∧ r' * r = e ∧ ∀ y, ((v y : Y) : E) = r y}
  obtain ⟨B, hs, hp, hi⟩ := exists_form_of_bounded_group Γ
    ⟨e, e, he.isCornerPair_self, he.idem, fun y => (hY y).symm⟩
    (by
      rintro u ⟨r, r', h, h1, hu⟩ v ⟨s, s', h', h1', hv⟩
      refine ⟨r * s, s' * r', h.mul h', ?_, fun y => ?_⟩
      · calc s' * r' * (r * s) = s' * (r' * r) * s := by simp only [mul_assoc]
          _ = e := by rw [h1, h'.right', h1']
      · rw [LinearMap.comp_apply, hu, hv]; rfl)
    (by
      rintro v ⟨r, r', h, h1, hv⟩
      obtain ⟨u, hu⟩ := act r' r h.swap
      have h2 : r * r' = e := by
        simpa using he.mul_eq_smul_swap h (ν := 1) (by rw [h1, one_smul])
      refine ⟨u, ⟨r', r, h.swap, h2, hu⟩, ?_, ?_⟩
      · ext y; rw [LinearMap.comp_apply, hv, hu, hprod h2, LinearMap.id_apply]
      · ext y; rw [LinearMap.comp_apply, hu, hv, hprod h1, LinearMap.id_apply])
    (C := (√C)⁻¹)
    (by
      rintro v ⟨r, r', h, h1, hv⟩ y
      have h2 := hbound r r' 1 h (by rw [h1, one_smul]) y (hY y)
      rw [one_mul] at h2
      have h3 : (√C * ‖r y‖) ^ 2 ≤ ‖(y : E)‖ ^ 2 := by rwa [mul_pow, Real.sq_sqrt hC.le]
      have h4 := le_of_sq_le_sq h3 (norm_nonneg _)
      rw [inv_mul_eq_div, le_div_iff₀' (Real.sqrt_pos.mpr hC)]
      change √C * ‖((v y : Y) : E)‖ ≤ ‖(y : E)‖
      rwa [hv])
  -- all corner pairs are adjoint for `B`
  have hadj : ∀ r r', IsCornerPair e r r' → ∀ v v' : Y →ₗ[ℝ] Y, (∀ y, ((v y : Y) : E) = r y) →
      (∀ y, ((v' y : Y) : E) = r' y) → ∀ y z, B (v y) z = B y (v' z) := by
    intro r r' h v v' hv hv' y z
    obtain ⟨ν, hν, hν0, hν1⟩ := he.exists_scalar h
    have hν' := he.mul_eq_smul_swap h hν
    rcases hν0.eq_or_lt with h0 | h0
    · have hr : r = 0 := hν1 h0.symm
      have hr' : r' = 0 := by
        obtain ⟨ν₂, hν₂, -, h2⟩ := he.exists_scalar h.swap
        refine h2 (smul_left_injective ℝ he.ne_zero ?_)
        change ν₂ • e = (0 : ℝ) • e
        rw [← hν₂, hν', h0]
      have h1 : v y = 0 := Subtype.ext (by rw [hv, hr]; rfl)
      have h2 : v' z = 0 := Subtype.ext (by rw [hv', hr']; rfl)
      rw [h1, h2, map_zero, map_zero, LinearMap.zero_apply]
    · set t := (√ν)⁻¹ with ht
      have ht0 : t ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr h0).ne'
      have htν : t * t * ν = 1 := by
        rw [ht, ← mul_inv, Real.mul_self_sqrt hν0, inv_mul_cancel₀ h0.ne']
      have h1 : (t • r') * (t • r) = e := by
        rw [smul_mul_smul_comm, hν, smul_smul, htν, one_smul]
      have h2 : (t • r) * (t • r') = e := by
        rw [smul_mul_smul_comm, hν', smul_smul, htν, one_smul]
      have h3 := hi (t • v) ⟨_, _, h.smul t, h1, fun y => by
        rw [LinearMap.smul_apply, Submodule.coe_smul, hv]; rfl⟩ y (t • v' z)
      have h4 : (t • v) (t • v' z) = z := Subtype.ext (by
        rw [LinearMap.smul_apply, Submodule.coe_smul, hv, Submodule.coe_smul, hv']
        exact hprod h2 z)
      rw [h4, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, map_smul] at h3
      exact smul_right_injective ℝ ht0 h3
  -- extend `B` to `E` along `e`
  let eY : E →L[ℝ] Y := (e : E →L[ℝ] E).codRestrict Y fun x => ⟨x, rfl⟩
  have heY : ∀ x, ((eY x : Y) : E) = e x := fun _ => rfl
  let β : E →ₗ[ℝ] E →L[ℝ] ℝ :=
    { toFun := fun x => (LinearMap.toContinuousLinearMap (B (eY x))).comp eY
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by ext; simp }
  have hβ : ∀ x y, β x y = B (eY x) (eY y) := fun _ _ => rfl
  refine ⟨β, fun x y => hs _ _, fun x => ?_, fun x hx => hp _ fun h => hx ?_, fun S x y => ?_⟩
  · rcases eq_or_ne (eY x) 0 with h | h
    · rw [hβ, h, map_zero]
    · exact (hp _ h).le
  · rw [← heY, h]; rfl
  · have h := he.isCornerPair_isometry S
    obtain ⟨v, hv⟩ := act _ _ h
    obtain ⟨v', hv'⟩ := act _ _ h.swap
    have h1 : eY (S (e x)) = v (eY x) := Subtype.ext (by
      rw [hv, heY, heY]
      change _ = e (S (e (e x)))
      rw [he.apply_apply])
    have h2 : eY (S⁻¹ (e y)) = v' (eY y) := Subtype.ext (by
      rw [hv', heY, heY]
      change _ = e (S⁻¹ (e (e y)))
      rw [he.apply_apply])
    rw [hβ, hβ, h1, h2]
    exact hadj _ _ h v v' hv hv' _ _

end TruthMines.Results.MazurRotationFiniteRankIsometry
