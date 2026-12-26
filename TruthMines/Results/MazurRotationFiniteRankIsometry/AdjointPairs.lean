module

public import TruthMines.Results.MazurRotationFiniteRankIsometry.InvariantForm

/-!
# The adjoint algebra of the finite-rank isometries

Let `E` be a real normed space. A *finite-rank isometry* is a surjective linear isometry `g` with
`g - 1` of finite rank. The operators `g - 1` span an algebra of finite-rank operators, and
`g - 1 ↦ g⁻¹ - 1` behaves like an adjoint: on every finite-dimensional subspace containing the
ranges involved, Auerbach's invariant form realises it as a genuine adjoint.

For a subspace `M` let `pairsOn M` be the span of the pairs `(g - 1, g⁻¹ - 1)` with `(g - 1) E ⊆ M`,
and let `adjointPairs E` be the union of the `pairsOn M` over the finite-dimensional `M`. The main
outputs are the bound `norm_sq_apply_le`, uniqueness of adjoints (`eq_zero_of_zero_left`), and the
existence of a self-adjoint idempotent `e` for which every self-adjoint element of the corner
`e 𝒜 e` is a real multiple of `e` (`exists_minimalIdempotent`).
-/

@[expose] public section

open Module

namespace TruthMines.Results.MazurRotationFiniteRankIsometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A linear isometry of `E` onto itself, viewed as a bounded operator. -/
noncomputable def toOp : (E ≃ₗᵢ[ℝ] E) →* (E →L[ℝ] E) where
  toFun g := (g : E →L[ℝ] E)
  map_one' := by ext; simp
  map_mul' g h := by ext; simp

@[simp] theorem toOp_apply (g : E ≃ₗᵢ[ℝ] E) (x : E) : toOp g x = g x := rfl

theorem toOp_inv_mul (g : E ≃ₗᵢ[ℝ] E) : toOp g⁻¹ * toOp g = 1 := by
  rw [← map_mul, inv_mul_cancel, map_one]

theorem toOp_mul_inv (g : E ≃ₗᵢ[ℝ] E) : toOp g * toOp g⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

/-- `g` is a finite-rank isometry: `g - 1` takes values in a finite-dimensional subspace. -/
def IsFiniteRankIsometry (g : E ≃ₗᵢ[ℝ] E) : Prop :=
  ∃ M : Submodule ℝ E, FiniteDimensional ℝ M ∧ ∀ x, g x - x ∈ M

section PairsOn

/-- The span of the pairs `(g - 1, g⁻¹ - 1)` for the isometries `g` with `(g - 1) E ⊆ M`. -/
def pairsOn (M : Submodule ℝ E) : Submodule ℝ ((E →L[ℝ] E) × (E →L[ℝ] E)) :=
  Submodule.span ℝ {p | ∃ g : E ≃ₗᵢ[ℝ] E, (∀ x, g x - x ∈ M) ∧ p = (toOp g - 1, toOp g⁻¹ - 1)}

variable {M N : Submodule ℝ E}

theorem sub_mem_of_inv {g : E ≃ₗᵢ[ℝ] E} (hg : ∀ x, g x - x ∈ M) (x : E) : g⁻¹ x - x ∈ M := by
  have h := M.neg_mem (hg (g⁻¹ x))
  simpa using h

theorem mem_pairsOn {g : E ≃ₗᵢ[ℝ] E} (hg : ∀ x, g x - x ∈ M) :
    (toOp g - 1, toOp g⁻¹ - 1) ∈ pairsOn M :=
  Submodule.subset_span ⟨g, hg, rfl⟩

theorem pairsOn_mono (h : M ≤ N) : pairsOn M ≤ pairsOn N :=
  Submodule.span_mono fun _ ⟨g, hg, hp⟩ => ⟨g, fun x => h (hg x), hp⟩

/-- Induction on the pairs in `pairsOn M`. -/
@[elab_as_elim]
theorem pairsOn_induction {P : ∀ a b : E →L[ℝ] E, (a, b) ∈ pairsOn M → Prop}
    (gen : ∀ (g : E ≃ₗᵢ[ℝ] E) (hg : ∀ x, g x - x ∈ M), P _ _ (mem_pairsOn hg))
    (zero : P 0 0 (Submodule.zero_mem _))
    (add : ∀ a b a' b' h h', P a b h → P a' b' h' → P (a + a') (b + b') (Submodule.add_mem _ h h'))
    (smul : ∀ (c : ℝ) a b h, P a b h → P (c • a) (c • b) (Submodule.smul_mem _ c h))
    {a b : E →L[ℝ] E} (h : (a, b) ∈ pairsOn M) : P a b h := by
  suffices ∀ p (hp : p ∈ pairsOn M), P p.1 p.2 hp from this _ h
  intro p hp
  induction hp using Submodule.span_induction with
  | mem p hp => obtain ⟨g, hg, rfl⟩ := hp; exact gen g hg
  | zero => exact zero
  | add p q _ _ hp hq => exact add _ _ _ _ _ _ hp hq
  | smul c p _ hp => exact smul c _ _ _ hp

theorem pairsOn_swap {a b : E →L[ℝ] E} (h : (a, b) ∈ pairsOn M) : (b, a) ∈ pairsOn M := by
  induction h using pairsOn_induction with
  | gen g hg => simpa using mem_pairsOn (sub_mem_of_inv hg)
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ _ _ h h' => exact Submodule.add_mem _ h h'
  | smul c _ _ _ h => exact Submodule.smul_mem _ c h

theorem pairsOn_mul {a b a' b' : E →L[ℝ] E} (h : (a, b) ∈ pairsOn M) (h' : (a', b') ∈ pairsOn M) :
    (a * a', b' * b) ∈ pairsOn M := by
  induction h using pairsOn_induction with
  | gen g hg =>
    induction h' using pairsOn_induction with
    | gen k hk =>
      have hgk : ∀ x, (g * k) x - x ∈ M := fun x => by simpa using M.add_mem (hg (k x)) (hk x)
      convert Submodule.sub_mem _ (Submodule.sub_mem _ (mem_pairsOn hgk) (mem_pairsOn hg))
        (mem_pairsOn hk) using 1
      simp only [mul_inv_rev, map_mul, Prod.mk_sub_mk, Prod.mk.injEq]
      constructor <;> noncomm_ring
    | zero => convert (pairsOn M).zero_mem using 1; simp
    | add _ _ _ _ _ _ h h' => simpa [mul_add, add_mul] using Submodule.add_mem _ h h'
    | smul c _ _ _ h => simpa using Submodule.smul_mem _ c h
  | zero => convert (pairsOn M).zero_mem using 1; simp
  | add _ _ _ _ _ _ h h' => simpa [mul_add, add_mul] using Submodule.add_mem _ h h'
  | smul c _ _ _ h => simpa using Submodule.smul_mem _ c h

theorem pairsOn_conj (S : E ≃ₗᵢ[ℝ] E) {a b : E →L[ℝ] E} (h : (a, b) ∈ pairsOn M) :
    (toOp S * a * toOp S⁻¹, toOp S * b * toOp S⁻¹) ∈
      pairsOn (M.map (S.toLinearEquiv : E →ₗ[ℝ] E)) := by
  induction h using pairsOn_induction with
  | gen g hg =>
    have h : ∀ x, (S * g * S⁻¹) x - x ∈ M.map (S.toLinearEquiv : E →ₗ[ℝ] E) := fun x =>
      ⟨g (S⁻¹ x) - S⁻¹ x, hg _, by simp⟩
    convert mem_pairsOn h using 1
    simp only [mul_inv_rev, inv_inv, map_mul, mul_sub, sub_mul, mul_one, toOp_mul_inv, mul_assoc]
  | zero => convert Submodule.zero_mem _ using 1; simp
  | add _ _ _ _ _ _ h h' => simpa [mul_add, add_mul] using Submodule.add_mem _ h h'
  | smul c _ _ _ h => simpa using Submodule.smul_mem _ c h

theorem apply_mem_of_mem_pairsOn {a b : E →L[ℝ] E} (h : (a, b) ∈ pairsOn M) (x : E) : a x ∈ M := by
  induction h using pairsOn_induction with
  | gen g hg => simpa using hg x
  | zero => exact M.zero_mem
  | add _ _ _ _ _ _ h h' => exact M.add_mem h h'
  | smul c _ _ _ h => exact M.smul_mem c h

/-- For a form on `M` invariant under the isometries `g` with `(g - 1) E ⊆ M`, the pairs in
`pairsOn M` consist of mutually adjoint operators. -/
theorem adjoint_of_mem_pairsOn {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : ∀ g : E ≃ₗᵢ[ℝ] E, (∀ x, g x - x ∈ M) → ∀ x ∈ M, ∀ y ∈ M, B (g x) (g y) = B x y)
    {a b : E →L[ℝ] E} (h : (a, b) ∈ pairsOn M) {x y : E} (hx : x ∈ M) (hy : y ∈ M) :
    B (a x) y = B x (b y) := by
  induction h using pairsOn_induction with
  | gen g hg =>
    have hy' : g⁻¹ y ∈ M := by simpa using M.add_mem (sub_mem_of_inv hg y) hy
    have := hB g hg x hx _ hy'
    simp only [LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.apply_symm_apply] at this
    simp [this]
  | zero => simp
  | add _ _ _ _ _ _ h h' => simp [h, h']
  | smul c _ _ _ h => simp [h]

/-- **The basic bound.** If `(a, b) ∈ pairsOn M`, `y ∈ M` and `b (a y) = r y`, then `‖a y‖ ^ 2` is
at most `r ‖y‖ ^ 2` up to a constant which depends only on the dimension of `M`. -/
theorem norm_sq_apply_le [FiniteDimensional ℝ M] {a b : E →L[ℝ] E} (h : (a, b) ∈ pairsOn M) {y : E}
    (hy : y ∈ M) {r : ℝ} (hr : b (a y) = r • y) :
    auerbachConst (finrank ℝ M) * ‖a y‖ ^ 2 ≤ r * ‖y‖ ^ 2 := by
  obtain ⟨B, -, hb, hi⟩ := exists_form_on_subspace M
  have hc := auerbachConst_pos (finrank ℝ M)
  have hay := apply_mem_of_mem_pairsOn h y
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  have h1 : B (a y) (a y) = r * B y y := by
    rw [adjoint_of_mem_pairsOn hi h hy hay, hr, map_smul, smul_eq_mul]
  have h2 : 0 < B y y := lt_of_lt_of_le
    (mul_pos hc (pow_pos (norm_pos_iff.mpr hy0) 2)) (hb y hy).1
  have h3 : 0 ≤ r * B y y := h1 ▸ le_trans (by positivity) (hb _ hay).1
  calc _ ≤ B (a y) (a y) := (hb _ hay).1
    _ = r * B y y := h1
    _ ≤ r * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_left (hb y hy).2 (nonneg_of_mul_nonneg_left h3 h2)

end PairsOn

/-- The adjoint pairs: the union of the `pairsOn M` over all finite-dimensional `M`, that is, the
real span of the pairs `(g - 1, g⁻¹ - 1)` for the finite-rank isometries `g`. -/
def adjointPairs (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Submodule ℝ ((E →L[ℝ] E) × (E →L[ℝ] E)) where
  carrier := {p | ∃ M : Submodule ℝ E, FiniteDimensional ℝ M ∧ p ∈ pairsOn M}
  add_mem' := by
    rintro p q ⟨M, hM, hp⟩ ⟨N, hN, hq⟩
    exact ⟨M ⊔ N, inferInstance, Submodule.add_mem _ (pairsOn_mono le_sup_left hp)
      (pairsOn_mono le_sup_right hq)⟩
  zero_mem' := ⟨⊥, inferInstance, Submodule.zero_mem _⟩
  smul_mem' := by
    rintro c p ⟨M, hM, hp⟩
    exact ⟨M, hM, Submodule.smul_mem _ c hp⟩

theorem mem_adjointPairs {g : E ≃ₗᵢ[ℝ] E} (hg : IsFiniteRankIsometry g) :
    (toOp g - 1, toOp g⁻¹ - 1) ∈ adjointPairs E :=
  let ⟨M, hM, h⟩ := hg
  ⟨M, hM, mem_pairsOn h⟩

theorem adjointPairs_swap {a b : E →L[ℝ] E} (h : (a, b) ∈ adjointPairs E) :
    (b, a) ∈ adjointPairs E :=
  let ⟨M, hM, h⟩ := h
  ⟨M, hM, pairsOn_swap h⟩

theorem adjointPairs_mul {a b a' b' : E →L[ℝ] E} (h : (a, b) ∈ adjointPairs E)
    (h' : (a', b') ∈ adjointPairs E) : (a * a', b' * b) ∈ adjointPairs E :=
  let ⟨M, _, h⟩ := h
  let ⟨N, _, h'⟩ := h'
  ⟨M ⊔ N, inferInstance, pairsOn_mul (pairsOn_mono le_sup_left h) (pairsOn_mono le_sup_right h')⟩

theorem adjointPairs_conj (S : E ≃ₗᵢ[ℝ] E) {a b : E →L[ℝ] E} (h : (a, b) ∈ adjointPairs E) :
    (toOp S * a * toOp S⁻¹, toOp S * b * toOp S⁻¹) ∈ adjointPairs E :=
  let ⟨_, _, h⟩ := h
  ⟨_, inferInstance, pairsOn_conj S h⟩

/-- A finite-dimensional space of adjoint pairs lies in a single `pairsOn M`. -/
theorem exists_le_pairsOn {D : Submodule ℝ ((E →L[ℝ] E) × (E →L[ℝ] E))} (hfg : D.FG)
    (hD : D ≤ adjointPairs E) :
    ∃ M : Submodule ℝ E, FiniteDimensional ℝ M ∧ D ≤ pairsOn M := by
  classical
  obtain ⟨s, rfl⟩ := hfg
  suffices ∃ M : Submodule ℝ E, FiniteDimensional ℝ M ∧ ∀ p ∈ s, p ∈ pairsOn M from
    let ⟨M, hM, h⟩ := this
    ⟨M, hM, Submodule.span_le.mpr h⟩
  replace hD : ∀ p ∈ s, p ∈ adjointPairs E := fun p hp => hD (Submodule.subset_span hp)
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥, inferInstance, by simp⟩
  | insert p s _ ih =>
    obtain ⟨M, hM, h⟩ := ih fun q hq => hD q (Finset.mem_insert_of_mem hq)
    obtain ⟨N, hN, hp⟩ := hD p (Finset.mem_insert_self p s)
    refine ⟨M ⊔ N, inferInstance, fun q hq => ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact pairsOn_mono le_sup_right hp
    · exact pairsOn_mono le_sup_left (h q hq)

/-- If `(a, b)` is an adjoint pair, `y ≠ 0` and `b (a y) = r y`, then `r ≥ 0`, and `r = 0` only if
`a y = 0`. -/
theorem nonneg_of_apply_apply {a b : E →L[ℝ] E} (h : (a, b) ∈ adjointPairs E) {y : E} {r : ℝ}
    (hy : y ≠ 0) (hr : b (a y) = r • y) : 0 ≤ r ∧ (r = 0 → a y = 0) := by
  obtain ⟨M, hM, h⟩ := h
  let N : Submodule ℝ E := Submodule.span ℝ {y} ⊔ M
  have h1 := norm_sq_apply_le (pairsOn_mono (le_sup_right : M ≤ N) h)
    (Submodule.mem_sup_left (Submodule.mem_span_singleton_self y)) hr
  have hc := auerbachConst_pos (finrank ℝ N)
  have h2 : 0 < ‖y‖ ^ 2 := pow_pos (norm_pos_iff.mpr hy) 2
  refine ⟨nonneg_of_mul_nonneg_left (le_trans (by positivity) h1) h2, ?_⟩
  rintro rfl
  rw [zero_mul] at h1
  have h3 : ‖a y‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h1 hc
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h3 (sq_nonneg _)))

/-- `a* a = 0` implies `a = 0`. -/
theorem eq_zero_of_mul_eq_zero {a b : E →L[ℝ] E} (h : (a, b) ∈ adjointPairs E)
    (hba : b * a = 0) : a = 0 := by
  ext y
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · have h1 : b (a y) = (0 : ℝ) • y := by
      change (b * a) y = _
      rw [hba, zero_smul]
      rfl
    exact (nonneg_of_apply_apply h hy h1).2 rfl

/-- The adjoint of `0` is `0`; hence adjoints are unique. -/
theorem eq_zero_of_zero_left {b : E →L[ℝ] E} (h : (0, b) ∈ adjointPairs E) : b = 0 :=
  eq_zero_of_mul_eq_zero (adjointPairs_swap h) (zero_mul b)

/-- A self-adjoint operator preserving a nonzero finite-dimensional subspace has a real eigenvector
in it. -/
theorem exists_eigenvector_mem {a : E →L[ℝ] E} (h : (a, a) ∈ adjointPairs E)
    (Y : Submodule ℝ E) [FiniteDimensional ℝ Y] (hY : Y ≠ ⊥) (haY : ∀ y ∈ Y, a y ∈ Y) :
    ∃ r : ℝ, ∃ v ∈ Y, v ≠ 0 ∧ a v = r • v := by
  obtain ⟨M, hM, h⟩ := h
  obtain ⟨B, hs, hb, hi⟩ := exists_form_on_subspace (Y ⊔ M)
  have hY' : ∀ y : Y, (y : E) ∈ Y ⊔ M := fun y => Submodule.mem_sup_left y.2
  have hc := auerbachConst_pos (finrank ℝ (Y ⊔ M : Submodule ℝ E))
  have _ : Nontrivial Y := Submodule.nontrivial_iff_ne_bot.mpr hY
  obtain ⟨r, v, hv, hrv⟩ := exists_eigenvector_of_symm (V := Y)
    (B.compl₁₂ Y.subtype Y.subtype) (fun x y => hs _ _)
    (fun x hx => lt_of_lt_of_le
      (mul_pos hc (pow_pos (norm_pos_iff.mpr fun h0 => hx (Subtype.ext h0)) 2)) (hb _ (hY' x)).1)
    ((a : E →ₗ[ℝ] E).restrict haY) (fun x y => adjoint_of_mem_pairsOn hi
      (pairsOn_mono le_sup_right h) (hY' x) (hY' y))
  exact ⟨r, v, v.2, fun h0 => hv (Subtype.ext h0), congrArg Subtype.val hrv⟩

theorem finiteDimensional_range {a b : E →L[ℝ] E} (h : (a, b) ∈ adjointPairs E) :
    FiniteDimensional ℝ (LinearMap.range (a : E →ₗ[ℝ] E)) := by
  obtain ⟨M, hM, h⟩ := h
  refine Submodule.finiteDimensional_of_le (S₂ := M) ?_
  rintro _ ⟨x, rfl⟩
  exact apply_mem_of_mem_pairsOn h x

/-- Composition with an operator that kills a nonzero vector of the range lowers the rank. -/
theorem finrank_range_mul_lt {c d : E →L[ℝ] E}
    [FiniteDimensional ℝ (LinearMap.range (c : E →ₗ[ℝ] E))]
    {v : E} (hv : v ∈ LinearMap.range (c : E →ₗ[ℝ] E)) (hv0 : v ≠ 0) (hdv : d v = 0) :
    finrank ℝ (LinearMap.range ((d * c : E →L[ℝ] E) : E →ₗ[ℝ] E)) <
      finrank ℝ (LinearMap.range (c : E →ₗ[ℝ] E)) := by
  set V := LinearMap.range (c : E →ₗ[ℝ] E)
  let D : V →ₗ[ℝ] E := (d : E →ₗ[ℝ] E).domRestrict V
  have h1 : LinearMap.range ((d * c : E →L[ℝ] E) : E →ₗ[ℝ] E) = LinearMap.range D := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨⟨c x, x, rfl⟩, rfl⟩
    · rintro ⟨⟨_, x, rfl⟩, rfl⟩
      exact ⟨x, rfl⟩
  have h2 : 0 < finrank ℝ (LinearMap.ker D) := by
    rw [Module.finrank_pos_iff]
    exact ⟨⟨⟨v, hv⟩, hdv⟩, 0, fun h0 =>
      hv0 (congrArg (fun z : LinearMap.ker D => ((z : V) : E)) h0)⟩
  have h3 := D.finrank_range_add_finrank_ker
  rw [h1]
  omega

/-- A nonzero self-adjoint idempotent `e` such that every self-adjoint element of the corner
`e 𝒜 e` is a real multiple of `e`. -/
structure IsMinimalIdempotent (e : E →L[ℝ] E) : Prop where
  selfAdjoint : (e, e) ∈ adjointPairs E
  idem : e * e = e
  ne_zero : e ≠ 0
  scalar : ∀ d, (d, d) ∈ adjointPairs E → e * d * e = d → ∃ r : ℝ, d = r • e

/-- A nontrivial finite-rank isometry produces a minimal idempotent. -/
theorem exists_minimalIdempotent {T : E ≃ₗᵢ[ℝ] E} (hT : T ≠ 1) (hfin : IsFiniteRankIsometry T) :
    ∃ e : E →L[ℝ] E, IsMinimalIdempotent e := by
  classical
  let rk : (E →L[ℝ] E) → ℕ := fun a => finrank ℝ (LinearMap.range (a : E →ₗ[ℝ] E))
  let P : ℕ → Prop := fun n => ∃ a b, (a, b) ∈ adjointPairs E ∧ a ≠ 0 ∧ rk a = n
  have hP : ∃ n, P n := by
    refine ⟨_, toOp T - 1, toOp T⁻¹ - 1, mem_adjointPairs hfin, fun h => hT ?_, rfl⟩
    ext x
    simpa [sub_eq_zero] using congrArg (fun a : E →L[ℝ] E => a x) h
  obtain ⟨a, b, hab, ha0, hrk⟩ := Nat.find_spec hP
  have hmin : ∀ a' b', (a', b') ∈ adjointPairs E → rk a' < rk a → a' = 0 := by
    intro a' b' h' hlt
    by_contra h0
    exact Nat.find_min hP (hrk ▸ hlt) ⟨a', b', h', h0, rfl⟩
  -- `c = b a` is self-adjoint, nonzero and of minimal rank.
  set c := b * a with hc
  have hcc : (c, c) ∈ adjointPairs E := adjointPairs_mul (adjointPairs_swap hab) hab
  have hc0 : c ≠ 0 := fun h => ha0 (eq_zero_of_mul_eq_zero hab h)
  have := finiteDimensional_range hab
  have := finiteDimensional_range hcc
  have hrc : rk c ≤ rk a := by
    have h1 : LinearMap.range (c : E →ₗ[ℝ] E) =
        (LinearMap.range (a : E →ₗ[ℝ] E)).map (b : E →ₗ[ℝ] E) := by
      rw [← LinearMap.range_comp]; rfl
    change finrank ℝ (LinearMap.range (c : E →ₗ[ℝ] E)) ≤ _
    rw [h1]
    exact Submodule.finrank_map_le _ _
  have hrange : LinearMap.range (c : E →ₗ[ℝ] E) ≠ ⊥ := fun h => hc0 (by
    ext x
    have : c x ∈ LinearMap.range (c : E →ₗ[ℝ] E) := ⟨x, rfl⟩
    rw [h, Submodule.mem_bot] at this
    simpa using this)
  obtain ⟨r, v, hv, hv0, hrv⟩ := exists_eigenvector_mem hcc _ hrange fun y _ => ⟨y, rfl⟩
  -- the eigenvalue is nonzero
  have hr0 : r ≠ 0 := by
    rintro rfl
    obtain ⟨w, rfl⟩ := hv
    have hw : w ≠ 0 := by rintro rfl; simp at hv0
    refine hv0 ?_
    have h1 : c (c w) = (0 : ℝ) • w := by simpa using hrv
    exact (nonneg_of_apply_apply hcc hw h1).2 rfl
  -- hence `c² = r c`
  have hcr : c * c = r • c := by
    have h1 : ((c - r • 1) * c, (c - r • 1) * c) ∈ adjointPairs E := by
      have := Submodule.sub_mem _ (adjointPairs_mul hcc hcc) (Submodule.smul_mem _ r hcc)
      simpa [sub_mul] using this
    have h2 : (c - r • 1) * c = 0 := by
      refine hmin _ _ h1 (lt_of_lt_of_le ?_ hrc)
      exact finrank_range_mul_lt hv hv0 (by simp [hrv])
    simpa [sub_mul, sub_eq_zero] using h2
  have hidem : (r⁻¹ • c) * (r⁻¹ • c) = r⁻¹ • c := by
    rw [smul_mul_smul_comm, hcr, smul_smul, mul_assoc, inv_mul_cancel₀ hr0, mul_one]
  have hee : (r⁻¹ • c, r⁻¹ • c) ∈ adjointPairs E := Submodule.smul_mem _ r⁻¹ hcc
  have he0 : r⁻¹ • c ≠ 0 := smul_ne_zero (inv_ne_zero hr0) hc0
  refine ⟨r⁻¹ • c, hee, hidem, he0, ?_⟩
  set e := r⁻¹ • c with he
  have hre : rk e ≤ rk a := by
    refine le_trans (Submodule.finrank_mono ?_) hrc
    rintro _ ⟨x, rfl⟩
    exact ⟨r⁻¹ • x, by simp [he]⟩
  have := finiteDimensional_range hee
  have hrange' : LinearMap.range (e : E →ₗ[ℝ] E) ≠ ⊥ := fun h => he0 (by
    ext x
    have : e x ∈ LinearMap.range (e : E →ₗ[ℝ] E) := ⟨x, rfl⟩
    rw [h, Submodule.mem_bot] at this
    simpa using this)
  intro d hd hede
  have hed : e * d = d := by
    rw [← hede, ← mul_assoc, ← mul_assoc, hidem]
  have hde : d * e = d := by
    rw [← hede, mul_assoc, hidem]
  obtain ⟨s, u, hu, hu0, hsu⟩ := exists_eigenvector_mem hd _ hrange' fun y _ =>
    ⟨d y, by change (e * d) y = d y; rw [hed]⟩
  refine ⟨s, ?_⟩
  have h1 : ((d - s • 1) * e, (d - s • 1) * e) ∈ adjointPairs E := by
    have := Submodule.sub_mem _ hd (Submodule.smul_mem _ s hee)
    simpa [sub_mul, hde] using this
  have h2 : (d - s • 1) * e = 0 := by
    refine hmin _ _ h1 (lt_of_lt_of_le ?_ hre)
    exact finrank_range_mul_lt hu hu0 (by simp [hsu])
  simpa [sub_mul, hde, sub_eq_zero] using h2

end TruthMines.Results.MazurRotationFiniteRankIsometry
