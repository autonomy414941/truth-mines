module

public import TruthMines.Results.RepeatedFrameMinimizers.Defs
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Integer Balancing and Zero-Defect Characterization

This module proves:
1. **Integer balancing** (`sum_sq_ge_balancedEnergyNat`, `sum_sq_eq_balancedEnergyNat_iff`):
   for `d > 0` and nonnegative counts `c : Fin d → ℕ` summing to `N`,
   `∑ j, (c j)² ≥ B(d, N)` via the exact identity
   `∑ j, (c j - k)(c j - k - 1) = ∑ j, (c j)² - B(d, N)`,
   with equality if and only if every `c j ∈ {N / d, N / d + 1}`.
2. **Collinearity characterization** (`sqOverlap_eq_one_iff`, `sqOverlap_eq_zero_iff`):
   unit vectors `x, y` satisfy `sqOverlap x y = 1` iff `y = α • x` for some unit scalar `α`,
   and `sqOverlap x y = 0` iff `⟪x, y⟫ = 0`.
3. **Zero-defect classification** (`zero_defect_energy_ge_balanced_and_eq_iff`):
   every unit configuration `X` with `overlapDefect X = 0` decomposes along at most `d` pairwise
   orthogonal lines, satisfies `F_p(X) ≥ B(d, N)` for every `p > 0`, and achieves equality if and
   only if `IsBalancedRepeatedBasis X`.
-/

open scoped BigOperators RealInnerProductSpace

@[expose] public section

namespace TruthMines.Results.RepeatedFrameMinimizers

/-! ### Integer balancing on `Fin d → ℕ` -/

lemma int_mul_sub_one_nonneg (n k : ℤ) : 0 ≤ (n - k) * (n - k - 1) := by
  rcases le_or_gt n k with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

lemma int_mul_sub_one_eq_zero_iff (n k : ℤ) :
    (n - k) * (n - k - 1) = 0 ↔ n = k ∨ n = k + 1 := by
  rw [mul_eq_zero]
  omega

lemma sum_int_balance_identity {d N : ℕ} (hd : 0 < d) (c : Fin d → ℕ)
    (hsum : ∑ j : Fin d, c j = N) :
    ∑ j : Fin d, ((c j : ℤ) - (N / d : ℕ)) * ((c j : ℤ) - (N / d : ℕ) - 1) =
      (∑ j : Fin d, ((c j : ℤ) ^ 2)) - (balancedEnergyNat d N : ℤ) := by
  have hrmod : N % d ≤ d := le_of_lt (Nat.mod_lt N hd)
  have hdiv : d * (N / d) + N % d = N := Nat.div_add_mod N d
  have hsumZ : ∑ j : Fin d, (c j : ℤ) = (N : ℤ) := by exact_mod_cast hsum
  unfold balancedEnergyNat
  generalize hk : N / d = k at hdiv ⊢
  generalize hr : N % d = r at hdiv hrmod ⊢
  have hdivZ : (d : ℤ) * (k : ℤ) + (r : ℤ) = (N : ℤ) := by exact_mod_cast hdiv
  have hexp : ∀ j : Fin d,
      ((c j : ℤ) - (k : ℤ)) * ((c j : ℤ) - (k : ℤ) - 1) =
      (c j : ℤ) ^ 2 - (2 * (k : ℤ) + 1) * (c j : ℤ) + (k : ℤ) * ((k : ℤ) + 1) := fun j ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsumZ]
  zify [hrmod]
  rw [← hdivZ]
  ring

/-- **Integer balancing inequality**: for `d > 0` and `∑ j : Fin d, c j = N`,
`balancedEnergyNat d N ≤ ∑ j, (c j)²`. -/
theorem sum_sq_ge_balancedEnergyNat {d N : ℕ} (hd : 0 < d) (c : Fin d → ℕ)
    (hsum : ∑ j : Fin d, c j = N) :
    balancedEnergyNat d N ≤ ∑ j : Fin d, (c j) ^ 2 := by
  have hnonneg :
      (0 : ℤ) ≤ ∑ j : Fin d, ((c j : ℤ) - (N / d : ℕ)) * ((c j : ℤ) - (N / d : ℕ) - 1) :=
    Finset.sum_nonneg fun j _ ↦ int_mul_sub_one_nonneg (c j : ℤ) (N / d : ℕ)
  rw [sum_int_balance_identity hd c hsum] at hnonneg
  have hle : (balancedEnergyNat d N : ℤ) ≤ ∑ j : Fin d, ((c j : ℤ) ^ 2) := by linarith
  exact_mod_cast hle

/-- **Integer balancing equality cases**: `∑ j, (c j)² = balancedEnergyNat d N` iff every
`c j ∈ {N / d, N / d + 1}`. -/
theorem sum_sq_eq_balancedEnergyNat_iff {d N : ℕ} (hd : 0 < d) (c : Fin d → ℕ)
    (hsum : ∑ j : Fin d, c j = N) :
    (∑ j : Fin d, (c j) ^ 2) = balancedEnergyNat d N ↔
      ∀ j : Fin d, c j = N / d ∨ c j = N / d + 1 := by
  have hiffZ : (∑ j : Fin d, (c j) ^ 2) = balancedEnergyNat d N ↔
      (∑ j : Fin d, ((c j : ℤ) ^ 2)) - (balancedEnergyNat d N : ℤ) = 0 := by
    constructor
    · intro h
      have hZ : (∑ j : Fin d, ((c j : ℤ) ^ 2)) = (balancedEnergyNat d N : ℤ) := by exact_mod_cast h
      omega
    · intro h
      have hZ : (∑ j : Fin d, ((c j : ℤ) ^ 2)) = (balancedEnergyNat d N : ℤ) := by omega
      exact_mod_cast hZ
  rw [hiffZ, ← sum_int_balance_identity hd c hsum]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ int_mul_sub_one_nonneg (c j : ℤ) (N / d : ℕ)]
  constructor
  · intro h j
    have hj := (int_mul_sub_one_eq_zero_iff (c j : ℤ) (N / d : ℕ)).mp (h j (Finset.mem_univ j))
    rcases hj with h1 | h2
    · exact Or.inl (by exact_mod_cast h1)
    · exact Or.inr (by exact_mod_cast h2)
  · intro h j _
    rw [int_mul_sub_one_eq_zero_iff]
    rcases h j with h1 | h2
    · exact Or.inl (by exact_mod_cast h1)
    · exact Or.inr (by exact_mod_cast h2)

/-! ### Orthogonal projection residual and collinearity of unit vectors -/

lemma norm_sub_proj_sq {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {x y : EuclideanSpace 𝕜 (Fin d)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖y - (@inner 𝕜 _ _ x y) • x‖ ^ 2 = 1 - sqOverlap x y := by
  rw [norm_sub_sq (𝕜 := 𝕜), norm_smul, hx, hy, mul_one, inner_smul_right]
  have hre : RCLike.re ((@inner 𝕜 _ _ x y) * (@inner 𝕜 _ _ y x)) = sqOverlap x y := by
    rw [← inner_conj_symm y x, mul_comm, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    rfl
  rw [hre]
  unfold sqOverlap
  ring

lemma sqOverlap_eq_one_iff {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {x y : EuclideanSpace 𝕜 (Fin d)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    sqOverlap x y = 1 ↔ ∃ α : 𝕜, ‖α‖ = 1 ∧ y = α • x := by
  constructor
  · intro h
    have hnorm0 : ‖y - (@inner 𝕜 _ _ x y) • x‖ ^ 2 = 0 := by
      rw [norm_sub_proj_sq hx hy, h, sub_self]
    have hsub0 : y - (@inner 𝕜 _ _ x y) • x = 0 := by
      rw [sq_eq_zero_iff, norm_eq_zero] at hnorm0
      exact hnorm0
    have hy_eq : y = (@inner 𝕜 _ _ x y) • x := sub_eq_zero.mp hsub0
    have hα : ‖@inner 𝕜 _ _ x y‖ = 1 := by
      unfold sqOverlap at h
      nlinarith [norm_nonneg (@inner 𝕜 _ _ x y)]
    exact ⟨@inner 𝕜 _ _ x y, hα, hy_eq⟩
  · rintro ⟨α, hα, rfl⟩
    unfold sqOverlap
    rw [inner_smul_right, norm_mul, hα, one_mul, inner_self_eq_norm_sq_to_K, norm_pow,
      RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg x), hx]
    norm_num

lemma sqOverlap_eq_zero_iff {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {x y : EuclideanSpace 𝕜 (Fin d)} :
    sqOverlap x y = 0 ↔ @inner 𝕜 _ _ x y = 0 := by
  unfold sqOverlap
  rw [sq_eq_zero_iff, norm_eq_zero]

lemma overlapDefect_eq_zero_iff {𝕜 : Type*} [RCLike 𝕜] {d N : ℕ}
    {X : Fin N → EuclideanSpace 𝕜 (Fin d)} (hX : IsUnitConfig X) :
    overlapDefect X = 0 ↔ ∀ i j : Fin N, sqOverlap (X i) (X j) = 0 ∨ sqOverlap (X i) (X j) = 1 := by
  unfold overlapDefect
  have hterm_nn : ∀ i j : Fin N, 0 ≤ sqOverlap (X i) (X j) * (1 - sqOverlap (X i) (X j)) :=
    fun i j ↦ mul_nonneg (sqOverlap_nonneg _ _) (sub_nonneg.mpr (sqOverlap_le_one (hX i) (hX j)))
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm_nn i j]
  constructor
  · intro h i j
    have hi := h i (Finset.mem_univ i)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hterm_nn i k] at hi
    have hij := hi j (Finset.mem_univ j)
    rw [mul_eq_zero, sub_eq_zero] at hij
    rcases hij with h0 | h1
    · exact Or.inl h0
    · exact Or.inr h1.symm
  · intro h i _
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases h i j with h0 | h1
    · rw [h0, zero_mul]
    · rw [h1, sub_self, mul_zero]

/-! ### Zero-defect classification -/

/-- If every pair in a unit configuration `X` has squared overlap `0` or `1` (i.e.
`overlapDefect X = 0`), then for every `p > 0`, `F_p(X) ≥ B(d, N)` and equality holds if and only
if `X` is a balanced repeated orthonormal basis. -/
theorem zero_defect_energy_ge_balanced_and_eq_iff {𝕜 : Type*} [RCLike 𝕜] {d N : ℕ} (hd : 0 < d)
    {p : ℝ} (hp : 0 < p) {X : Fin N → EuclideanSpace 𝕜 (Fin d)} (hX : IsUnitConfig X)
    (hM : overlapDefect X = 0) :
    balancedEnergy d N ≤ framePotential p X ∧
    (framePotential p X = balancedEnergy d N ↔ IsBalancedRepeatedBasis X) := by
  have h01 : ∀ i j : Fin N, sqOverlap (X i) (X j) = 0 ∨ sqOverlap (X i) (X j) = 1 :=
    (overlapDefect_eq_zero_iff hX).mp hM
  -- Collinearity is an equivalence relation on Fin N
  have hrefl : ∀ i : Fin N, sqOverlap (X i) (X i) = 1 := fun i ↦ sqOverlap_self (hX i)
  have hsymm : ∀ {i j : Fin N}, sqOverlap (X i) (X j) = 1 → sqOverlap (X j) (X i) = 1 :=
    fun h ↦ by rwa [sqOverlap_comm]
  have htrans : ∀ {i j k : Fin N},
      sqOverlap (X i) (X j) = 1 → sqOverlap (X j) (X k) = 1 → sqOverlap (X i) (X k) = 1 := by
    intro i j k hij hjk
    obtain ⟨α, hα, hXj⟩ := (sqOverlap_eq_one_iff (hX i) (hX j)).mp hij
    obtain ⟨β, hβ, hXk⟩ := (sqOverlap_eq_one_iff (hX j) (hX k)).mp hjk
    refine (sqOverlap_eq_one_iff (hX i) (hX k)).mpr ⟨β * α, ?_, ?_⟩
    · rw [norm_mul, hβ, hα, mul_one]
    · rw [hXk, hXj, smul_smul]
  -- Canonical minimum representative of each collinearity class
  let cls : Fin N → Finset (Fin N) := fun i ↦ Finset.univ.filter fun j : Fin N ↦ sqOverlap (X i) (X j) = 1
  have hcls_nonempty : ∀ i : Fin N, (cls i).Nonempty := fun i ↦
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hrefl i⟩⟩
  let rep : Fin N → Fin N := fun i ↦ (cls i).min' (hcls_nonempty i)
  have hrep_col : ∀ i : Fin N, sqOverlap (X i) (X (rep i)) = 1 := fun i ↦
    (Finset.mem_filter.mp (Finset.min'_mem (cls i) (hcls_nonempty i))).2
  have hrep_eq_iff : ∀ i j : Fin N, rep i = rep j ↔ sqOverlap (X i) (X j) = 1 := by
    intro i j
    constructor
    · intro h
      have hi := hrep_col i
      have hj := hrep_col j
      rw [← h] at hj
      exact htrans hi (hsymm hj)
    · intro hij
      have hcls_eq : cls i = cls j := by
        ext k
        simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hik ↦ htrans (hsymm hij) hik, fun hjk ↦ htrans hij hjk⟩
      dsimp only [rep]
      congr 1
  have hrep_idem : ∀ i : Fin N, rep (rep i) = rep i := fun i ↦
    (hrep_eq_iff (rep i) i).mpr (hsymm (hrep_col i))
  -- Image of distinct canonical representatives forms an orthonormal set in E
  let R : Finset (Fin N) := Finset.univ.image rep
  let v : Set (EuclideanSpace 𝕜 (Fin d)) := Set.image X (R : Set (Fin N))
  have hv_ortho : Orthonormal 𝕜 (Subtype.val : v → EuclideanSpace 𝕜 (Fin d)) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨a, _, rfl⟩⟩
      exact hX a
    · rintro ⟨_, ⟨a, haR, rfl⟩⟩ ⟨_, ⟨b, hbR, rfl⟩⟩ hne
      have hab_ne : a ≠ b := fun heq ↦ hne (Subtype.ext (congrArg X heq))
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp haR
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hbR
      have hnot1 : sqOverlap (X (rep i)) (X (rep j)) ≠ 1 := by
        intro h1
        have heq := (hrep_eq_iff (rep i) (rep j)).mpr h1
        rw [hrep_idem i, hrep_idem j] at heq
        exact hab_ne heq
      rcases h01 (rep i) (rep j) with h0 | h1
      · exact sqOverlap_eq_zero_iff.mp h0
      · exact absurd h1 hnot1
  -- Extend the orthonormal set v to an orthonormal basis of EuclideanSpace 𝕜 (Fin d)
  obtain ⟨u, b, hvu, hb_val⟩ := hv_ortho.exists_orthonormalBasis_extension
  have hcard_u : Fintype.card u = d := by
    have hfr := Module.finrank_eq_card_basis b.toBasis
    rw [finrank_euclideanSpace_fin] at hfr
    exact hfr.symm
  let eqv : u ≃ Fin d := Fintype.equivFinOfCardEq hcard_u
  let e : OrthonormalBasis (Fin d) 𝕜 (EuclideanSpace 𝕜 (Fin d)) := b.reindex eqv
  have hrep_mem_u : ∀ i : Fin N, X (rep i) ∈ u := fun i ↦
    hvu ⟨rep i, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩), rfl⟩
  let assign : Fin N → Fin d := fun i ↦ eqv ⟨X (rep i), hrep_mem_u i⟩
  have he_assign : ∀ i : Fin N, e (assign i) = X (rep i) := by
    intro i
    simp only [e, assign, OrthonormalBasis.reindex_apply, Equiv.symm_apply_apply, hb_val]
  have hphase_ex : ∀ i : Fin N, ∃ α : 𝕜, ‖α‖ = 1 ∧ X i = α • e (assign i) := by
    intro i
    rw [he_assign i]
    exact (sqOverlap_eq_one_iff (hX (rep i)) (hX i)).mp (hsymm (hrep_col i))
  let phase : Fin N → 𝕜 := fun i ↦ Classical.choose (hphase_ex i)
  have hphase_norm : ∀ i : Fin N, ‖phase i‖ = 1 := fun i ↦ (Classical.choose_spec (hphase_ex i)).1
  have hX_eq : ∀ i : Fin N, X i = phase i • e (assign i) := fun i ↦
    (Classical.choose_spec (hphase_ex i)).2
  -- Compute F_p(X) = ∑ c : Fin d, (m c)²
  let m : Fin d → ℕ := fun c ↦ (Finset.univ.filter fun i : Fin N ↦ assign i = c).card
  have hm_sum : ∑ c : Fin d, m c = N := by
    have := Finset.card_eq_sum_card_fiberwise
      (f := assign) (s := (Finset.univ : Finset (Fin N))) (t := (Finset.univ : Finset (Fin d)))
      (fun _ _ ↦ Finset.mem_univ _)
    simpa [m, Fintype.card_fin] using this.symm
  have hFp_eq : framePotential p X = ((∑ c : Fin d, (m c) ^ 2 : ℕ) : ℝ) := by
    have hterm : ∀ i j : Fin N,
        ‖@inner 𝕜 _ _ (X i) (X j)‖ ^ p = if assign i = assign j then (1 : ℝ) else 0 := by
      intro i j
      rw [hX_eq i, hX_eq j, inner_smul_left, inner_smul_right, norm_mul, norm_mul,
        RCLike.norm_conj, hphase_norm i, hphase_norm j, one_mul, one_mul]
      by_cases hij : assign i = assign j
      · rw [hij, orthonormal_iff_ite.mp e.orthonormal]
        simp [Real.one_rpow]
      · rw [orthonormal_iff_ite.mp e.orthonormal]
        simp [hij, Real.zero_rpow hp.ne']
    unfold framePotential
    simp_rw [hterm]
    have h1 : ∀ i : Fin N,
        (∑ j : Fin N, if assign i = assign j then (1 : ℝ) else 0) = (m (assign i) : ℝ) := by
      intro i
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      dsimp only [m]
      congr 1; ext j; simp [eq_comm]
    simp_rw [h1]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin N))) (t := (Finset.univ : Finset (Fin d)))
      (g := assign) (fun _ _ ↦ Finset.mem_univ _) (fun i ↦ (m (assign i) : ℝ))
    rw [← hfib]
    push_cast
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2])]
    rw [Finset.sum_const, nsmul_eq_mul]
    change ((m c : ℕ) : ℝ) * ((m c : ℕ) : ℝ) = ((m c : ℕ) : ℝ) ^ 2
    ring
  rw [hFp_eq]
  unfold balancedEnergy
  constructor
  · exact_mod_cast sum_sq_ge_balancedEnergyNat hd m hm_sum
  · constructor
    · intro heq
      have hnat : (∑ c : Fin d, (m c) ^ 2) = balancedEnergyNat d N := by exact_mod_cast heq
      have hbal := (sum_sq_eq_balancedEnergyNat_iff hd m hm_sum).mp hnat
      exact ⟨e, assign, phase, hphase_norm, hX_eq, hbal⟩
    · intro hbal
      rw [← hFp_eq]
      exact framePotential_of_isBalancedRepeatedBasis hd hp hbal

end TruthMines.Results.RepeatedFrameMinimizers
