import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TruthMines.SeibergWittenTypeBarrier.CharacterBound

/-!
# The 10/8 slope is the limit of the K-theoretic degree for all Seiberg-Witten type theories

A Seiberg-Witten type theory on a spin four-manifold with `σ = -16 p`, `b⁺ = q` has linear part
`U ^ p → (𝔤 ⊗ ℝ) ^ q`. A constant symmetry `c` of finite order without fixed vector on `𝔤` gives,
for even `q`, Furuta's equation `det (1 - c | 𝔤_ℂ) ^ (q / 2) = α * det (1 - c | U) ^ p` with an
algebraic integer `α`. We prove that this equation is always solvable once `q ≥ 2 p`: whatever the
gauge group and the matter, it never gives more than `b⁺ ≥ 2 p`, that is `b₂ ≥ (10/8) |σ|`.

The files prove statements of linear algebra. The link with four-manifolds in this paragraph is
the standard motivation and is not formalized.
-/

namespace TruthMines.SeibergWittenTypeBarrier

open Module Polynomial

/-- The ring of algebraic integers. -/
abbrev AlgInt : Type := integralClosure ℤ ℂ

section Determinant

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem finrank_eigenspace_eq_rootMultiplicity (f : End ℂ V) {n : ℕ} (hn : n ≠ 0)
    (hf : f ^ n = 1) (μ : ℂ) :
    finrank ℂ (f.eigenspace μ) = f.charpoly.rootMultiplicity μ := by
  have hss : f.IsSemisimple := by
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := X ^ n - C 1) ?_ (by simp [hf])
    exact (separable_X_pow_sub_C (1 : ℂ) (by exact_mod_cast hn) one_ne_zero).squarefree
  rw [← hss.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace]
  exact LinearMap.finrank_maxGenEigenspace_eq f μ

theorem det_one_sub_eq_eval (f : End ℂ V) : LinearMap.det (1 - f) = f.charpoly.eval 1 := by
  classical
  let b := finBasis ℂ V
  rw [← LinearMap.charpoly_toMatrix f b, Matrix.eval_charpoly, ← LinearMap.det_toMatrix b]
  simp [LinearMap.toMatrix_one]

theorem pow_eq_one_of_mem_roots (f : End ℂ V) {n : ℕ} (hf : f ^ n = 1) {μ : ℂ}
    (hμ : μ ∈ f.charpoly.roots) : μ ^ n = 1 := by
  have hev : f.HasEigenvalue μ :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly f μ).mpr (isRoot_of_mem_roots hμ)
  obtain ⟨v, hv⟩ := hev.exists_hasEigenvector
  have h := hv.pow_apply n
  rw [hf, Module.End.one_apply] at h
  have : (μ ^ n - 1) • v = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hv.2)

theorem det_one_sub (f : End ℂ V) {n : ℕ} (hn : n ≠ 0) (hf : f ^ n = 1) :
    LinearMap.det (1 - f) =
      ((∏ μ ∈ nthRootsFinset n (1 : AlgInt), (1 - μ) ^ finrank ℂ (f.eigenspace (μ : ℂ)) :
        AlgInt) : ℂ) := by
  classical
  have h1 : LinearMap.det (1 - f) =
      ∏ μ ∈ nthRootsFinset n (1 : ℂ), (1 - μ) ^ finrank ℂ (f.eigenspace μ) := by
    rw [det_one_sub_eq_eval,
      (IsAlgClosed.splits f.charpoly).eval_eq_prod_roots_of_monic f.charpoly_monic,
      Finset.prod_multiset_map_count]
    refine (Finset.prod_subset ?_ ?_).trans (Finset.prod_congr rfl fun μ _ => ?_)
    · intro μ hμ
      exact (mem_nthRootsFinset (Nat.pos_of_ne_zero hn) 1).mpr
        (pow_eq_one_of_mem_roots f hf (Multiset.mem_toFinset.mp hμ))
    · intro μ _ hμ
      rw [Multiset.count_eq_zero_of_notMem (fun h => hμ (Multiset.mem_toFinset.mpr h)), pow_zero]
    · rw [count_roots, finrank_eigenspace_eq_rootMultiplicity f hn hf]
  rw [h1]
  have h2 : ((∏ μ ∈ nthRootsFinset n (1 : AlgInt), (1 - μ) ^ finrank ℂ (f.eigenspace (μ : ℂ)) :
      AlgInt) : ℂ) =
      ∏ μ ∈ nthRootsFinset n (1 : AlgInt), (1 - (μ : ℂ)) ^ finrank ℂ (f.eigenspace (μ : ℂ)) := by
    push_cast
    rfl
  rw [h2]
  have hpos := Nat.pos_of_ne_zero hn
  symm
  refine Finset.prod_bij (fun μ _ => (μ : ℂ)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro μ hμ
    rw [mem_nthRootsFinset hpos] at hμ ⊢
    exact_mod_cast congrArg (Subtype.val) hμ
  · intro a _ b _ h
    exact Subtype.ext h
  · intro μ hμ
    rw [mem_nthRootsFinset hpos] at hμ
    have hint : IsIntegral ℤ μ := IsIntegral.of_pow hpos (by rw [hμ]; exact isIntegral_one)
    refine ⟨⟨μ, hint⟩, (mem_nthRootsFinset hpos 1).mpr (Subtype.ext ?_), rfl⟩
    simpa using hμ

end Determinant

/-- The factors `1 - μ` over the square roots `μ` of `ν` divide `1 - ν`. -/
theorem prod_sqrt_dvd (R : Finset AlgInt) (h0 : (0 : AlgInt) ∉ R) (ν : AlgInt) :
    ∏ μ ∈ R with μ ^ 2 = ν, (1 - μ) ∣ 1 - ν := by
  classical
  rcases (R.filter fun μ => μ ^ 2 = ν).eq_empty_or_nonempty with h | ⟨a, ha⟩
  · rw [h, Finset.prod_empty]; exact one_dvd _
  · obtain ⟨haR, rfl⟩ := Finset.mem_filter.mp ha
    have ha0 : a ≠ 0 := fun h => h0 (h ▸ haR)
    have hne : a ≠ -a := fun h => ha0 (self_eq_neg.mp h)
    have hsub : (R.filter fun μ => μ ^ 2 = a ^ 2) ⊆ {a, -a} := by
      intro μ hμ
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (Finset.mem_filter.mp hμ).2 with h | h <;> simp [h]
    refine (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans ?_
    rw [Finset.prod_pair hne]
    exact ⟨1, by ring⟩

theorem prod_dvd_prod_of_le {n : ℕ} (hn : 0 < n) (m d : AlgInt → ℕ)
    (h : ∀ μ ∈ nthRootsFinset n (1 : AlgInt), m μ ≤ d (μ ^ 2)) :
    ∏ μ ∈ nthRootsFinset n (1 : AlgInt), (1 - μ) ^ m μ ∣
      ∏ ν ∈ nthRootsFinset n (1 : AlgInt), (1 - ν) ^ d ν := by
  classical
  set R := nthRootsFinset n (1 : AlgInt)
  have h0 : (0 : AlgInt) ∉ R := by
    rw [mem_nthRootsFinset hn, zero_pow hn.ne']; exact zero_ne_one
  have hmap : ∀ μ ∈ R, μ ^ 2 ∈ R := by
    intro μ hμ
    rw [mem_nthRootsFinset hn] at hμ ⊢
    rw [← pow_mul, mul_comm, pow_mul, hμ, one_pow]
  refine (Finset.prod_dvd_prod_of_dvd _ _ fun μ hμ => pow_dvd_pow (1 - μ) (h μ hμ)).trans ?_
  rw [← Finset.prod_fiberwise_of_maps_to hmap]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun ν _ => ?_
  have : ∏ μ ∈ R with μ ^ 2 = ν, (1 - μ) ^ d (μ ^ 2) = (∏ μ ∈ R with μ ^ 2 = ν, (1 - μ)) ^ d ν := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun μ hμ => by rw [(Finset.mem_filter.mp hμ).2]
  rw [this]
  exact pow_dvd_pow_of_dvd (prod_sqrt_dvd R h0 ν) _

variable {Γ U 𝔤 : Type*} [Group Γ] [Finite Γ] [AddCommGroup U] [Module ℂ U] [AddCommGroup 𝔤]
  [Module ℂ 𝔤] [FiniteDimensional ℂ U] [FiniteDimensional ℂ 𝔤]
  {RU : Representation ℂ Γ U} {Rg : Representation ℂ Γ 𝔤}

/-- The character bound for one generator `c`: `dim U_μ ≤ dim 𝔤_{μ⁻²}`. -/
theorem finrank_eigenspace_le (D : MatterData RU Rg) (c : Γ) (hc : ∀ x, x ∈ Subgroup.zpowers c)
    (hfix : ∀ X, Rg c X = X → X = 0) (μ : ℂ) (hμ : μ ^ orderOf c = 1) :
    finrank ℂ (End.eigenspace (RU c) μ) ≤ finrank ℂ (End.eigenspace (Rg c⁻¹) (μ ^ 2)) := by
  have := Fintype.ofFinite Γ
  have hn : orderOf c ≠ 0 := (orderOf_pos c).ne'
  have hμ0 : μ ≠ 0 := by rintro rfl; rw [zero_pow hn] at hμ; exact zero_ne_one hμ
  have hord : orderOf (Units.mk0 μ hμ0) ∣ orderOf c :=
    orderOf_dvd_of_pow_eq_one (Units.ext (by simpa using hμ))
  let η : Γ →* ℂˣ := monoidHomOfForallMemZpowers hc hord
  have hηc : η c = Units.mk0 μ hμ0 := monoidHomOfForallMemZpowers_apply_gen hc hord
  have hle := finrank_charSpace_le D (fun X hX => hfix X (hX c)) η
  refine (Submodule.finrank_mono ?_).trans (hle.trans (Submodule.finrank_mono ?_))
  · intro v hv a
    rw [End.mem_eigenspace_iff] at hv
    obtain ⟨k, rfl⟩ := (mem_powers_iff_mem_zpowers.mpr (hc a) : a ∈ Submonoid.powers c)
    change RU (c ^ k) v = ((η (c ^ k) : ℂˣ) : ℂ) • v
    rw [map_pow, map_pow, hηc, Units.val_pow_eq_pow_val, Units.val_mk0]
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Module.End.mul_apply, hv, map_smul, ih, smul_smul, pow_succ']
  · intro X hX
    have hX : Rg c X = ((((η ^ 2) c)⁻¹ : ℂˣ) : ℂ) • X := hX c
    rw [MonoidHom.pow_apply, hηc] at hX
    rw [End.mem_eigenspace_iff]
    have h1 : Rg c⁻¹ (Rg c X) = X := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    rw [hX, map_smul] at h1
    have h2 : (μ ^ 2) • X = (μ ^ 2) • ((((Units.mk0 μ hμ0) ^ 2)⁻¹ : ℂˣ) : ℂ) • Rg c⁻¹ X := by
      rw [h1]
    rw [h2, smul_smul]
    simp [hμ0]

theorem isIntegral_det_one_sub (c : Γ) : IsIntegral ℤ (LinearMap.det (1 - Rg c)) := by
  have hpow : (Rg c) ^ orderOf c = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
  rw [det_one_sub (Rg c) (orderOf_pos c).ne' hpow]
  exact Subtype.property _

/-- `det (1 - c | U)` divides `det (1 - c | 𝔤)` in the algebraic integers. -/
theorem det_matter_dvd_det_gauge (D : MatterData RU Rg) (c : Γ)
    (hc : ∀ x, x ∈ Subgroup.zpowers c) (hfix : ∀ X, Rg c X = X → X = 0) :
    ∃ z : ℂ, IsIntegral ℤ z ∧ LinearMap.det (1 - Rg c) = z * LinearMap.det (1 - RU c) := by
  have hpos := orderOf_pos c
  have hU : (RU c) ^ orderOf c = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
  have hg : (Rg c⁻¹) ^ orderOf c = 1 := by
    rw [← map_pow, inv_pow, pow_orderOf_eq_one, inv_one, map_one]
  have hg' : (Rg c) ^ orderOf c = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
  obtain ⟨w, hw⟩ := prod_dvd_prod_of_le hpos
    (fun μ => finrank ℂ (End.eigenspace (RU c) (μ : ℂ)))
    (fun ν => finrank ℂ (End.eigenspace (Rg c⁻¹) (ν : ℂ))) (by
      intro μ hμ
      rw [mem_nthRootsFinset hpos] at hμ
      have hμ' : (μ : ℂ) ^ orderOf c = 1 := by exact_mod_cast congrArg Subtype.val hμ
      simpa using finrank_eigenspace_le D c hc hfix (μ : ℂ) hμ')
  have hdet : LinearMap.det (1 - Rg c⁻¹) = (w : ℂ) * LinearMap.det (1 - RU c) := by
    rw [det_one_sub _ hpos.ne' hU, det_one_sub _ hpos.ne' hg, hw, mul_comm]
    push_cast
    rfl
  have hfac : (1 - Rg c : End ℂ 𝔤) = -(Rg c) * (1 - Rg c⁻¹) := by
    have h1 : Rg c * Rg c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    rw [mul_sub, mul_one, neg_mul, h1]
    abel
  have hunit : IsIntegral ℤ (LinearMap.det (-(Rg c) : End ℂ 𝔤)) := by
    refine IsIntegral.of_pow (n := 2 * orderOf c) (by positivity) ?_
    rw [← map_pow, pow_mul, neg_sq, ← pow_mul, mul_comm, pow_mul, hg', one_pow, map_one]
    exact isIntegral_one
  refine ⟨LinearMap.det (-(Rg c) : End ℂ 𝔤) * w, hunit.mul w.2, ?_⟩
  rw [hfac, map_mul, hdet, mul_assoc]

/-- **Slope barrier.** For `q = 2 r ≥ 2 p` the K-theoretic degree equation has an algebraic
integer solution, so it does not exclude any pair with `b⁺ ≥ 2 p`. -/
theorem degree_equation_solvable (D : MatterData RU Rg) (c : Γ)
    (hc : ∀ x, x ∈ Subgroup.zpowers c) (hfix : ∀ X, Rg c X = X → X = 0) {p r : ℕ} (h : p ≤ r) :
    ∃ α : ℂ, IsIntegral ℤ α ∧
      LinearMap.det (1 - Rg c) ^ r = α * LinearMap.det (1 - RU c) ^ p := by
  obtain ⟨z, hz, hdet⟩ := det_matter_dvd_det_gauge D c hc hfix
  refine ⟨LinearMap.det (1 - Rg c) ^ (r - p) * z ^ p,
    ((isIntegral_det_one_sub c).pow _).mul (hz.pow _), ?_⟩
  rw [mul_assoc, ← mul_pow, ← hdet, ← pow_add, Nat.sub_add_cancel h]

end TruthMines.SeibergWittenTypeBarrier
