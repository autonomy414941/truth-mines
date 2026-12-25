module

public import TruthMines.Results.AbelianCyclePositivityCones.Statement
import TruthMines.Core.Geometry.Hodge.ComplexTori.Converse
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Basic Existence, Orthonormal Frames, and Riemann Covector Decomposition

Internal helper module for `TruthMines.Results.AbelianCyclePositivityCones`:
1. Non-vacuous existence of principal polarizations on `Fin g → ℂ`.
2. Gram–Schmidt construction of a Riemann-orthonormal complex basis `u : Basis (Fin g) ℂ V`
   (`IsRiemannOrthonormalBasis R u`) from any `PrincipalMarking R (Fin g)`.
3. Decomposition of `riemannCovector R` as `∑ s : Fin g, elementaryPositive11Covector (u.coord s)`.
-/

@[expose] public section

namespace TruthMines.Results.AbelianCyclePositivityCones

open Complex Set
open scoped BigOperators Matrix
open TruthMines.Core.Geometry.Hodge
open TruthMines.Core.Geometry.Hodge.TorusHodge
open TruthMines.Core.Geometry.Hodge.TorusHodge.Spectral
open TruthMines.Core.Geometry.Hodge.TorusHodgeRiemann
open TruthMines.Core.Geometry.Hodge.TorusDolbeaultSymbols

noncomputable section

/-! ### 1. Existence of standard PPAVs on `Fin g → ℂ` -/

theorem exists_standard_ppav (g : ℕ) :
    ∃ (L : Submodule ℤ (Fin g → ℂ)) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)
      (R : RiemannForm L), Nonempty (PrincipalMarking R (Fin g)) := by
  let τ₀ : Matrix (Fin g) (Fin g) ℂ := fun i j => if i = j then Complex.I else 0
  have hSymm : τ₀.IsSymm := by
    ext i j
    change τ₀ j i = τ₀ i j
    simp [τ₀, eq_comm]
  have hIm : τ₀.map Complex.im = (1 : Matrix (Fin g) (Fin g) ℝ) := by
    ext i j
    change (τ₀ i j).im = (1 : Matrix (Fin g) (Fin g) ℝ) i j
    by_cases h : i = j <;> simp [τ₀, h, Matrix.one_apply]
  have hPos : (τ₀.map Complex.im).PosDef := by
    rw [hIm]
    apply Matrix.posDef_iff_dotProduct_mulVec.2
    refine ⟨Matrix.isHermitian_one, fun x hx => ?_⟩
    have hex : ∃ i : Fin g, x i ≠ 0 := by
      by_contra hall
      apply hx
      ext i
      by_contra hxi
      exact hall ⟨i, hxi⟩
    obtain ⟨i₀, hi₀⟩ := hex
    rw [Matrix.one_mulVec]
    change 0 < ∑ i : Fin g, x i * x i
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg (x i))
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  obtain ⟨hD, hL, R, B, _, _⟩ := riemannPeriodConverse (ι := Fin g) τ₀ hSymm hPos
  exact ⟨periodLattice τ₀, hD, hL, R, ⟨B⟩⟩

/-! ### 2. Gram–Schmidt construction of a Riemann-orthonormal complex basis -/

/-- Hermitian polarization `H_R(x, y) = R(x, i y) + i R(x, y)` associated to a `RiemannForm` `R`,
conjugate-linear in `x` and complex-linear in `y`. -/
def riemannHerm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    {L : Submodule ℤ V} (R : RiemannForm L) (x y : V) : ℂ :=
  (R.bilin x (Complex.I • y) : ℂ) + Complex.I * (R.bilin x y : ℂ)

section RiemannHermProps

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] {L : Submodule ℤ V} (R : RiemannForm L)

omit [IsScalarTower ℝ ℂ V] in
theorem riemannHerm_add_right (x y₁ y₂ : V) :
    riemannHerm R x (y₁ + y₂) = riemannHerm R x y₁ + riemannHerm R x y₂ := by
  simp only [riemannHerm, smul_add, map_add, Complex.ofReal_add]
  ring

omit [IsScalarTower ℝ ℂ V] in
theorem riemannHerm_zero_right (x : V) : riemannHerm R x 0 = 0 := by
  simp [riemannHerm]

theorem riemannHerm_real_smul_right (r : ℝ) (x y : V) :
    riemannHerm R x (r • y) = (r : ℂ) * riemannHerm R x y := by
  simp only [riemannHerm, smul_comm Complex.I r y, map_smul, Complex.ofReal_mul, smul_eq_mul]
  ring

omit [IsScalarTower ℝ ℂ V] in
theorem riemannHerm_I_right (x y : V) :
    riemannHerm R x (Complex.I • y) = Complex.I * riemannHerm R x y := by
  have hIy : Complex.I • (Complex.I • y) = -y := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  apply Complex.ext <;> simp [riemannHerm, hIy]

theorem riemannHerm_smul_right (c : ℂ) (x y : V) :
    riemannHerm R x (c • y) = c * riemannHerm R x y := by
  have hc : c • y = c.re • y + c.im • (Complex.I • y) := by
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, mul_smul]
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  rw [hc, riemannHerm_add_right, riemannHerm_real_smul_right, riemannHerm_real_smul_right,
    riemannHerm_I_right]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  ring

omit [IsScalarTower ℝ ℂ V] in
theorem riemannHerm_conj_symm (x y : V) :
    starRingEnd ℂ (riemannHerm R y x) = riemannHerm R x y := by
  have h1 : R.bilin y (Complex.I • x) = R.bilin x (Complex.I • y) := by
    rw [← R.alternating.neg_eq (Complex.I • x) y, R.bilin_smul_I_left, neg_neg]
  have h2 : R.bilin y x = -R.bilin x y := by
    have := R.alternating.neg_eq x y
    linarith
  apply Complex.ext <;> simp [riemannHerm, h1, h2]

theorem riemannHerm_smul_left (c : ℂ) (x y : V) :
    riemannHerm R (c • x) y = starRingEnd ℂ c * riemannHerm R x y := by
  have h := congrArg (starRingEnd ℂ) (riemannHerm_smul_right R c y x)
  rw [riemannHerm_conj_symm] at h
  rw [h, map_mul, riemannHerm_conj_symm]

theorem riemannHerm_sub_right (x y₁ y₂ : V) :
    riemannHerm R x (y₁ - y₂) = riemannHerm R x y₁ - riemannHerm R x y₂ := by
  rw [sub_eq_add_neg, show -y₂ = (-1 : ℂ) • y₂ by simp, riemannHerm_add_right,
    riemannHerm_smul_right]
  ring

omit [IsScalarTower ℝ ℂ V] in
theorem riemannHerm_sum_right {ι : Type*} (s : Finset ι) (x : V) (f : ι → V) :
    riemannHerm R x (∑ i ∈ s, f i) = ∑ i ∈ s, riemannHerm R x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [riemannHerm_zero_right]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, riemannHerm_add_right, ih, Finset.sum_insert ha]

omit [IsScalarTower ℝ ℂ V] in
theorem riemannHerm_self (x : V) :
    riemannHerm R x x = (R.bilin x (Complex.I • x) : ℂ) := by
  simp [riemannHerm, R.alternating x]

omit [IsScalarTower ℝ ℂ V] in
theorem isRiemannOrthonormal_iff {g : ℕ} (u : Module.Basis (Fin g) ℂ V) :
    IsRiemannOrthonormalBasis R u ↔
      ∀ i j : Fin g, riemannHerm R (u i) (u j) = if i = j then 1 else 0 := by
  constructor
  · intro h i j
    obtain ⟨h1, h2⟩ := h i j
    simp only [riemannHerm, h1, h2, Complex.ofReal_zero, mul_zero, add_zero]
    split_ifs <;> simp
  · intro h i j
    have hij := h i j
    have hre := congrArg Complex.re hij
    have him := congrArg Complex.im hij
    by_cases heq : i = j <;> simp [riemannHerm, heq] at hre him ⊢ <;> exact ⟨hre, him⟩

end RiemannHermProps

/-- Inductive Gram–Schmidt orthonormalization of an arbitrary `n`-tuple of linearly independent
vectors in `(V, R)`. -/
private theorem exists_orthonormal_prefix
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] {L : Submodule ℤ V} (R : RiemannForm L)
    {g : ℕ} (b : Fin g → V) (hb : LinearIndependent ℂ b) :
    ∀ (n : ℕ) (hn : n ≤ g),
      ∃ u : Fin n → V,
        (∀ i j : Fin n, riemannHerm R (u i) (u j) = if i = j then 1 else 0) ∧
        Submodule.span ℂ (Set.range u) =
          Submodule.span ℂ (Set.range (fun i : Fin n => b ⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩))
  | 0, _ =>
      ⟨Fin.elim0, fun i => Fin.elim0 i, by simp⟩
  | n + 1, hn => by
      obtain ⟨u, hu_orth, hu_span⟩ := exists_orthonormal_prefix R b hb n (Nat.le_of_succ_le hn)
      let bn : V := b ⟨n, hn⟩
      let proj : V := ∑ j : Fin n, riemannHerm R (u j) bn • u j
      let w : V := bn - proj
      have hproj_mem : proj ∈ Submodule.span ℂ (Set.range u) :=
        Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      have hw_ne : w ≠ 0 := by
        intro hw0
        have hbn_mem : bn ∈ Submodule.span ℂ
            (Set.range (fun i : Fin n => b ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hn)⟩)) := by
          rw [← hu_span, sub_eq_zero.mp hw0]
          exact hproj_mem
        rw [Submodule.mem_span_range_iff_exists_fun] at hbn_mem
        obtain ⟨c, hc⟩ := hbn_mem
        let d : Fin g → ℂ := fun k =>
          if hk : k.1 < n then c ⟨k.1, hk⟩ else if k.1 = n then -1 else 0
        have hd_sum : ∑ k : Fin g, d k • b k = 0 := by
          have hsplit : ∑ k : Fin g, d k • b k =
              (∑ i : Fin n, c i • b ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hn)⟩) - bn := by
            trans (∑ k ∈ Finset.univ.filter (fun k : Fin g => k.1 < n), d k • b k) +
                  (∑ k ∈ Finset.univ.filter (fun k : Fin g => ¬ k.1 < n), d k • b k)
            · exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin g => k.1 < n) _).symm
            · rw [sub_eq_add_neg]
              congr 1
              · refine Finset.sum_bij
                  (fun (k : Fin g) hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin n))
                  (fun _ _ => Finset.mem_univ _)
                  (fun k₁ _ k₂ _ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
                  (fun (i : Fin n) _ => ⟨⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hn)⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
                  (fun k hk => by simp [d, (Finset.mem_filter.mp hk).2])
              · rw [Finset.sum_eq_single ⟨n, hn⟩]
                · simp [d, bn]
                · intro k hk hkn
                  have hnotlt : ¬ k.1 < n := (Finset.mem_filter.mp hk).2
                  have hne : k.1 ≠ n := fun h => hkn (Fin.ext h)
                  simp [d, hnotlt, hne]
                · intro hmem
                  exfalso
                  exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_irrefl n⟩)
          rw [hsplit, hc, sub_self]
        have hd0 := Fintype.linearIndependent_iff.mp hb d hd_sum ⟨n, hn⟩
        simp [d] at hd0
      have hw_orth (i : Fin n) : riemannHerm R (u i) w = 0 := by
        simp only [w, proj, riemannHerm_sub_right, riemannHerm_sum_right, riemannHerm_smul_right,
          hu_orth]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · simp
      have hw_pos : 0 < R.bilin w (Complex.I • w) := R.positive w hw_ne
      let s : ℝ := (Real.sqrt (R.bilin w (Complex.I • w)))⁻¹
      have hs_sq : s * s * R.bilin w (Complex.I • w) = 1 := by
        have hsqrt_ne : Real.sqrt (R.bilin w (Complex.I • w)) ≠ 0 :=
          (Real.sqrt_pos.mpr hw_pos).ne'
        have h1 : s * Real.sqrt (R.bilin w (Complex.I • w)) = 1 := inv_mul_cancel₀ hsqrt_ne
        calc s * s * R.bilin w (Complex.I • w)
            = s * s * (Real.sqrt (R.bilin w (Complex.I • w)) *
                Real.sqrt (R.bilin w (Complex.I • w))) := by
              rw [Real.mul_self_sqrt hw_pos.le]
          _ = (s * Real.sqrt (R.bilin w (Complex.I • w))) *
                (s * Real.sqrt (R.bilin w (Complex.I • w))) := by ring
          _ = 1 := by rw [h1, mul_one]
      let un : V := (s : ℂ) • w
      let u' : Fin (n + 1) → V := Fin.snoc u un
      have hun_self : riemannHerm R un un = 1 := by
        change riemannHerm R ((s : ℂ) • w) ((s : ℂ) • w) = 1
        rw [riemannHerm_smul_left, riemannHerm_smul_right, Complex.conj_ofReal, riemannHerm_self]
        exact_mod_cast (show s * (s * R.bilin w (Complex.I • w)) = 1 by linarith [hs_sq])
      have hun_orth_right (i₀ : Fin n) : riemannHerm R (u i₀) un = 0 := by
        change riemannHerm R (u i₀) ((s : ℂ) • w) = 0
        rw [riemannHerm_smul_right, hw_orth i₀, mul_zero]
      have hun_orth_left (j₀ : Fin n) : riemannHerm R un (u j₀) = 0 := by
        rw [← riemannHerm_conj_symm R un (u j₀), hun_orth_right j₀, map_zero]
      refine ⟨u', ?_, ?_⟩
      · intro i j
        refine Fin.lastCases ?_ (fun i₀ => ?_) i
        · refine Fin.lastCases ?_ (fun j₀ => ?_) j
          · simp [u', Fin.snoc_last, hun_self]
          · have hne : (Fin.last n : Fin (n + 1)) ≠ j₀.castSucc := (Fin.castSucc_lt_last j₀).ne'
            rw [ite_eq_right hne]
            simpa [u', Fin.snoc_last, Fin.snoc_castSucc] using hun_orth_left j₀
        · refine Fin.lastCases ?_ (fun j₀ => ?_) j
          · have hne : i₀.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last i₀).ne
            rw [ite_eq_right hne]
            simpa [u', Fin.snoc_castSucc, Fin.snoc_last] using hun_orth_right i₀
          · simp only [u', Fin.snoc_castSucc, Fin.castSucc_inj]
            exact hu_orth i₀ j₀
      · have hs_ne : (s : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hw_pos).ne')
        have hrange_u' : Set.range u' = insert un (Set.range u) := by
          ext x
          constructor
          · rintro ⟨k, rfl⟩
            refine Fin.lastCases (Or.inl (by simp [u'])) (fun i₀ => Or.inr ⟨i₀, by simp [u']⟩) k
          · rintro (rfl | ⟨i₀, rfl⟩)
            · exact ⟨Fin.last n, by simp [u']⟩
            · exact ⟨i₀.castSucc, by simp [u']⟩
        have hrange_b : Set.range (fun i : Fin (n + 1) => b ⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩) =
            insert bn (Set.range (fun i : Fin n => b ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hn)⟩)) := by
          ext x
          constructor
          · rintro ⟨k, rfl⟩
            refine Fin.lastCases (Or.inl (by simp [bn])) (fun i₀ => Or.inr ⟨i₀, by simp⟩) k
          · rintro (rfl | ⟨i₀, rfl⟩)
            · exact ⟨Fin.last n, by simp [bn]⟩
            · exact ⟨i₀.castSucc, by simp⟩
        rw [hrange_u', hrange_b, Submodule.span_insert, Submodule.span_insert, ← hu_span]
        apply le_antisymm
        · refine sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)) le_sup_right
          have hw_mem : w ∈ Submodule.span ℂ {bn} ⊔ Submodule.span ℂ (Set.range u) :=
            Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self bn))
              (Submodule.mem_sup_right hproj_mem)
          exact Submodule.smul_mem _ (s : ℂ) hw_mem
        · refine sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)) le_sup_right
          have hw_eq : w = (s : ℂ)⁻¹ • un := by
            change w = (s : ℂ)⁻¹ • ((s : ℂ) • w)
            rw [smul_smul, inv_mul_cancel₀ hs_ne, one_smul]
          have hbn_eq : bn = (s : ℂ)⁻¹ • un + proj := by
            rw [← hw_eq]; simp [w]
          rw [hbn_eq]
          exact Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self un)))
            (Submodule.mem_sup_right hproj_mem)

theorem exists_riemannOrthonormalBasis
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    (R : RiemannForm L) {g : ℕ} (hB : Nonempty (PrincipalMarking R (Fin g))) :
    ∃ u : Module.Basis (Fin g) ℂ V, IsRiemannOrthonormalBasis R u := by
  obtain ⟨B⟩ := hB
  let _ : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  let b0 : Module.Basis (Fin g) ℂ V := firstHalf_complexBasis B
  obtain ⟨u_fun, hu_orth, _⟩ :=
    exists_orthonormal_prefix R b0 b0.linearIndependent g (le_refl g)
  have hu_lin : LinearIndependent ℂ u_fun := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrArg (riemannHerm R (u_fun i)) hc
    rw [riemannHerm_zero_right, riemannHerm_sum_right] at h0
    simp only [riemannHerm_smul_right, hu_orth] at h0
    rw [Finset.sum_eq_single i] at h0
    · simpa using h0
    · intro j _ hji; simp [Ne.symm hji]
    · simp
  have hfin : Fintype.card (Fin g) = Module.finrank ℂ V :=
    (Module.finrank_eq_card_basis b0).symm
  let u : Module.Basis (Fin g) ℂ V :=
    basisOfLinearIndependentOfCardEqFinrank' u_fun hu_lin hfin
  have hu_eq (i : Fin g) : u i = u_fun i := by
    dsimp only [u]
    exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' u_fun hu_lin hfin) i
  refine ⟨u, (isRiemannOrthonormal_iff R u).mpr fun i j => ?_⟩
  rw [hu_eq, hu_eq]
  exact hu_orth i j

/-! ### 3. Evaluation of `elementaryPositive11Covector` and decomposition of `riemannCovector` -/

theorem elementaryPositive11Covector_apply_pair
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] (φ : W →L[ℂ] ℂ) (x y : W) :
    elementaryPositive11Covector φ ![x, y] =
      (Complex.I / 2 : ℂ) *
        (φ x * starRingEnd ℂ (φ y) - φ y * starRingEnd ℂ (φ x)) := by
  simp only [elementaryPositive11Covector, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  congr 1
  rw [leftWedge_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero, Fin.removeNth_zero,
    Fin.tail_vecCons, Fin.val_one, pow_one, neg_smul, Matrix.cons_val_one]
  have hrem1 : (1 : Fin 2).removeNth ![x, y] = ![x] := by
    ext i; fin_cases i; rfl
  rw [hrem1, leftWedge_apply, leftWedge_apply, Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero,
    ContinuousAlternatingMap.constOfIsEmpty_apply, mul_one, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply]
  ring

/-- Continuous complex-linear coordinate functional `v ↦ u.coord s v` of a complex basis `u`. -/
def basisCoordCLM {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] {g : ℕ}
    (u : Module.Basis (Fin g) ℂ V) (s : Fin g) : V →L[ℂ] ℂ :=
  letI : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  LinearMap.toContinuousLinearMap (u.coord s)

@[simp]
theorem basisCoordCLM_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] {g : ℕ}
    (u : Module.Basis (Fin g) ℂ V) (s : Fin g) (v : V) :
    basisCoordCLM u s v = u.coord s v := rfl

theorem riemannCovector_eq_sum_elementary
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} (R : RiemannForm L) {g : ℕ}
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u) :
    riemannCovector R = ∑ s : Fin g, elementaryPositive11Covector (basisCoordCLM u s) := by
  ext w
  obtain ⟨x, y, rfl⟩ : ∃ x y : V, w = ![x, y] :=
    ⟨w 0, w 1, by ext i; fin_cases i <;> rfl⟩
  have hL : riemannCovector R ![x, y] = (R.bilin x y : ℂ) :=
    AppellHumbert.IntegralHodgeForm.covector_apply
      (AppellHumbert.IntegralHodgeForm.ofRiemannForm R) x y
  rw [hL, ContinuousAlternatingMap.sum_apply]
  have hx : x = ∑ i : Fin g, ((u.coord i x).re • u i + (u.coord i x).im • (Complex.I • u i)) := by
    conv_lhs => rw [← u.sum_repr x]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (u.coord i x) • u i = _
    exact DerivativeTypes.complex_smul_components (u.coord i x) (u i)
  have hy : y = ∑ j : Fin g, ((u.coord j y).re • u j + (u.coord j y).im • (Complex.I • u j)) := by
    conv_lhs => rw [← u.sum_repr y]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (u.coord j y) • u j = _
    exact DerivativeTypes.complex_smul_components (u.coord j y) (u j)
  have hterm (i j : Fin g) (a b c d : ℝ) :
      R.bilin (a • u i + b • (Complex.I • u i)) (c • u j + d • (Complex.I • u j)) =
        if i = j then a * d - b * c else 0 := by
    obtain ⟨h1, h2⟩ := hu i j
    obtain ⟨h1', _⟩ := hu j i
    have h3 : R.bilin (Complex.I • u i) (u j) = -(if j = i then 1 else 0) := by
      rw [← R.alternating.neg_eq (u j) (Complex.I • u i), h1']
    have h4 : R.bilin (Complex.I • u i) (Complex.I • u j) = 0 := by
      rw [R.compatible, h2]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      h1, h2, h3, h4]
    by_cases hij : i = j
    · subst hij; simp; ring
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  have hbilin : R.bilin x y =
      ∑ s : Fin g, ((u.coord s x).re * (u.coord s y).im - (u.coord s x).im * (u.coord s y).re) := by
    conv_lhs => rw [hx, hy]
    rw [map_sum]
    simp only [LinearMap.sum_apply, map_sum, hterm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_ite_eq']
    simp
  rw [hbilin, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [elementaryPositive11Covector_apply_pair, basisCoordCLM_apply, basisCoordCLM_apply]
  apply Complex.ext <;> (simp [Complex.mul_re, Complex.mul_im]; try ring)

end

end TruthMines.Results.AbelianCyclePositivityCones
