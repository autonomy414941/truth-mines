module

public import TruthMines.Core.NumberTheory.PadicHodge.Admissible
public import TruthMines.Core.NumberTheory.PadicHodge.DeRhamRepresentation
public import TruthMines.Core.NumberTheory.PadicHodge.GradedComparison
public import TruthMines.Core.NumberTheory.PadicHodge.HodgeTateRing

/-!
# De Rham representations are Hodge–Tate

Let `K` be a finite extension of `ℚ_p` in `ℚ̄_p` and `V` a finite-dimensional representation of
`G_K = Gal(ℚ̄_p/K)` over `ℚ_p`. Put `D_HT(V) = (B_HT ⊗ V)^{G_K}`. The representation is Hodge–Tate
if it is `B_HT`-admissible, that is, if `dim_K D_HT(V) = dim V`.

* `finrank_deRhamModule_le_finrank_hodgeTateModule`: `dim_K D_dR(V) ≤ dim_K D_HT(V)`.
* `IsDeRham.isHodgeTate`: a de Rham representation is Hodge–Tate.

For the proof, let `t` be a uniformizer of `B_dR⁺` with `g t = χ(g) t`. The filtration of `B_dR`
by the `t^i B_dR⁺` is separated, exhaustive and stable under the Galois group, and
`t^i B_dR⁺ / t^(i+1) B_dR⁺ = ℂ_p(i)` is the component of degree `i` of `B_HT`. So the inequality
is a case of `finrank_periodModule_le_of_filtration`.

As for `D_dR`, the statements hold for every representation, and continuity is not assumed.

## References

* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque 223 (1994), 113–184, 3.8.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.PadicHodge

open Module TruthMines.Core.NumberTheory.Arith.Local
open scoped TensorProduct TruthMines.Core.NumberTheory.Arith.Local

variable {p : ℕ} [Fact p.Prime]

local notation "B⁺" => BDeRhamPlus (integers ℂ_[p]) p
local notation "B" => BDeRham (integers ℂ_[p]) p

/-- `B_dR⁺` is a `ℚ̄_p`-algebra. -/
noncomputable instance algebraQpbarBDeRhamPlus : Algebra (Qpbar p) B⁺ :=
  (algebraicSection p : Qpbar p →+* B⁺).toAlgebra

instance isScalarTower_padic_qpbar_bDeRhamPlus : IsScalarTower ℚ_[p] (Qpbar p) B⁺ :=
  .of_algebraMap_eq fun a ↦ ((algebraicSection p).commutes a).symm

variable (p) in
/-- A uniformizer `t` of `B_dR⁺` with `g t = χ(g) t`. -/
noncomputable def periodT : B⁺ := (exists_irreducible_smul_eq_cyc_mul p).choose

theorem irreducible_periodT : Irreducible (periodT p) :=
  (exists_irreducible_smul_eq_cyc_mul p).choose_spec.1

theorem smul_periodT (g : GQp p) :
    g • periodT p = algebraMap ℚ_[p] B⁺ (cyc p g : ℤ_[p]) * periodT p :=
  (exists_irreducible_smul_eq_cyc_mul p).choose_spec.2 g

theorem algebraMap_periodT_ne_zero : algebraMap B⁺ B (periodT p) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective B⁺ B)).2 irreducible_periodT.ne_zero

variable (K : IntermediateField ℚ_[p] (Qpbar p))

/-- The map `y ↦ t^i y` from `B_dR⁺` to `B_dR`. Its image is `Fil^i B_dR`. -/
noncomputable def mulPeriodPow (i : ℤ) : B⁺ →ₗ[K] B where
  toFun y := algebraMap B⁺ B (periodT p) ^ i * algebraMap B⁺ B y
  map_add' x y := by rw [map_add, mul_add]
  map_smul' a y := by
    rw [Algebra.smul_def, map_mul, RingHom.id_apply, Algebra.smul_def, mul_left_comm]
    rfl

/-- The map `θ : B_dR⁺ → ℂ_p`, as a `K`-linear map. -/
noncomputable def thetaLinear : B⁺ →ₗ[K] ℂ_[p] where
  toFun := thetaDeRham (integers ℂ_[p]) p ℂ_[p]
  map_add' := map_add _
  map_smul' a y := by
    rw [Algebra.smul_def, map_mul, RingHom.id_apply, Algebra.smul_def]
    congr 1
    exact thetaDeRham_algebraicSection (a : Qpbar p)

/-- The map `a ↦ a t^i` from `ℂ_p` to `B_HT`, as a `K`-linear map. -/
noncomputable def monomialLinear (i : ℤ) : ℂ_[p] →ₗ[K] BHodgeTate p where
  toFun := BHodgeTate.monomial i
  map_add' x y := AddMonoidAlgebra.single_add i x y
  map_smul' a x := BHodgeTate.ext fun n ↦ by
    change (BHodgeTate.monomial i (a • x)).coeff n = a • (BHodgeTate.monomial i x).coeff n
    rw [BHodgeTate.coeff_monomial, BHodgeTate.coeff_monomial, smul_ite, smul_zero]

/-- The coefficient of `t^n`, as a `K`-linear map from `B_HT` to `ℂ_p`. -/
noncomputable def coeffLinear (n : ℤ) : BHodgeTate p →ₗ[K] ℂ_[p] where
  toFun x := x.coeff n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem mulPeriodPow_injective (i : ℤ) : Function.Injective (mulPeriodPow K i) := fun _ _ h ↦
  IsFractionRing.injective B⁺ B (mul_left_cancel₀ (zpow_ne_zero i algebraMap_periodT_ne_zero) h)

/-- `g (t^i y) = t^i (χ(g)^i g(y))` in `B_dR`. -/
theorem smul_mulPeriodPow (i : ℤ) (g : GQp p) (y : B⁺) :
    g • mulPeriodPow K i y =
      mulPeriodPow K i (algebraMap ℚ_[p] B⁺ (((cyc p g : ℤ_[p]) : ℚ_[p]) ^ i) * g • y) := by
  have h2 : g • (algebraMap B⁺ B (periodT p) ^ i) = (g • algebraMap B⁺ B (periodT p)) ^ i :=
    map_zpow₀ (MulSemiringAction.toRingHom (GQp p) B g) _ _
  change g • (_ * _) = _ * algebraMap B⁺ B _
  rw [smul_mul', h2, smul_algebraMap_bDeRham, smul_algebraMap_bDeRham, smul_periodT, map_mul,
    mul_zpow, map_mul]
  have h3 : algebraMap B⁺ B (algebraMap ℚ_[p] B⁺ ((cyc p g : ℤ_[p]) : ℚ_[p])) ^ i =
      algebraMap B⁺ B (algebraMap ℚ_[p] B⁺ (((cyc p g : ℤ_[p]) : ℚ_[p]) ^ i)) :=
    (map_zpow₀ ((algebraMap B⁺ B).comp (algebraMap ℚ_[p] B⁺)) _ i).symm
  rw [h3]
  ring

/-- `g (θ(y) t^i) = θ(χ(g)^i g(y)) t^i` in `B_HT`. -/
theorem smul_monomial_theta (i : ℤ) (g : GQp p) (y : B⁺) :
    g • BHodgeTate.monomial i (thetaLinear K y) = BHodgeTate.monomial i
      (thetaLinear K (algebraMap ℚ_[p] B⁺ (((cyc p g : ℤ_[p]) : ℚ_[p]) ^ i) * g • y)) := by
  have h : thetaLinear K (algebraMap ℚ_[p] B⁺ (((cyc p g : ℤ_[p]) : ℚ_[p]) ^ i) * g • y) =
      cycCp g ^ i * g • thetaLinear K y := by
    change thetaDeRham (integers ℂ_[p]) p ℂ_[p] _ = _ * g • thetaDeRham (integers ℂ_[p]) p ℂ_[p] y
    rw [map_mul, thetaDeRham_smul_cp, thetaDeRham_algebraMap_padic, map_zpow₀]
    rfl
  refine BHodgeTate.ext fun n ↦ ?_
  rw [h, BHodgeTate.coeff_galois_smul, BHodgeTate.coeff_monomial, BHodgeTate.coeff_monomial]
  split_ifs with hn
  · rw [hn]
  · rw [smul_zero, mul_zero]

theorem mulPeriodPow_succ (i : ℤ) :
    mulPeriodPow K (i + 1) = (mulPeriodPow K i).comp (LinearMap.mulLeft K (periodT p)) := by
  refine LinearMap.ext fun y ↦ ?_
  change _ * _ = _ * algebraMap B⁺ B (_ * _)
  rw [zpow_add_one₀ algebraMap_periodT_ne_zero, map_mul, mul_assoc]

/-- The filtration of `B_dR` by the `t^i B_dR⁺` is exhaustive. -/
theorem exists_mem_range_mulPeriodPow (b : B) : ∃ i, b ∈ LinearMap.range (mulPeriodPow K i) := by
  rcases eq_or_ne b 0 with rfl | hb
  · exact ⟨0, zero_mem _⟩
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible
    (K := B) (irreducible_periodT (p := p)) hb
  refine ⟨n, u, ?_⟩
  rw [hu, Units.smul_def, Algebra.smul_def, mul_comm]
  rfl

/-- The filtration of `B_dR` by the `t^i B_dR⁺` is separated. -/
theorem eq_zero_of_forall_mem_range_mulPeriodPow {b : B}
    (h : ∀ i, b ∈ LinearMap.range (mulPeriodPow K i)) : b = 0 := by
  by_contra hb
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible
    (K := B) (irreducible_periodT (p := p)) hb
  obtain ⟨y, hy⟩ := h (n + 1)
  have h1 : (u : B⁺) = periodT p * y := by
    refine mulPeriodPow_injective K n ?_
    rw [mulPeriodPow_succ] at hy
    refine Eq.trans ?_ hy.symm
    rw [hu, Units.smul_def, Algebra.smul_def, mul_comm]
    rfl
  exact irreducible_periodT.not_isUnit (isUnit_of_mul_isUnit_left (h1 ▸ u.isUnit))

/-- The kernel of `θ : B_dR⁺ → ℂ_p` is `t B_dR⁺`. -/
theorem exact_mulLeft_thetaLinear :
    Function.Exact (LinearMap.mulLeft K (periodT p)) (thetaLinear K : B⁺ →ₗ[K] ℂ_[p]) := by
  intro z
  have h1 : thetaLinear K z = 0 ↔ z ∈ RingHom.ker (thetaDeRhamAlgHom p) := Iff.rfl
  rw [h1, ker_thetaDeRhamAlgHom, irreducible_periodT.maximalIdeal_eq, Ideal.mem_span_singleton]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w, hw.symm⟩, fun ⟨w, hw⟩ ↦ ⟨w, hw.symm⟩⟩

/-- The map `Fil^i B_dR → B_HT`, `t^i y ↦ θ(y) t^i`, where `Fil^i B_dR = t^i B_dR⁺`. -/
noncomputable def symbolBDeRham (i : ℤ) : LinearMap.range (mulPeriodPow K i) →ₗ[K] BHodgeTate p :=
  ((monomialLinear K i).comp (thetaLinear K)).comp
    (LinearEquiv.ofInjective _ (mulPeriodPow_injective K i)).symm.toLinearMap

theorem symbolBDeRham_rangeRestrict (i : ℤ) (y : B⁺) :
    symbolBDeRham K i ((mulPeriodPow K i).rangeRestrict y) =
      BHodgeTate.monomial i (thetaLinear K y) :=
  congrArg (fun z ↦ BHodgeTate.monomial i (thetaLinear K z))
    ((LinearEquiv.ofInjective _ (mulPeriodPow_injective K i)).symm_apply_apply y)

/-- The kernel of `Fil^i B_dR → B_HT` is `Fil^(i+1) B_dR`. -/
theorem symbolBDeRham_eq_zero_iff (i : ℤ) (x : LinearMap.range (mulPeriodPow K i)) :
    symbolBDeRham K i x = 0 ↔ (x : B) ∈ LinearMap.range (mulPeriodPow K (i + 1)) := by
  obtain ⟨y, rfl⟩ := (mulPeriodPow K i).surjective_rangeRestrict x
  have h : BHodgeTate.monomial i (thetaLinear K y) = 0 ↔ thetaLinear K y = 0 := by
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ map_zero (monomialLinear K i)⟩
    have h1 := (BHodgeTate.coeff_monomial i i (thetaLinear K y)).symm.trans
      (congrArg (BHodgeTate.coeff · i) h)
    rwa [ite_eq_left rfl] at h1
  rw [symbolBDeRham_rangeRestrict, h, exact_mulLeft_thetaLinear K y, mulPeriodPow_succ]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w, congrArg (mulPeriodPow K i) hw⟩,
    fun ⟨w, hw⟩ ↦ ⟨w, mulPeriodPow_injective K i hw⟩⟩

/-- The images of the maps `Fil^i B_dR → B_HT` are independent. -/
theorem iSupIndep_range_symbolBDeRham :
    iSupIndep fun i ↦ LinearMap.range (symbolBDeRham K i) := by
  intro i
  have h : (⨆ (j) (_ : j ≠ i), LinearMap.range (symbolBDeRham K j)) ≤
      LinearMap.ker (coeffLinear K i) := by
    refine iSup₂_le fun j hj ↦ ?_
    rintro _ ⟨x, rfl⟩
    exact (BHodgeTate.coeff_monomial j i _).trans (ite_eq_right hj)
  refine Submodule.disjoint_def.2 fun x ⟨y, hy⟩ hx ↦ ?_
  have h1 := h hx
  rw [LinearMap.mem_ker, ← hy] at h1
  have h2 := (BHodgeTate.coeff_monomial i i _).symm.trans h1
  rw [ite_eq_left rfl] at h2
  rw [← hy]
  exact (congrArg (BHodgeTate.monomial i) h2).trans (map_zero (monomialLinear K i))

variable [FiniteDimensional ℚ_[p] K] {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
  [FiniteDimensional ℚ_[p] V] (ρ : Representation ℚ_[p] K.fixingSubgroup V)

/-- `D_HT(V) = (B_HT ⊗ V)^{G_K}`, a vector space over `K`. -/
noncomputable abbrev hodgeTateModule : Submodule K (BHodgeTate p ⊗[ℚ_[p]] V) :=
  periodModule K (BHodgeTate p) ρ

/-- `V` is Hodge–Tate if it is `B_HT`-admissible. -/
abbrev IsHodgeTate : Prop := IsAdmissible K (BHodgeTate p) ρ

/-- `dim_K D_dR(V) ≤ dim_K D_HT(V)`. -/
theorem finrank_deRhamModule_le_finrank_hodgeTateModule :
    finrank K (deRhamModule K ρ) ≤ finrank K (hodgeTateModule K ρ) := by
  refine finrank_periodModule_le_of_filtration (Fil := fun i ↦ LinearMap.range (mulPeriodPow K i))
    (antitone_int_of_succ_le fun i ↦ ?_) (exists_mem_range_mulPeriodPow K)
    (fun b ↦ eq_zero_of_forall_mem_range_mulPeriodPow K) (symbolBDeRham K)
    (symbolBDeRham_eq_zero_iff K) (iSupIndep_range_symbolBDeRham K) (fun i g x ↦ ?_) ρ
  · rw [mulPeriodPow_succ]
    exact LinearMap.range_comp_le_range _ _
  · obtain ⟨y, rfl⟩ := (mulPeriodPow K i).surjective_rangeRestrict x
    refine ⟨(mulPeriodPow K i).rangeRestrict _, (smul_mulPeriodPow K i g y).symm, ?_⟩
    rw [symbolBDeRham_rangeRestrict, symbolBDeRham_rangeRestrict]
    exact (smul_monomial_theta K i g y).symm

/-- **De Rham representations are Hodge–Tate** (Fontaine, 3.8 i), first assertion). -/
theorem IsDeRham.isHodgeTate (h : IsDeRham K ρ) : IsHodgeTate K ρ :=
  (isAdmissible_iff_finrank_eq ρ).2 (le_antisymm (finrank_periodModule_le ρ)
    (((isDeRham_iff_finrank_eq K ρ).1 h).symm.trans_le
      (finrank_deRhamModule_le_finrank_hodgeTateModule K ρ)))

end TruthMines.Core.NumberTheory.PadicHodge
