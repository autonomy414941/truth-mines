/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Arith.Adele.Ideal
public import TruthMines.Core.NumberTheory.Arith.Place.Infinity
public import TruthMines.Core.NumberTheory.Arith.Place.LocalGlobal
public import TruthMines.Core.NumberTheory.Arith.SUnitDirichlet
public import TruthMines.Core.NumberTheory.Arith.Thesis.Global
public import TruthMines.Core.NumberTheory.Arith.Thesis.LocalHaar

/-! # Compactness of the norm-one idele class group
For every number field, Dirichlet's unit theorem and finiteness of the ideal class
group give a compact family meeting every norm-one principal idele coset.
This is the idelic compactness theorem shared by the toric and automorphic quotients. -/

open Filter Finset Function MeasureTheory NumberField
open scoped Classical BigOperators Topology ENNReal
@[expose] public noncomputable section
namespace TruthMines.Core.NumberTheory.Arith

section NormOneIdeleCompactness

/-- Subgroup `𝕀_E^1 = ker(Idele.moduleCharacter) ≤ Idele E` of norm-`1` idèles of `E`. -/
abbrev IdeleNormOne (E : Type*) [Field E] [NumberField E] : Subgroup (Idele E) :=
  (Idele.moduleCharacter (K := E)).ker

lemma isClosed_ideleNormOne (E : Type*) [Field E] [NumberField E] :
    IsClosed (IdeleNormOne E : Set (Idele E)) :=
  isClosed_eq Idele.continuous_moduleCharacter continuous_const

/-- Principal norm-`1` idèle embedding `Eˣ →* IdeleNormOne E`. -/
def diagNormOne (E : Type*) [Field E] [NumberField E] : Eˣ →* IdeleNormOne E where
  toFun α := ⟨Idele.diag α, Idele.moduleCharacter_diag α⟩
  map_one' := Subtype.ext (map_one (Idele.diag (K := E)))
  map_mul' α β := Subtype.ext (map_mul (Idele.diag (K := E)) α β)

lemma diagNormOne_injective (E : Type*) [Field E] [NumberField E] :
    Function.Injective (diagNormOne E) := by
  intro α β h
  exact Idele.diag_injective (congrArg Subtype.val h)

/-- Principal subgroup `Eˣ ≤ IdeleNormOne E`. -/
abbrev principalNormOne (E : Type*) [Field E] [NumberField E] : Subgroup (IdeleNormOne E) :=
  (diagNormOne E).range

instance discreteTopology_principalNormOne (E : Type*) [Field E] [NumberField E] :
    DiscreteTopology (principalNormOne E) := by
  let emb : principalNormOne E → (Idele.diag (K := E)).range :=
    fun x => ⟨x.1.1, by rcases x.2 with ⟨α, hα⟩; exact ⟨α, congrArg Subtype.val hα⟩⟩
  have hemb_cont : Continuous emb :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hemb_inj : Function.Injective emb := fun a b h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : (Idele.diag (K := E)).range => z.1) h))
  apply discreteTopology_of_isOpen_singleton_one
  rw [← Set.preimage_image_eq ({1} : Set (principalNormOne E)) hemb_inj]
  exact (isOpen_discrete _).preimage hemb_cont

/-- Compact shell inside `IdeleNormOne E` translating every norm-`1` level-`∅` idèle modulo `Eˣ`
via Dirichlet's unit theorem (`SUnits.span_logMap`). -/
private lemma exists_ideleNormOne_unitShell (E : Type*) [Field E] [NumberField E] :
    ∃ K_norm1 : Set (IdeleNormOne E), IsCompact K_norm1 ∧
      ∀ u : Idele E, u ∈ Idele.level (K := E) ∅ → Idele.moduleCharacter u = 1 →
        ∃ (γ : Eˣ) (hu' : u * (Idele.diag γ)⁻¹ ∈ IdeleNormOne E),
          (⟨u * (Idele.diag γ)⁻¹, hu'⟩ : IdeleNormOne E) ∈ K_norm1 := by
  let eqvPl : InfinitePlace E ≃ places E (∅ : Set Nat.Primes) :=
    { toFun := fun w => ⟨.inf w, inf_mem_places w⟩
      invFun := fun p => match p with
        | ⟨.inf w, _⟩ => w
        | ⟨.fin _, hw⟩ => False.elim hw
      left_inv := fun _ => rfl
      right_inv := fun p => by
        rcases p with ⟨w_inf | w_fin, hw⟩
        · rfl
        · exact False.elim hw }
  let _ : Fintype (places E (∅ : Set Nat.Primes)) := Fintype.ofEquiv (InfinitePlace E) eqvPl
  let V₀ := SUnits.zeroSum (places E (∅ : Set Nat.Primes)) ℝ
  have hspan_V₀ :
      Submodule.span ℝ (Set.range (fun u : Additive (SUnits E (∅ : Set Nat.Primes)) =>
        (⟨SUnits.logMap u, SUnits.sum_logMap u⟩ : V₀))) = ⊤ := by
    apply Submodule.map_injective_of_injective V₀.injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    exact SUnits.span_logMap (K := E) (S := ∅)
  obtain ⟨I_set, hI_sub, hI_span, hI_ind⟩ := exists_linearIndependent ℝ
    (Set.range (fun u : Additive (SUnits E (∅ : Set Nat.Primes)) =>
      (⟨SUnits.logMap u, SUnits.sum_logMap u⟩ : V₀)))
  rw [hspan_V₀] at hI_span
  have hrange_I : Submodule.span ℝ (Set.range ((↑) : I_set → V₀)) = ⊤ := by
    rwa [Subtype.range_coe]
  let b : Module.Basis I_set ℝ V₀ := Module.Basis.mk hI_ind hrange_I.ge
  have _ : Finite I_set := Module.Finite.finite_basis b
  let _ : Fintype I_set := Fintype.ofFinite I_set
  choose unitOfIdx hunitOfIdx using fun i : I_set => hI_sub i.2
  let R_max : ℝ := (∑ i : I_set, ∑ w : InfinitePlace E,
    |(SUnits.logMap (unitOfIdx i) (eqvPl w))|) + 1
  let shellSet (v : Place E) : Set v.Completionˣ :=
    match v with
    | .fin _ => {y | ‖y.val‖ ∈ Set.Icc (1 : ℝ) 1}
    | .inf _ => {y | ‖y.val‖ ∈ Set.Icc (Real.exp (-R_max)) (Real.exp R_max)}
  have hshell_cpt : IsCompact (Idele.pi shellSet) := by
    refine Idele.isCompact_pi (fun v => ?_) ?_
    · cases v with
      | fin w => exact (Place.fin w).isCompact_units_shell zero_lt_one 1
      | inf w => exact (Place.inf w).isCompact_units_shell (Real.exp_pos _) (Real.exp R_max)
    · filter_upwards [Place.eventually_not_isInf] with v hv y hy
      cases v with
      | inf w => exact (hv rfl).elim
      | fin w =>
        dsimp only [shellSet] at hy
        have h1 : ‖(y : (Place.fin w).Completion)‖ = 1 := le_antisymm hy.2 hy.1
        exact ((Place.fin w).mem_subgroup y).mpr fun _ => h1
  let K_norm1 : Set (IdeleNormOne E) :=
    Subtype.val ⁻¹' (Idele.pi shellSet)
  have hK1_cpt : IsCompact K_norm1 := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    convert hshell_cpt.inter_right (isClosed_ideleNormOne E) using 1
    ext y
    simp only [K_norm1, Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, SetLike.mem_coe]
    exact ⟨fun ⟨⟨z, hz⟩, hzs, hzy⟩ => ⟨hzy ▸ hzs, hzy ▸ hz⟩,
      fun ⟨hys, hy1⟩ => ⟨⟨y, hy1⟩, hys, rfl⟩⟩
  refine ⟨K_norm1, hK1_cpt, fun u hu_lvl hu_mc => ?_⟩
  have hu_fin (w : FinPlace E) : ‖(u (.fin w) : (Place.fin w).Completion)‖ = 1 := by
    have hm := Idele.mem_level.mp hu_lvl (.fin w) (Set.notMem_empty _)
    exact ((Place.fin w).mem_subgroup _).mp hm (by simp)
  let log_u : places E (∅ : Set Nat.Primes) → ℝ :=
    fun p => (p.1.deg : ℝ) * Real.log ‖(u p.1 : p.1.Completion)‖
  have hlog_u_sum : ∑ p : places E (∅ : Set Nat.Primes), log_u p = 0 := by
    have hprod_inf :
        ∏ w : InfinitePlace E, (Place.inf w).moduleCharacter (u (.inf w)) =
          Idele.moduleCharacter u := by
      rw [Idele.moduleCharacter_def]
      symm
      refine finprod_eq_prod_of_mulSupport_subset _ (s := Finset.univ.map
        ⟨Place.inf, fun _ _ h => Place.inf.inj h⟩) ?_ |>.trans (Finset.prod_map _ _ _)
      intro v hv
      cases v with
      | inf w => exact Finset.mem_map.mpr ⟨w, Finset.mem_univ w, rfl⟩
      | fin w =>
        exfalso; apply hv
        simp [Place.moduleCharacter_def, hu_fin w]
    rw [hu_mc] at hprod_inf
    have hlog1 := congrArg Real.log hprod_inf
    rw [Real.log_one, Real.log_prod fun w _ =>
      ((Place.inf w).moduleCharacter_pos (u (.inf w))).ne'] at hlog1
    rw [← Equiv.sum_comp eqvPl]
    refine (Finset.sum_congr rfl fun w _ => ?_).trans hlog1
    change ((Place.inf w).deg : ℝ) * Real.log ‖(u (.inf w) : (Place.inf w).Completion)‖ =
      Real.log ((Place.inf w).moduleCharacter (u (.inf w)))
    rw [Place.moduleCharacter_def, Real.log_pow]
  let v_u : V₀ := ⟨log_u, hlog_u_sum⟩
  let coeff := b.repr v_u
  let γ_unit : Eˣ := ∏ i : I_set, (unitOfIdx i).toMul.1 ^ (⌊coeff i⌋)
  let u' : Idele E := u * (Idele.diag γ_unit)⁻¹
  have hu'_mc : u' ∈ IdeleNormOne E := by
    change Idele.moduleCharacter (u * (Idele.diag γ_unit)⁻¹) = 1
    rw [map_mul, map_inv, hu_mc, Idele.moduleCharacter_diag, inv_one, mul_one]
  refine ⟨γ_unit, hu'_mc, fun v => ?_⟩
  cases v with
  | fin w =>
    have hγ_fin : ‖(Idele.diag γ_unit (.fin w) : (Place.fin w).Completion)‖ = 1 := by
      dsimp only [γ_unit]
      rw [map_prod]
      have hval : ∀ i : I_set,
          ‖((Idele.diag ((unitOfIdx i).toMul.1 ^ ⌊coeff i⌋)) (.fin w) :
            (Place.fin w).Completion)‖ = 1 := by
        intro i
        rw [map_zpow, Idele.zpow_apply, Units.val_zpow_eq_zpow_val, norm_zpow,
          Idele.diag_apply_val, Place.norm_algebraMap]
        change (w.abv (((unitOfIdx i).toMul.1 : E))) ^ ⌊coeff i⌋ = 1
        rw [(unitOfIdx i).toMul.2 w (Set.notMem_empty _), one_zpow]
      have hprod_val :
          ((∏ i : I_set, Idele.diag ((unitOfIdx i).toMul.1 ^ ⌊coeff i⌋)) (.fin w) :
            (Place.fin w).Completion) =
          ∏ i : I_set, ((Idele.diag ((unitOfIdx i).toMul.1 ^ ⌊coeff i⌋) (.fin w)) :
            (Place.fin w).Completion) := by
        rw [Idele.prod_apply, Units.coe_prod]
      rw [hprod_val, norm_prod]
      exact Finset.prod_eq_one fun i _ => hval i
    change ‖((u (.fin w)) * (Idele.diag γ_unit (.fin w))⁻¹ :
      (Place.fin w).Completion)‖ ∈ Set.Icc 1 1
    rw [norm_mul, Units.val_inv_eq_inv_val, norm_inv, hu_fin w, hγ_fin, inv_one, mul_one]
    exact ⟨le_rfl, le_rfl⟩
  | inf w =>
    change ‖(u' (.inf w) : (Place.inf w).Completion)‖ ∈
      Set.Icc (Real.exp (-R_max)) (Real.exp R_max)
    have hpos_u' : 0 < ‖(u' (.inf w) : (Place.inf w).Completion)‖ :=
      norm_pos_iff.mpr (u' (.inf w)).ne_zero
    rw [Set.mem_Icc, ← Real.exp_log hpos_u', Real.exp_le_exp, Real.exp_le_exp]
    have hlog_u' :
        ((Place.inf w).deg : ℝ) * Real.log ‖(u' (.inf w) : (Place.inf w).Completion)‖ =
          ∑ i : I_set, Int.fract (coeff i) *
            SUnits.logMap (unitOfIdx i) (eqvPl w) := by
      have hv_repr := congrFun (congrArg Subtype.val (b.sum_repr v_u)) (eqvPl w)
      have hb_eval : ∀ i : I_set, (b i).1 (eqvPl w) =
          SUnits.logMap (unitOfIdx i) (eqvPl w) := by
        intro i
        have hbi : b i = (i : V₀) := by simp [b, Module.Basis.mk_apply]
        rw [hbi, ← hunitOfIdx i]
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, hb_eval] at hv_repr
      have hγ_log :
          ((Place.inf w).deg : ℝ) *
            Real.log ‖(Idele.diag γ_unit (.inf w) : (Place.inf w).Completion)‖ =
          ∑ i : I_set, (⌊coeff i⌋ : ℝ) * SUnits.logMap (unitOfIdx i) (eqvPl w) := by
        dsimp only [γ_unit]
        rw [map_prod, Idele.prod_apply, Units.coe_prod, norm_prod,
          Real.log_prod fun i _ => norm_ne_zero_iff.mpr ((Idele.diag _) (.inf w)).ne_zero,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_zpow, Idele.zpow_apply, Units.val_zpow_eq_zpow_val, norm_zpow,
          Real.log_zpow, Idele.diag_apply_val, Place.norm_algebraMap]
        change ((Place.inf w).deg : ℝ) *
          ((⌊coeff i⌋ : ℝ) * Real.log ((Place.inf w).abv ((unitOfIdx i).toMul.1 : E))) =
          (⌊coeff i⌋ : ℝ) *
            (((Place.inf w).deg : ℝ) * Real.log ((Place.inf w).abv ((unitOfIdx i).toMul.1 : E)))
        ring
      change ((Place.inf w).deg : ℝ) *
        Real.log ‖((u (.inf w)) * (Idele.diag γ_unit (.inf w))⁻¹ :
          (Place.inf w).Completion)‖ = _
      rw [norm_mul, Units.val_inv_eq_inv_val, norm_inv,
        Real.log_mul (norm_ne_zero_iff.mpr (u (.inf w)).ne_zero)
          (inv_ne_zero (norm_ne_zero_iff.mpr ((Idele.diag γ_unit) (.inf w)).ne_zero)),
        Real.log_inv, mul_add, mul_neg]
      change v_u.1 (eqvPl w) - _ = _
      rw [← hv_repr, hγ_log, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hfr : coeff i - (⌊coeff i⌋ : ℝ) = Int.fract (coeff i) := by
        linarith [Int.fract_add_floor (coeff i)]
      rw [← sub_mul, hfr]
    have habs_le :
        |Real.log ‖(u' (.inf w) : (Place.inf w).Completion)‖| ≤ R_max := by
      have hd_ge1 : (1 : ℝ) ≤ ((Place.inf w).deg : ℝ) := by
        exact_mod_cast (Place.inf w).deg_pos
      calc
        |Real.log ‖(u' (.inf w) : (Place.inf w).Completion)‖|
          ≤ ((Place.inf w).deg : ℝ) *
              |Real.log ‖(u' (.inf w) : (Place.inf w).Completion)‖| :=
            le_mul_of_one_le_left (abs_nonneg _) hd_ge1
        _ = |((Place.inf w).deg : ℝ) *
              Real.log ‖(u' (.inf w) : (Place.inf w).Completion)‖| := by
            rw [abs_mul, abs_of_nonneg (zero_le_one.trans hd_ge1)]
        _ = |∑ i : I_set, Int.fract (coeff i) *
              SUnits.logMap (unitOfIdx i) (eqvPl w)| := by rw [hlog_u']
        _ ≤ ∑ i : I_set, |Int.fract (coeff i) *
              SUnits.logMap (unitOfIdx i) (eqvPl w)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : I_set, |SUnits.logMap (unitOfIdx i) (eqvPl w)| := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul, abs_of_nonneg (Int.fract_nonneg _)]
            exact mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le
        _ ≤ ∑ i : I_set, ∑ w' : InfinitePlace E,
              |SUnits.logMap (unitOfIdx i) (eqvPl w')| := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact Finset.single_le_sum (f := fun w' : InfinitePlace E => |SUnits.logMap (unitOfIdx i) (eqvPl w')|) (fun _ _ => abs_nonneg _) (Finset.mem_univ w)
        _ ≤ R_max := by dsimp only [R_max]; linarith
    exact ⟨neg_le_of_abs_le habs_le, le_of_abs_le habs_le⟩

lemma exists_compact_cov_ideleNormOne (E : Type*) [Field E] [NumberField E] :
    ∃ C : Set (IdeleNormOne E), IsCompact C ∧
      ∀ x : IdeleNormOne E, ∃ c ∈ C, c⁻¹ * x ∈ principalNormOne E := by
  let w₀ : InfinitePlace E := Classical.arbitrary (InfinitePlace E)
  have hd₀_pos : (0 : ℝ) < ((Place.inf w₀).deg : ℝ) := Nat.cast_pos.mpr (Place.inf w₀).deg_pos
  choose g₀ hg₀ using (Idele.classMap_surjective (K := E))
  let scaleInf (c : ℝ) (hc : 0 < c) : Idele E :=
    Idele.single (.inf w₀)
      (Units.map (algebraMap ℝ (Place.inf w₀).Completion).toMonoidHom
        (Units.mk0 (c ^ (-(1 / ((Place.inf w₀).deg : ℝ)))) (Real.rpow_pos_of_pos hc _).ne'))
  have hscale_mc (c : ℝ) (hc : 0 < c) : Idele.moduleCharacter (scaleInf c hc) = c⁻¹ := by
    dsimp only [scaleInf]
    rw [Idele.moduleCharacter_single, Place.moduleCharacter_def]
    change ‖algebraMap ℝ (Place.inf w₀).Completion (c ^ (-(1 / ((Place.inf w₀).deg : ℝ))))‖ ^
      (Place.inf w₀).deg = c⁻¹
    rw [norm_algebraMap', Real.norm_of_nonneg (Real.rpow_pos_of_pos hc _).le,
      ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    have hexp : -(1 / ((Place.inf w₀).deg : ℝ)) * ((Place.inf w₀).deg : ℝ) = -1 := by
      have hne : ((Place.inf w₀).deg : ℝ) ≠ 0 := hd₀_pos.ne'
      field_simp [hne]
    rw [hexp, Real.rpow_neg_one]
  have hscale_lvl (c : ℝ) (hc : 0 < c) : scaleInf c hc ∈ Idele.level (K := E) ∅ := by
    dsimp only [scaleInf]
    rw [Idele.single_mem_level]
    simp
  let repClass (cl : ClassGroup (𝓞 E)) : IdeleNormOne E :=
    ⟨g₀ cl * scaleInf (Idele.moduleCharacter (g₀ cl)) (Idele.moduleCharacter_pos (g₀ cl)), by
      change Idele.moduleCharacter _ = 1
      rw [map_mul, hscale_mc _ (Idele.moduleCharacter_pos (g₀ cl)),
        mul_inv_cancel₀ (Idele.moduleCharacter_pos (g₀ cl)).ne']⟩
  have hrep_cl (cl : ClassGroup (𝓞 E)) : Idele.classMap (repClass cl).1 = cl := by
    change Idele.classMap (g₀ cl * _) = cl
    rw [map_mul, hg₀ cl]
    have hker : scaleInf (Idele.moduleCharacter (g₀ cl)) (Idele.moduleCharacter_pos (g₀ cl)) ∈
        (Idele.classMap (K := E)).ker := by
      rw [Idele.ker_classMap]
      exact Subgroup.mem_sup_left
        (hscale_lvl (Idele.moduleCharacter (g₀ cl)) (Idele.moduleCharacter_pos (g₀ cl)))
    have h1 : Idele.classMap
        (scaleInf (Idele.moduleCharacter (g₀ cl)) (Idele.moduleCharacter_pos (g₀ cl))) = 1 := hker
    change cl * Idele.classMap
      (scaleInf (Idele.moduleCharacter (g₀ cl)) (Idele.moduleCharacter_pos (g₀ cl))) = cl
    rw [h1, mul_one]
  obtain ⟨K_norm1, hK1_cpt, hK1_cov⟩ := exists_ideleNormOne_unitShell E
  let C_tot : Set (IdeleNormOne E) :=
    ⋃ cl : ClassGroup (𝓞 E), (fun u : IdeleNormOne E => repClass cl * u) '' K_norm1
  have hC_cpt : IsCompact C_tot :=
    isCompact_iUnion fun cl => hK1_cpt.image (continuous_const.mul continuous_id)
  refine ⟨C_tot, hC_cpt, fun x => ?_⟩
  let cl := Idele.classMap x.1
  have hker : ((repClass cl).1)⁻¹ * x.1 ∈ (Idele.classMap (K := E)).ker := by
    change Idele.classMap (((repClass cl).1)⁻¹ * x.1) = 1
    rw [map_mul, map_inv, hrep_cl cl, inv_mul_cancel]
  rw [Idele.ker_classMap, Subgroup.mem_sup] at hker
  obtain ⟨u, hu_lvl, _, ⟨α, rfl⟩, huα⟩ := hker
  have hx_split : x.1 = (repClass cl).1 * u * Idele.diag α := by
    calc
      x.1 = (repClass cl).1 * (((repClass cl).1)⁻¹ * x.1) :=
        (mul_inv_cancel_left (repClass cl).1 x.1).symm
      _ = (repClass cl).1 * (u * Idele.diag α) := by rw [huα]
      _ = (repClass cl).1 * u * Idele.diag α := (mul_assoc _ _ _).symm
  have hu_mc : Idele.moduleCharacter u = 1 := by
    have hx_mc : Idele.moduleCharacter x.1 = 1 := x.2
    rw [hx_split, map_mul, map_mul, (repClass cl).2, Idele.moduleCharacter_diag,
      one_mul, mul_one] at hx_mc
    exact hx_mc
  obtain ⟨γ_unit, hu'_mc, hu'_shell⟩ := hK1_cov u hu_lvl hu_mc
  refine ⟨repClass cl * ⟨u * (Idele.diag γ_unit)⁻¹, hu'_mc⟩,
    Set.mem_iUnion.mpr ⟨cl, ⟨u * (Idele.diag γ_unit)⁻¹, hu'_mc⟩, hu'_shell, rfl⟩,
    γ_unit * α, ?_⟩
  apply Subtype.ext
  change Idele.diag (γ_unit * α) = ((repClass cl).1 * (u * (Idele.diag γ_unit)⁻¹))⁻¹ * x.1
  rw [hx_split, map_mul]
  group

instance compactSpace_ideleNormOne_quot (E : Type*) [Field E] [NumberField E] :
    CompactSpace (IdeleNormOne E ⧸ principalNormOne E) := by
  obtain ⟨C, hC_cpt, hC_cov⟩ := exists_compact_cov_ideleNormOne E
  have hsurj : (QuotientGroup.mk : IdeleNormOne E → IdeleNormOne E ⧸ principalNormOne E) '' C =
      Set.univ := by
    refine Set.eq_univ_of_forall fun q => ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨c, hcC, hcx⟩ := hC_cov x
    exact ⟨c, hcC, QuotientGroup.eq.mpr hcx⟩
  exact ⟨hsurj ▸ hC_cpt.image QuotientGroup.continuous_mk⟩

end NormOneIdeleCompactness

end TruthMines.Core.NumberTheory.Arith
