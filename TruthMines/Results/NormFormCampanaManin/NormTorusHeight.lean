module

public import TruthMines.Core.NumberTheory.Campana.Powerful
public import TruthMines.Core.Analysis.FiniteProductSum
public import TruthMines.Core.NumberTheory.Arith.Adele.Global
public import TruthMines.Core.NumberTheory.Arith.Place.Budget
public import TruthMines.Core.NumberTheory.Arith.Thesis.Growth
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.Trace.Basic
public import TruthMines.Results.NormFormCampanaManin.Statement.NormTorusHeight

/-!
# Auxiliary Lemmas and Height Comparisons for Anisotropic Norm-Form Tori

Remaining lemmas and height-comparison theorems extracted from `NormTorusHeight.lean`.
-/

open Finset Filter Topology NumberField
open scoped Classical BigOperators
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith

@[expose] public noncomputable section

namespace TruthMines.Results.NormFormCampanaManin

attribute [local instance] Place.Above.algebra Place.Above.finite

section NormFormAndTorus

variable {K E ι : Type*} [Field K] [Field E] [Algebra K E] [Fintype ι]

@[simp]
lemma evalBasis_symm_apply (ω : Module.Basis ι K E) (α : E) :
    (evalBasis ω).symm α = ω.repr α := rfl

lemma normForm_smul [FiniteDimensional K E] (ω : Module.Basis ι K E) (c : K) (x : ι → K) :
    normForm ω (c • x) = c ^ Module.finrank K E * normForm ω x := by
  rw [normForm, LinearEquiv.map_smul, Algebra.smul_def, map_mul, Algebra.norm_algebraMap]
  rfl

end NormFormAndTorus

section NumberFieldLemmas

variable {K E ι : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
  [Algebra K E] [Fintype ι]

omit [NumberField K] [NumberField E] in
lemma mul_eq_sum_mulCoeff (ω : Module.Basis ι K E) (i j : ι) :
    ω i * ω j = ∑ k : ι, mulCoeff ω i j k • ω k :=
  (ω.sum_repr (ω i * ω j)).symm

omit [NumberField K] [NumberField E] in

lemma gal_eq_sum_galCoeff (ω : Module.Basis ι K E) (g : Gal(E/K)) (i : ι) :
    g (ω i) = ∑ k : ι, galCoeff ω g i k • ω k :=
  (ω.sum_repr (g (ω i))).symm

omit [NumberField K] [NumberField E] in

lemma one_eq_sum_oneCoeff (ω : Module.Basis ι K E) :
    (1 : E) = ∑ k : ι, oneCoeff ω k • ω k :=
  (ω.sum_repr 1).symm

@[simp]
lemma mem_badBasisFinPlaces (ω : Module.Basis ι K E) (v : FinPlace K) :
    v ∈ badBasisFinPlaces ω ↔ ¬ IsGoodBasisPlace ω v := by
  simp [badBasisFinPlaces]

lemma finite_badBasisPlaces (ω : Module.Basis ι K E) : (badBasisPlaces ω).Finite :=
  Place.finite_isInf.union ((badBasisFinPlaces ω).finite_toSet.image Place.fin)

@[simp]
lemma fin_mem_badBasisPlaces_iff (ω : Module.Basis ι K E) (v : FinPlace K) :
    Place.fin v ∈ badBasisPlaces ω ↔ v ∈ badBasisFinPlaces ω := by
  simp [badBasisPlaces, Place.not_isInf_fin, Place.fin_injective.eq_iff]


attribute [local instance] Place.Above.algebra Place.Above.finite

lemma localBasisEquiv_symm_eq (ω : Module.Basis ι K E) (v : Place K)
    (y : (w : Place.Above (algebraMap K E) v) → w.1.Completion) :
    (localBasisEquiv ω v).symm y = localReprBasis ω v y := by
  obtain ⟨x, rfl⟩ := (localBasisEquiv ω v).surjective y
  rw [LinearEquiv.symm_apply_apply]
  exact (localReprBasis_localEvalBasis ω v x).symm

lemma localBasisEquiv_symm_one (ω : Module.Basis ι K E) (v : Place K) :
    (localBasisEquiv ω v).symm 1 = fun k => algebraMap K v.Completion (oneCoeff ω k) := by
  apply (localBasisEquiv ω v).injective
  rw [LinearEquiv.apply_symm_apply]
  ext w
  rw [localBasisEquiv_algebraMap, evalBasis_apply, ← one_eq_sum_oneCoeff ω, map_one]
  rfl

lemma localBasisEquiv_symm_mul (ω : Module.Basis ι K E) (v : Place K)
    (y z : (w : Place.Above (algebraMap K E) v) → w.1.Completion) :
    (localBasisEquiv ω v).symm (fun w => y w * z w) =
      fun k => ∑ i : ι, ∑ j : ι,
        algebraMap K v.Completion (mulCoeff ω i j k) *
          (localBasisEquiv ω v).symm y i * (localBasisEquiv ω v).symm z j := by
  set x := (localBasisEquiv ω v).symm y
  set u := (localBasisEquiv ω v).symm z
  have hy : y = localBasisEquiv ω v x := (LinearEquiv.apply_symm_apply _ y).symm
  have hz : z = localBasisEquiv ω v u := (LinearEquiv.apply_symm_apply _ z).symm
  apply (localBasisEquiv ω v).injective
  rw [LinearEquiv.apply_symm_apply]
  ext w
  rw [hy, hz, localBasisEquiv_apply, localBasisEquiv_apply, localBasisEquiv_apply, sum_mul]
  have hswap :
      (∑ k : ι, Place.map (algebraMap K E) w.2
        (∑ i : ι, ∑ j : ι, algebraMap K v.Completion (mulCoeff ω i j k) * x i * u j) *
        algebraMap E w.1.Completion (ω k)) =
      ∑ i : ι, ∑ j : ι, Place.map (algebraMap K E) w.2 (x i) *
        Place.map (algebraMap K E) w.2 (u j) *
        (∑ k : ι, algebraMap E w.1.Completion (mulCoeff ω i j k • ω k)) := by
    simp_rw [map_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [map_mul, map_mul, Place.map_algebraMap, Algebra.smul_def, map_mul]
    ring
  rw [hswap]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← map_sum, ← mul_eq_sum_mulCoeff ω i j, map_mul]
  ring

lemma localBasisEquiv_symm_galois (ω : Module.Basis ι K E) (v : Place K) (g : Gal(E/K))
    (y : (w : Place.Above (algebraMap K E) v) → w.1.Completion) :
    (localBasisEquiv ω v).symm
      (fun w => Place.map (g : E →+* E)
        (show w.1.comap (g : E →+* E) = (g⁻¹ • w).1 from rfl) (y (g⁻¹ • w))) =
      fun k => ∑ i : ι,
        algebraMap K v.Completion (galCoeff ω g i k) * (localBasisEquiv ω v).symm y i := by
  set x := (localBasisEquiv ω v).symm y
  have hy : y = localBasisEquiv ω v x := (LinearEquiv.apply_symm_apply _ y).symm
  apply (localBasisEquiv ω v).injective
  rw [LinearEquiv.apply_symm_apply]
  ext w
  rw [hy, localBasisEquiv_apply, localBasisEquiv_apply, map_sum]
  have hgal (i : ι) :
      Place.map (g : E →+* E) (show w.1.comap (g : E →+* E) = (g⁻¹ • w).1 from rfl)
        (Place.map (algebraMap K E) (g⁻¹ • w).2 (x i) *
          algebraMap E (g⁻¹ • w).1.Completion (ω i)) =
      Place.map (algebraMap K E) w.2 (x i) *
        ∑ k : ι, algebraMap E w.1.Completion (galCoeff ω g i k • ω k) := by
    rw [map_mul, Place.map_algebraMap, ← Place.map_comp_apply]
    have hcomp : (g : E →+* E).comp (algebraMap K E) = algebraMap K E := RingHom.ext g.commutes
    have hcongr : ∀ (f : K →+* E) (hf : w.1.comap f = v), f = algebraMap K E →
        Place.map f hf (x i) = Place.map (algebraMap K E) w.2 (x i) := by
      rintro _ _ rfl; rfl
    rw [hcongr _ _ hcomp]
    change Place.map (algebraMap K E) w.2 (x i) * algebraMap E w.1.Completion (g (ω i)) = _
    rw [gal_eq_sum_galCoeff ω g i, map_sum]
  simp_rw [hgal, mul_sum, map_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, Place.map_algebraMap, Algebra.smul_def, map_mul]
  ring

lemma continuous_localBasisEquiv_symm (ω : Module.Basis ι K E) (v : Place K) :
    Continuous (localBasisEquiv ω v).symm :=
  (localBasisEquiv ω v).symm.toLinearMap.continuous_of_finiteDimensional




variable {K E ι : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
  [Algebra K E] [Fintype ι]

lemma continuous_finset_sup'_real {X α : Type*} [TopologicalSpace X] {s : Finset α}
    (hs : s.Nonempty) {f : α → X → ℝ} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x => s.sup' hs (fun a => f a x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa only [sup'_singleton] using hf a (mem_singleton_self a)
  | cons a t hat hne ih =>
    simp only [sup'_cons hne]
    exact (hf a (mem_cons_self a t)).max (ih fun b hb => hf b (mem_cons_of_mem hb))

lemma localToricHeightLocal_mul_le (v : Place K)
    (tv uv : (w : Place.Above (algebraMap K E) v) → w.1.Completionˣ) :
    localToricHeightLocal K E v (fun w => tv w * uv w) ≤
      localToricHeightLocal K E v tv * localToricHeightLocal K E v uv := by
  unfold localToricHeightLocal
  dsimp only
  set Mt := univ.sup' univ_nonempty fun w : Place.Above (algebraMap K E) v =>
    ‖(tv w : w.1.Completion)‖
  set Mu := univ.sup' univ_nonempty fun w : Place.Above (algebraMap K E) v =>
    ‖(uv w : w.1.Completion)‖
  have hMt0 : 0 ≤ Mt := by
    let w₀ : Place.Above (algebraMap K E) v := Classical.arbitrary _
    exact (norm_nonneg _).trans (le_sup' (fun w : Place.Above (algebraMap K E) v =>
      ‖(tv w : w.1.Completion)‖) (mem_univ w₀))
  have hsup :
      (univ.sup' univ_nonempty fun w : Place.Above (algebraMap K E) v =>
        ‖((tv w * uv w : w.1.Completionˣ) : w.1.Completion)‖) ≤ Mt * Mu := by
    refine sup'_le univ_nonempty _ fun w _ => ?_
    rw [Units.val_mul, norm_mul]
    exact mul_le_mul
      (le_sup' (fun z : Place.Above (algebraMap K E) v => ‖(tv z : z.1.Completion)‖) (mem_univ w))
      (le_sup' (fun z : Place.Above (algebraMap K E) v => ‖(uv z : z.1.Completion)‖) (mem_univ w))
      (norm_nonneg _) hMt0
  have hden :
      (∏ w : Place.Above (algebraMap K E) v,
        w.1.moduleCharacter ((tv w * uv w : w.1.Completionˣ) : w.1.Completion)) =
      (∏ w : Place.Above (algebraMap K E) v, w.1.moduleCharacter (tv w)) *
        ∏ w : Place.Above (algebraMap K E) v, w.1.moduleCharacter (uv w) := by
    simp_rw [Units.val_mul, map_mul]
    exact prod_mul_distrib
  have hden_pos :
      0 < (∏ w : Place.Above (algebraMap K E) v, w.1.moduleCharacter (tv w)) *
        ∏ w : Place.Above (algebraMap K E) v, w.1.moduleCharacter (uv w) :=
    mul_pos (prod_pos fun w _ => pow_pos (norm_pos_iff.mpr (tv w).ne_zero) _)
      (prod_pos fun w _ => pow_pos (norm_pos_iff.mpr (uv w).ne_zero) _)
  rw [hden, ← mul_div_mul_comm]
  refine div_le_div_of_nonneg_right ?_ hden_pos.le
  rw [← mul_pow]
  exact pow_le_pow_left₀
    (by
      let w₀ : Place.Above (algebraMap K E) v := Classical.arbitrary _
      exact (norm_nonneg _).trans (le_sup' (fun w : Place.Above (algebraMap K E) v =>
        ‖((tv w * uv w : w.1.Completionˣ) : w.1.Completion)‖) (mem_univ w₀)))
    hsup _

lemma localToricHeightLocal_mul_of_norm_eq_one (v : Place K)
    {tv : (w : Place.Above (algebraMap K E) v) → w.1.Completionˣ}
    (h : ∀ w : Place.Above (algebraMap K E) v, ‖(tv w : w.1.Completion)‖ = 1)
    (uv : (w : Place.Above (algebraMap K E) v) → w.1.Completionˣ) :
    localToricHeightLocal K E v (fun w => tv w * uv w) =
      localToricHeightLocal K E v uv := by
  apply le_antisymm
  · calc
      localToricHeightLocal K E v (fun w => tv w * uv w) ≤
          localToricHeightLocal K E v tv * localToricHeightLocal K E v uv :=
        localToricHeightLocal_mul_le v tv uv
      _ = localToricHeightLocal K E v uv := by
        rw [localToricHeightLocal_eq_one_of_norm_eq_one v h, one_mul]
  · calc
      localToricHeightLocal K E v uv =
          localToricHeightLocal K E v (fun w => (tv w)⁻¹ * (tv w * uv w)) := by
        have hfn : uv = fun w => (tv w)⁻¹ * (tv w * uv w) :=
          funext fun w => (inv_mul_cancel_left (tv w) (uv w)).symm
        exact congrArg (localToricHeightLocal K E v) hfn
      _ ≤ localToricHeightLocal K E v (fun w => (tv w)⁻¹) *
            localToricHeightLocal K E v (fun w => tv w * uv w) :=
        localToricHeightLocal_mul_le v (fun w => (tv w)⁻¹) (fun w => tv w * uv w)
      _ = localToricHeightLocal K E v (fun w => tv w * uv w) := by
        have hinv : ∀ w : Place.Above (algebraMap K E) v,
            ‖(((tv w)⁻¹ : w.1.Completionˣ) : w.1.Completion)‖ = 1 := by
          intro w
          rw [Units.val_inv_eq_inv_val, norm_inv, h w, inv_one]
        rw [localToricHeightLocal_eq_one_of_norm_eq_one v hinv, one_mul]

lemma ultrametric_norm_sum_le {V α : Type*} [SeminormedAddCommGroup V] [IsUltrametricDist V]
    (s : Finset α) (f : α → V) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ a ∈ s, ‖f a‖ ≤ C) :
    ‖∑ a ∈ s, f a‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a t hat ih =>
    rw [sum_insert hat]
    exact (IsUltrametricDist.norm_add_le_max (f a) (∑ b ∈ t, f b)).trans
      (max_le (hf a (mem_insert_self a t))
        (ih fun b hb => hf b (mem_insert_of_mem hb)))

lemma localWeilHeightLocal_pos (ω : Module.Basis ι K E) (v : FinPlace K)
    (tv : (w : Place.Above (algebraMap K E) (.fin v)) → w.1.Completionˣ) :
    0 < localWeilHeightLocal ω v tv := by
  unfold localWeilHeightLocal
  have hval_ne : (fun w : Place.Above (algebraMap K E) (.fin v) =>
      (tv w : w.1.Completion)) ≠ 0 := by
    let w₀ : Place.Above (algebraMap K E) (.fin v) := Classical.arbitrary _
    intro h0
    exact (tv w₀).ne_zero (congrFun h0 w₀)
  have hcoord_ne : (localBasisEquiv ω (.fin v)).symm
      (fun w => (tv w : w.1.Completion)) ≠ 0 :=
    (LinearEquiv.map_ne_zero_iff (localBasisEquiv ω (.fin v)).symm).mpr hval_ne
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hcoord_ne
  have hsup_pos : 0 < univ.sup' (basis_univ_nonempty ω) fun i : ι =>
      ‖(localBasisEquiv ω (.fin v)).symm (fun w => (tv w : w.1.Completion)) i‖ :=
    (norm_pos_iff.mpr hi₀).trans_le
      (le_sup' (fun i : ι =>
        ‖(localBasisEquiv ω (.fin v)).symm (fun w => (tv w : w.1.Completion)) i‖)
        (mem_univ i₀))
  exact div_pos (pow_pos hsup_pos _)
    (prod_pos fun w _ => pow_pos (norm_pos_iff.mpr (tv w).ne_zero) _)

lemma continuous_localWeilHeightLocal (ω : Module.Basis ι K E) (v : FinPlace K) :
    Continuous (localWeilHeightLocal ω v) := by
  unfold localWeilHeightLocal
  have hval : Continuous (fun tv : (w : Place.Above (algebraMap K E) (.fin v)) → w.1.Completionˣ =>
      (fun w => (tv w : w.1.Completion))) :=
    continuous_pi fun w => Units.continuous_val.comp (continuous_apply w)
  have hcoord : Continuous (fun tv :
      (w : Place.Above (algebraMap K E) (.fin v)) → w.1.Completionˣ =>
      (localBasisEquiv ω (.fin v)).symm (fun w => (tv w : w.1.Completion))) :=
    (continuous_localBasisEquiv_symm ω (.fin v)).comp hval
  refine Continuous.div ?_ ?_ ?_
  · exact (continuous_finset_sup'_real (basis_univ_nonempty ω) fun i _ =>
      continuous_norm.comp ((continuous_apply i).comp hcoord)).pow _
  · exact continuous_finsetProd _ fun w _ =>
      (Place.continuous_moduleCharacter w.1).comp (Units.continuous_val.comp (continuous_apply w))
  · intro tv
    exact (prod_pos fun w _ => pow_pos (norm_pos_iff.mpr (tv w).ne_zero) _).ne'

/-- Submultiplicativity `H'_v(x · y) ≤ H'_v(x) H'_v(y)` outside `badBasisFinPlaces ω`
(Streeter Lemma 4.13). -/
lemma localWeilHeightLocal_mul_le (ω : Module.Basis ι K E) (v : FinPlace K)
    (hv : IsGoodBasisPlace ω v)
    (tv uv : (w : Place.Above (algebraMap K E) (.fin v)) → w.1.Completionˣ) :
    localWeilHeightLocal ω v (fun w => tv w * uv w) ≤
      localWeilHeightLocal ω v tv * localWeilHeightLocal ω v uv := by
  unfold localWeilHeightLocal
  dsimp only
  set xt := (localBasisEquiv ω (.fin v)).symm (fun w => (tv w : w.1.Completion))
  set xu := (localBasisEquiv ω (.fin v)).symm (fun w => (uv w : w.1.Completion))
  set Mt := univ.sup' (basis_univ_nonempty ω) fun i : ι => ‖xt i‖
  set Mu := univ.sup' (basis_univ_nonempty ω) fun i : ι => ‖xu i‖
  have hMt0 : 0 ≤ Mt := by
    obtain ⟨i₀, hi₀⟩ := basis_univ_nonempty ω
    exact (norm_nonneg _).trans (le_sup' (fun i : ι => ‖xt i‖) hi₀)
  have hMu0 : 0 ≤ Mu := by
    obtain ⟨i₀, hi₀⟩ := basis_univ_nonempty ω
    exact (norm_nonneg _).trans (le_sup' (fun i : ι => ‖xu i‖) hi₀)
  have hsup :
      (univ.sup' (basis_univ_nonempty ω) fun k : ι =>
        ‖(localBasisEquiv ω (.fin v)).symm
          (fun w => ((tv w * uv w : w.1.Completionˣ) : w.1.Completion)) k‖) ≤
      Mt * Mu := by
    refine sup'_le (basis_univ_nonempty ω) _ fun k _ => ?_
    have hmul := congrFun (localBasisEquiv_symm_mul ω (.fin v)
      (fun w => (tv w : w.1.Completion)) (fun w => (uv w : w.1.Completion))) k
    simp only [Units.val_mul]
    rw [hmul]
    refine ultrametric_norm_sum_le univ _ (mul_nonneg hMt0 hMu0) fun i _ => ?_
    refine ultrametric_norm_sum_le univ _ (mul_nonneg hMt0 hMu0) fun j _ => ?_
    rw [norm_mul, norm_mul, Place.norm_algebraMap, Place.abv_fin]
    calc
      v.abv (mulCoeff ω i j k) * ‖xt i‖ * ‖xu j‖ ≤ 1 * Mt * Mu := by
        have h1 : v.abv (mulCoeff ω i j k) * ‖xt i‖ ≤ 1 * Mt :=
          mul_le_mul (hv.1 i j k) (le_sup' (fun a : ι => ‖xt a‖) (mem_univ i))
            (norm_nonneg _) zero_le_one
        exact mul_le_mul h1 (le_sup' (fun a : ι => ‖xu a‖) (mem_univ j))
          (norm_nonneg _) (by linarith)
      _ = Mt * Mu := by ring
  have hden :
      (∏ w : Place.Above (algebraMap K E) (.fin v),
        w.1.moduleCharacter ((tv w * uv w : w.1.Completionˣ) : w.1.Completion)) =
      (∏ w : Place.Above (algebraMap K E) (.fin v), w.1.moduleCharacter (tv w)) *
        ∏ w : Place.Above (algebraMap K E) (.fin v), w.1.moduleCharacter (uv w) := by
    simp_rw [Units.val_mul, map_mul]
    exact prod_mul_distrib
  have hden_pos :
      0 < (∏ w : Place.Above (algebraMap K E) (.fin v), w.1.moduleCharacter (tv w)) *
        ∏ w : Place.Above (algebraMap K E) (.fin v), w.1.moduleCharacter (uv w) :=
    mul_pos (prod_pos fun w _ => pow_pos (norm_pos_iff.mpr (tv w).ne_zero) _)
      (prod_pos fun w _ => pow_pos (norm_pos_iff.mpr (uv w).ne_zero) _)
  rw [hden, ← mul_div_mul_comm]
  refine div_le_div_of_nonneg_right ?_ hden_pos.le
  rw [← mul_pow]
  obtain ⟨i₀, hi₀⟩ := basis_univ_nonempty ω
  exact pow_le_pow_left₀
    ((norm_nonneg _).trans (le_sup' (fun k : ι =>
      ‖(localBasisEquiv ω (.fin v)).symm
        (fun w => ((tv w * uv w : w.1.Completionˣ) : w.1.Completion)) k‖) hi₀))
    hsup _

lemma localWeilHeightLocal_one (ω : Module.Basis ι K E) (v : FinPlace K)
    (hv : IsGoodBasisPlace ω v) :
    localWeilHeightLocal ω v 1 = 1 := by
  have hle : localWeilHeightLocal ω v 1 ≤ 1 := by
    unfold localWeilHeightLocal
    have hone : (fun w : Place.Above (algebraMap K E) (.fin v) =>
        (((1 : (w : Place.Above (algebraMap K E) (.fin v)) → w.1.Completionˣ) w :
          w.1.Completionˣ) : w.1.Completion)) = 1 := rfl
    rw [hone, localBasisEquiv_symm_one]
    have hden1 : (∏ w : Place.Above (algebraMap K E) (.fin v),
        w.1.moduleCharacter (((1 : (w : Place.Above (algebraMap K E) (.fin v)) →
          w.1.Completionˣ) w : w.1.Completionˣ) : w.1.Completion)) = 1 := by
      simp [Place.moduleCharacter_def]
    rw [hden1, div_one]
    refine pow_le_one₀ ?_ ?_
    · obtain ⟨i₀, hi₀⟩ := basis_univ_nonempty ω
      exact (norm_nonneg _).trans (le_sup' (fun i : ι =>
        ‖algebraMap K (Place.fin v).Completion (oneCoeff ω i)‖) hi₀)
    · refine sup'_le (basis_univ_nonempty ω) _ fun k _ => ?_
      rw [Place.norm_algebraMap, Place.abv_fin]
      exact hv.2.2 k
  have hpos := localWeilHeightLocal_pos ω v 1
  have hsq : localWeilHeightLocal ω v 1 ≤
      localWeilHeightLocal ω v 1 * localWeilHeightLocal ω v 1 := by
    have hmul := localWeilHeightLocal_mul_le ω v hv 1 1
    have h11 : (fun w : Place.Above (algebraMap K E) (.fin v) =>
        (1 : w.1.Completionˣ) * 1) = 1 := by ext; simp
    simpa only [Pi.one_apply, h11] using hmul
  have hge : 1 ≤ localWeilHeightLocal ω v 1 := (le_mul_iff_one_le_right hpos).mp hsq
  exact le_antisymm hle hge

lemma localWeilHeightLocal_prod_le (ω : Module.Basis ι K E) (v : FinPlace K)
    (hv : IsGoodBasisPlace ω v) {α : Type*} (s : Finset α)
    (f : α → (w : Place.Above (algebraMap K E) (.fin v)) → w.1.Completionˣ) :
    localWeilHeightLocal ω v (∏ a ∈ s, f a) ≤
      ∏ a ∈ s, localWeilHeightLocal ω v (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [localWeilHeightLocal_one ω v hv]
  | insert a t hat ih =>
    rw [prod_insert hat, prod_insert hat]
    exact (localWeilHeightLocal_mul_le ω v hv (f a) (∏ b ∈ t, f b)).trans
      (mul_le_mul_of_nonneg_left ih (localWeilHeightLocal_pos ω v (f a)).le)

/-- Local Galois action on `∏_{w ∣ v} E_wˣ`. -/
def localGaloisAct (v : Place K) (g : Gal(E/K))
    (tv : (w : Place.Above (algebraMap K E) v) → w.1.Completionˣ) :
    (w : Place.Above (algebraMap K E) v) → w.1.Completionˣ :=
  fun w => Place.mapUnits (show w.1.comap (g : E →+* E) = (g⁻¹ • w).1 from rfl) (tv (g⁻¹ • w))

lemma localWeilHeightLocal_galois_le (ω : Module.Basis ι K E) (v : FinPlace K)
    (hv : IsGoodBasisPlace ω v) (g : Gal(E/K))
    (tv : (w : Place.Above (algebraMap K E) (.fin v)) → w.1.Completionˣ) :
    localWeilHeightLocal ω v (localGaloisAct (.fin v) g tv) ≤
      localWeilHeightLocal ω v tv := by
  unfold localWeilHeightLocal
  set xt := (localBasisEquiv ω (.fin v)).symm (fun w => (tv w : w.1.Completion))
  set Mt := univ.sup' (basis_univ_nonempty ω) fun i : ι => ‖xt i‖
  have hMt0 : 0 ≤ Mt := by
    obtain ⟨i₀, hi₀⟩ := basis_univ_nonempty ω
    exact (norm_nonneg _).trans (le_sup' (fun i : ι => ‖xt i‖) hi₀)
  have hsup :
      (univ.sup' (basis_univ_nonempty ω) fun k : ι =>
        ‖(localBasisEquiv ω (.fin v)).symm
          (fun w => (localGaloisAct (.fin v) g tv w : w.1.Completion)) k‖) ≤ Mt := by
    refine sup'_le (basis_univ_nonempty ω) _ fun k _ => ?_
    have hgal := congrFun (localBasisEquiv_symm_galois ω (.fin v) g
      (fun w => (tv w : w.1.Completion))) k
    change ‖(localBasisEquiv ω (.fin v)).symm
      (fun w => Place.map (g : E →+* E) _ ((tv (g⁻¹ • w) : (g⁻¹ • w).1.Completion))) k‖ ≤ Mt
    rw [hgal]
    refine ultrametric_norm_sum_le univ _ hMt0 fun i _ => ?_
    rw [norm_mul, Place.norm_algebraMap, Place.abv_fin]
    calc
      v.abv (galCoeff ω g i k) * ‖xt i‖ ≤ 1 * Mt :=
        mul_le_mul (hv.2.1 g i k) (le_sup' (fun a : ι => ‖xt a‖) (mem_univ i))
          (norm_nonneg _) zero_le_one
      _ = Mt := one_mul Mt
  have hden :
      (∏ w : Place.Above (algebraMap K E) (.fin v),
        w.1.moduleCharacter (localGaloisAct (.fin v) g tv w)) =
      ∏ w : Place.Above (algebraMap K E) (.fin v), w.1.moduleCharacter (tv w) := by
    refine Fintype.prod_equiv (MulAction.toPerm g⁻¹) _ _ fun w => ?_
    rw [Place.moduleCharacter_def, Place.moduleCharacter_def]
    have hnorm : ‖(localGaloisAct (.fin v) g tv w : w.1.Completion)‖ =
        ‖(tv (g⁻¹ • w) : (g⁻¹ • w).1.Completion)‖ :=
      Place.norm_mapUnits _ (tv (g⁻¹ • w))
    rw [hnorm]
    congr 1
    change w.1.deg = (g⁻¹ • w.1).deg
    exact (Place.deg_smul g⁻¹ w.1).symm
  have hden_pos : 0 < ∏ w : Place.Above (algebraMap K E) (.fin v), w.1.moduleCharacter (tv w) :=
    prod_pos fun w _ => pow_pos (norm_pos_iff.mpr (tv w).ne_zero) _
  rw [hden]
  refine div_le_div_of_nonneg_right ?_ hden_pos.le
  obtain ⟨i₀, hi₀⟩ := basis_univ_nonempty ω
  exact pow_le_pow_left₀
    ((norm_nonneg _).trans (le_sup' (fun k : ι =>
      ‖(localBasisEquiv ω (.fin v)).symm
        (fun w => (localGaloisAct (.fin v) g tv w : w.1.Completion)) k‖) hi₀))
    hsup _

/-- Lower bound `1 ≤ H'_v(tv)` for all `v ∉ badBasisFinPlaces ω` (Streeter Remark 4.7). -/
lemma one_le_localWeilHeightLocal [IsGalois K E] (ω : Module.Basis ι K E) (v : FinPlace K)
    (hv : IsGoodBasisPlace ω v)
    (tv : (w : Place.Above (algebraMap K E) (.fin v)) → w.1.Completionˣ) :
    1 ≤ localWeilHeightLocal ω v tv := by
  let Nv : (Place.fin v).Completionˣ :=
    ∏ z : Place.Above (algebraMap K E) (.fin v), Place.normMap z.2 (tv z)
  have hprod : (∏ g : Gal(E/K), localGaloisAct (.fin v) g tv) =
      fun w => Place.mapUnits w.2 Nv * 1 := by
    funext w
    rw [Finset.prod_apply, mul_one]
    exact (Place.mapUnits_prod_normMap w tv).symm
  have h1 : 1 ≤ localWeilHeightLocal ω v tv ^ Fintype.card Gal(E/K) := by
    calc
      (1 : ℝ) = localWeilHeightLocal ω v 1 := (localWeilHeightLocal_one ω v hv).symm
      _ = localWeilHeightLocal ω v (fun w => Place.mapUnits w.2 Nv * 1) :=
        (localWeilHeightLocal_scale ω v Nv 1).symm
      _ = localWeilHeightLocal ω v (∏ g : Gal(E/K), localGaloisAct (.fin v) g tv) := by
        rw [hprod]
      _ ≤ ∏ g : Gal(E/K), localWeilHeightLocal ω v (localGaloisAct (.fin v) g tv) :=
        localWeilHeightLocal_prod_le ω v hv univ _
      _ ≤ ∏ _ : Gal(E/K), localWeilHeightLocal ω v tv := by
        gcongr with g _
        · exact fun u _ => (localWeilHeightLocal_pos ω v _).le
        · exact localWeilHeightLocal_galois_le ω v hv g tv
      _ = localWeilHeightLocal ω v tv ^ Fintype.card Gal(E/K) := by
        rw [prod_const, card_univ]
  by_contra! hlt
  exact (not_lt_of_ge h1)
    (pow_lt_one₀ (localWeilHeightLocal_pos ω v tv).le hlt Fintype.card_ne_zero)

lemma localWeilHeightLocal_inv_eq_one [IsGalois K E] (ω : Module.Basis ι K E) (v : FinPlace K)
    (hv : IsGoodBasisPlace ω v)
    {tv : (w : Place.Above (algebraMap K E) (.fin v)) → w.1.Completionˣ}
    (ht : localWeilHeightLocal ω v tv = 1) :
    localWeilHeightLocal ω v tv⁻¹ = 1 := by
  let Nv : (Place.fin v).Completionˣ :=
    ∏ z : Place.Above (algebraMap K E) (.fin v), Place.normMap z.2 (tv z)
  have hinv : (fun w => Place.mapUnits w.2 Nv * (tv w)⁻¹) =
      ∏ g ∈ univ.erase (1 : Gal(E/K)), localGaloisAct (.fin v) g tv := by
    funext w
    rw [Finset.prod_apply]
    apply mul_left_cancel (a := tv w)
    rw [← mul_assoc, mul_comm (tv w), mul_inv_cancel_right]
    have h1 : localGaloisAct (.fin v) (1 : Gal(E/K)) tv w = tv w := by
      have hid : ((1 : Gal(E/K)) : E →+* E) = RingHom.id E := by ext; rfl
      have hw1 : (1 : Gal(E/K))⁻¹ • w = w := by simp
      have haux : ∀ (u : Place.Above (algebraMap K E) (.fin v)) (hu : w = u)
          (f : E →+* E) (hf : RingHom.id E = f) (hc : w.1.comap f = u.1),
          Place.mapUnits hc (tv u) = tv w := by
        rintro _ rfl _ rfl hc
        exact Place.mapUnits_id w.1 (tv w)
      exact haux ((1 : Gal(E/K))⁻¹ • w) hw1.symm _ hid.symm _
    conv_rhs => rw [← h1]
    rw [mul_prod_erase univ (fun g : Gal(E/K) => localGaloisAct (.fin v) g tv w) (mem_univ 1)]
    exact Place.mapUnits_prod_normMap w tv
  apply le_antisymm _ (one_le_localWeilHeightLocal ω v hv tv⁻¹)
  calc
    localWeilHeightLocal ω v tv⁻¹ =
        localWeilHeightLocal ω v (fun w => Place.mapUnits w.2 Nv * (tv w)⁻¹) :=
      (localWeilHeightLocal_scale ω v Nv tv⁻¹).symm
    _ = localWeilHeightLocal ω v
          (∏ g ∈ univ.erase (1 : Gal(E/K)), localGaloisAct (.fin v) g tv) := by
      rw [hinv]
    _ ≤ ∏ g ∈ univ.erase (1 : Gal(E/K)),
          localWeilHeightLocal ω v (localGaloisAct (.fin v) g tv) :=
      localWeilHeightLocal_prod_le ω v hv _ _
    _ ≤ ∏ _ ∈ univ.erase (1 : Gal(E/K)), (1 : ℝ) := by
      gcongr with g _
      · exact fun u _ => (localWeilHeightLocal_pos ω v _).le
      · exact (localWeilHeightLocal_galois_le ω v hv g tv).trans ht.le
    _ = 1 := prod_const_one

/-- `H'_v` is invariant under elements of its level-`1` set `{tv | H'_v(tv) = 1}`
(Streeter Lemma 4.14 & Corollary 4.15). -/
lemma localWeilHeightLocal_mul_of_eq_one [IsGalois K E] (ω : Module.Basis ι K E) (v : FinPlace K)
    (hv : IsGoodBasisPlace ω v)
    {tv : (w : Place.Above (algebraMap K E) (.fin v)) → w.1.Completionˣ}
    (ht : localWeilHeightLocal ω v tv = 1)
    (uv : (w : Place.Above (algebraMap K E) (.fin v)) → w.1.Completionˣ) :
    localWeilHeightLocal ω v (fun w => tv w * uv w) =
      localWeilHeightLocal ω v uv := by
  apply le_antisymm
  · calc
      localWeilHeightLocal ω v (fun w => tv w * uv w) ≤
          localWeilHeightLocal ω v tv * localWeilHeightLocal ω v uv :=
        localWeilHeightLocal_mul_le ω v hv tv uv
      _ = localWeilHeightLocal ω v uv := by rw [ht, one_mul]
  · calc
      localWeilHeightLocal ω v uv =
          localWeilHeightLocal ω v (fun w => (tv w)⁻¹ * (tv w * uv w)) := by
        have hfn : uv = fun w => (tv w)⁻¹ * (tv w * uv w) :=
          funext fun w => (inv_mul_cancel_left (tv w) (uv w)).symm
        exact congrArg (localWeilHeightLocal ω v) hfn
      _ ≤ localWeilHeightLocal ω v tv⁻¹ *
            localWeilHeightLocal ω v (fun w => tv w * uv w) :=
        localWeilHeightLocal_mul_le ω v hv tv⁻¹ (fun w => tv w * uv w)
      _ = localWeilHeightLocal ω v (fun w => tv w * uv w) := by
        rw [localWeilHeightLocal_inv_eq_one ω v hv ht, one_mul]

/-- Every value of `H'_v(tv)` is an integral power `(v.asIdeal.absNorm : ℝ) ^ n` (`n : ℤ`). -/
lemma exists_int_localWeilHeightLocal_eq_zpow (ω : Module.Basis ι K E) (v : FinPlace K)
    (tv : (w : Place.Above (algebraMap K E) (.fin v)) → w.1.Completionˣ) :
    ∃ n : ℤ, localWeilHeightLocal ω v tv = (v.asIdeal.absNorm : ℝ) ^ n := by
  set x := (localBasisEquiv ω (.fin v)).symm (fun w => (tv w : w.1.Completion))
  obtain ⟨i₀, _, hmax⟩ := univ.exists_mem_eq_sup' (basis_univ_nonempty ω) (fun i : ι => ‖x i‖)
  have hx_pos : 0 < ‖x i₀‖ := by
    rw [← hmax]
    have hval_ne : (fun w : Place.Above (algebraMap K E) (.fin v) =>
        (tv w : w.1.Completion)) ≠ 0 := by
      let w₀ : Place.Above (algebraMap K E) (.fin v) := Classical.arbitrary _
      intro h0
      exact (tv w₀).ne_zero (congrFun h0 w₀)
    have hcoord_ne : x ≠ 0 :=
      (LinearEquiv.map_ne_zero_iff (localBasisEquiv ω (.fin v)).symm).mpr hval_ne
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hcoord_ne
    exact (norm_pos_iff.mpr hj).trans_le (le_sup' (fun i : ι => ‖x i‖) (mem_univ j))
  let u₀ : (Place.fin v).Completionˣ := Units.mk0 (x i₀) (norm_pos_iff.mp hx_pos)
  let Nv : (Place.fin v).Completionˣ :=
    ∏ w : Place.Above (algebraMap K E) (.fin v), Place.normMap w.2 (tv w)
  have hnum :
      (univ.sup' (basis_univ_nonempty ω) fun i : ι => ‖x i‖) ^
        (Module.finrank K E * (Place.fin v).deg) =
      (v.asIdeal.absNorm : ℝ) ^ (-(Module.finrank K E : ℤ) * v.ord u₀) := by
    rw [hmax, Place.deg_fin, mul_comm (Module.finrank K E), pow_mul]
    have hu : ‖(u₀ : (Place.fin v).Completion)‖ ^ v.deg =
        (v.asIdeal.absNorm : ℝ) ^ (-v.ord u₀) := v.norm_pow_deg u₀
    change (‖(u₀ : (Place.fin v).Completion)‖ ^ v.deg) ^ Module.finrank K E = _
    rw [hu, ← zpow_natCast, ← zpow_mul]
    congr 1
    ring
  have hden :
      (∏ w : Place.Above (algebraMap K E) (.fin v), w.1.moduleCharacter (tv w)) =
      (v.asIdeal.absNorm : ℝ) ^ (-v.ord Nv) := by
    have hNv : ‖(Nv : (Place.fin v).Completion)‖ ^ v.deg =
        (v.asIdeal.absNorm : ℝ) ^ (-v.ord Nv) := v.norm_pow_deg Nv
    rw [← hNv]
    dsimp only [Nv]
    rw [Units.coe_prod, norm_prod, ← prod_pow]
    refine prod_congr rfl fun w _ => ?_
    rw [Place.moduleCharacter_def, Place.norm_normMap, ← pow_mul, mul_comm,
      ← Place.deg_fin, ← Place.deg_eq w.2]
  have hq_pos : 0 < (v.asIdeal.absNorm : ℝ) := by
    rw [← v.step_pow_deg]
    exact pow_pos v.step_pos v.deg
  refine ⟨v.ord Nv - (Module.finrank K E : ℤ) * v.ord u₀, ?_⟩
  unfold localWeilHeightLocal
  change ((univ.sup' (basis_univ_nonempty ω) fun i : ι => ‖x i‖) ^
    (Module.finrank K E * (Place.fin v).deg)) /
    (∏ w : Place.Above (algebraMap K E) (.fin v), w.1.moduleCharacter (tv w)) = _
  rw [hnum, hden, ← zpow_sub₀ hq_pos.ne']
  congr 1
  ring

lemma one_lt_absNorm_real (v : FinPlace K) : 1 < (v.asIdeal.absNorm : ℝ) := by
  rw [← v.step_pow_deg]
  exact one_lt_pow₀ v.one_lt_step v.deg_pos.ne'

/-- Openness of the local Weil level-`1` set `{tv | H'_v(tv) = 1}` for `v ∉ badBasisFinPlaces ω`
(Streeter Lemma 4.16). -/
lemma isOpen_weilLevelSet [IsGalois K E] (ω : Module.Basis ι K E) (v : FinPlace K)
    (hv : IsGoodBasisPlace ω v) :
    IsOpen {tv : (w : Place.Above (algebraMap K E) (.fin v)) → w.1.Completionˣ |
      localWeilHeightLocal ω v tv = 1} := by
  have heq : {tv | localWeilHeightLocal ω v tv = 1} =
      {tv | localWeilHeightLocal ω v tv < (v.asIdeal.absNorm : ℝ)} := by
    ext tv
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      rw [h]
      exact one_lt_absNorm_real v
    · intro hlt
      obtain ⟨n, hn⟩ := exists_int_localWeilHeightLocal_eq_zpow ω v tv
      have hge := one_le_localWeilHeightLocal ω v hv tv
      rw [hn] at hge hlt ⊢
      have hq1 := one_lt_absNorm_real v
      have hn0 : 0 ≤ n := by
        rw [← zpow_zero (v.asIdeal.absNorm : ℝ)] at hge
        exact (zpow_le_zpow_iff_right₀ hq1).mp hge
      have hn1 : n < 1 := by
        conv_rhs at hlt => rw [← zpow_one (v.asIdeal.absNorm : ℝ)]
        exact (zpow_lt_zpow_iff_right₀ hq1).mp hlt
      have hnz : n = 0 := by omega
      rw [hnz, zpow_zero]
  rw [heq]
  exact isOpen_Iio.preimage (continuous_localWeilHeightLocal ω v)

/-- Cofinite agreement `H'_v = H_v` outside a finite set of places (Streeter Lemma 4.8). -/
lemma eventually_localWeilHeightLocal_eq_toric [IsGalois K E] (ω : Module.Basis ι K E) :
    ∀ᶠ v : FinPlace K in cofinite,
      ∀ tv : (w : Place.Above (algebraMap K E) (.fin v)) → w.1.Completionˣ,
        localWeilHeightLocal ω v tv = localToricHeightLocal K E (.fin v) tv := by
  have hω : ∀ᶠ v : FinPlace K in cofinite,
      ∀ (i : ι) (w : Place.Above (algebraMap K E) (.fin v)), w.1.abv (ω i) ≤ 1 := by
    refine eventually_all.mpr fun i => ?_
    exact Place.eventually_iff_fin.mp
      (Place.eventually_above (algebraMap K E) (Place.eventually_le_one (ω i)))
  have hdual : ∀ᶠ v : FinPlace K in cofinite,
      ∀ (i : ι) (w : Place.Above (algebraMap K E) (.fin v)), w.1.abv (ω.traceDual i) ≤ 1 := by
    refine eventually_all.mpr fun i => ?_
    exact Place.eventually_iff_fin.mp
      (Place.eventually_above (algebraMap K E) (Place.eventually_le_one (ω.traceDual i)))
  filter_upwards [hω, hdual] with v hv1 hv2 tv
  unfold localWeilHeightLocal localToricHeightLocal
  congr 2
  set x := (localBasisEquiv ω (.fin v)).symm (fun w => (tv w : w.1.Completion))
  have hy : (fun w : Place.Above (algebraMap K E) (.fin v) => (tv w : w.1.Completion)) =
      localBasisEquiv ω (.fin v) x := (LinearEquiv.apply_symm_apply _ _).symm
  have hMx0 : 0 ≤ univ.sup' (basis_univ_nonempty ω) (fun i : ι => ‖x i‖) := by
    obtain ⟨i₀, hi₀⟩ := basis_univ_nonempty ω
    exact (norm_nonneg _).trans (le_sup' (fun i : ι => ‖x i‖) hi₀)
  have hMt0 : 0 ≤ univ.sup' univ_nonempty
      (fun w : Place.Above (algebraMap K E) (.fin v) => ‖(tv w : w.1.Completion)‖) := by
    let w₀ : Place.Above (algebraMap K E) (.fin v) := Classical.arbitrary _
    exact (norm_nonneg _).trans
      (le_sup' (fun w : Place.Above (algebraMap K E) (.fin v) => ‖(tv w : w.1.Completion)‖)
        (mem_univ w₀))
  apply le_antisymm
  · refine sup'_le (basis_univ_nonempty ω) _ fun i _ => ?_
    have hx_eq : x i = localReprBasis ω (.fin v) (fun w => (tv w : w.1.Completion)) i :=
      congrFun (localBasisEquiv_symm_eq ω (.fin v) _) i
    rw [hx_eq]
    change ‖∑ w : Place.Above (algebraMap K E) (.fin v),
      Algebra.trace (Place.fin v).Completion w.1.Completion
        (algebraMap E w.1.Completion (ω.traceDual i) * (tv w : w.1.Completion))‖ ≤ _
    refine ultrametric_norm_sum_le univ _ hMt0 fun w _ => ?_
    have hw_not_inf : ¬ w.1.IsInf := by
      rw [← Place.isInf_comap (algebraMap K E) w.1, w.2]
      exact Place.not_isInf_fin v
    have : IsUltrametricDist w.1.Completion := w.1.isUltrametricDist hw_not_inf
    have : IsGalois (Place.fin v).Completion w.1.Completion :=
      Place.mapAlgebra_isGalois w.2
    set z : w.1.Completion :=
      algebraMap E w.1.Completion (ω.traceDual i) * (tv w : w.1.Completion)
    have htr_norm :
        ‖Algebra.trace (Place.fin v).Completion w.1.Completion z‖ ≤ ‖z‖ := by
      rw [← Place.norm_map (algebraMap K E) w.2
        (Algebra.trace (Place.fin v).Completion w.1.Completion z)]
      change ‖algebraMap (Place.fin v).Completion w.1.Completion
        (Algebra.trace (Place.fin v).Completion w.1.Completion z)‖ ≤ ‖z‖
      rw [trace_eq_sum_automorphisms]
      refine ultrametric_norm_sum_le univ _ (norm_nonneg z) fun σ _ => ?_
      obtain ⟨g, rfl⟩ := (Place.stabilizerEquiv w.2).surjective σ
      change ‖Place.stabilizerEquiv w.2 g z‖ ≤ ‖z‖
      rw [Place.stabilizerEquiv_apply, Place.norm_map]
    refine htr_norm.trans ?_
    dsimp only [z]
    rw [norm_mul, Place.norm_algebraMap]
    calc
      w.1.abv (ω.traceDual i) * ‖(tv w : w.1.Completion)‖ ≤
          1 * univ.sup' univ_nonempty
            (fun u : Place.Above (algebraMap K E) (.fin v) => ‖(tv u : u.1.Completion)‖) :=
        mul_le_mul (hv2 i w)
          (le_sup' (fun u : Place.Above (algebraMap K E) (.fin v) => ‖(tv u : u.1.Completion)‖)
            (mem_univ w))
          (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  · refine sup'_le univ_nonempty _ fun w _ => ?_
    have hw_not_inf : ¬ w.1.IsInf := by
      rw [← Place.isInf_comap (algebraMap K E) w.1, w.2]
      exact Place.not_isInf_fin v
    have : IsUltrametricDist w.1.Completion := w.1.isUltrametricDist hw_not_inf
    have htv_eq : (tv w : w.1.Completion) = localBasisEquiv ω (.fin v) x w :=
      congrFun hy w
    rw [htv_eq, localBasisEquiv_apply]
    refine ultrametric_norm_sum_le univ _ hMx0 fun i _ => ?_
    rw [norm_mul, Place.norm_map, Place.norm_algebraMap]
    calc
      ‖x i‖ * w.1.abv (ω i) ≤
          (univ.sup' (basis_univ_nonempty ω) fun j : ι => ‖x j‖) * 1 :=
        mul_le_mul (le_sup' (fun j : ι => ‖x j‖) (mem_univ i)) (hv1 i w)
          (w.1.abv.nonneg _) hMx0
      _ = _ := mul_one _

/-- Local weak Campana indicator `φ_{m, v}` on `Idele E` (Streeter Definition 4.10). -/
def localCampanaIndicator (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (v : Place K) (t : Idele E) : ℝ :=
  if v ∈ S then 1
  else match v with
    | .inf _ => 1
    | .fin v₀ =>
      let h := localWeilHeightLocal ω v₀ (fun w => t w.1)
      if h = 1 ∨ (v₀.asIdeal.absNorm : ℝ) ^ m ≤ h then 1 else 0

lemma eventually_localCampanaIndicator_eq_one [IsGalois K E] (ω : Module.Basis ι K E)
    (m : ℕ) (S : Set (Place K)) (t : Idele E) :
    ∀ᶠ v : Place K in cofinite, localCampanaIndicator ω m S v t = 1 := by
  have heq : ∀ᶠ v : Place K in cofinite,
      ∀ w : Place.Above (algebraMap K E) v, ‖(t w.1 : w.1.Completion)‖ = 1 :=
    Place.eventually_above (algebraMap K E) t.eventually_norm_eq
  have hwt : ∀ᶠ v : Place K in cofinite,
      ∀ v₀ : FinPlace K, v = .fin v₀ →
        localWeilHeightLocal ω v₀ (fun w => t w.1) =
          localToricHeightLocal K E (.fin v₀) (fun w => t w.1) := by
    rw [Place.eventually_iff_fin]
    filter_upwards [eventually_localWeilHeightLocal_eq_toric ω] with v₀ hv₀ v₁ hv₁
    cases Place.fin.inj hv₁
    exact hv₀ (fun w => t w.1)
  filter_upwards [heq, hwt] with v hv1 hv2
  unfold localCampanaIndicator
  split_ifs with hvS
  · rfl
  · cases v with
    | inf _ => rfl
    | fin v₀ =>
      dsimp only
      rw [hv2 v₀ rfl, localToricHeightLocal_eq_one_of_norm_eq_one (.fin v₀) hv1]
      simp

/-- Global weak Campana indicator `φ_m(t) = ∏_v φ_{m, v}(t)` on `Idele E`
(Streeter Definition 4.10). -/
def globalCampanaIndicator (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (t : Idele E) : ℝ :=
  ∏ᶠ v : Place K, localCampanaIndicator ω m S v t

lemma globalCampanaIndicator_diag_eq [IsGalois K E] (ω : Module.Basis ι K E)
    (m : ℕ) (S : Set (Place K)) (α : Eˣ) :
    globalCampanaIndicator ω m S (Idele.diag α) =
      if IsWeakCampanaTorusPoint ω m S (QuotientGroup.mk α) then 1 else 0 := by
  split_ifs with hcamp
  · unfold globalCampanaIndicator
    refine finprod_eq_one_of_forall_eq_one fun v => ?_
    unfold localCampanaIndicator
    split_ifs with hvS
    · rfl
    · cases v with
      | inf _ => rfl
      | fin v₀ =>
        dsimp only
        exact ite_eq_left (hcamp v₀ hvS)
  · unfold IsWeakCampanaTorusPoint at hcamp
    change ¬ (∀ v : FinPlace K, Place.fin v ∉ S → _) at hcamp
    push Not at hcamp
    obtain ⟨v₀, hv₀S, hv₀⟩ := hcamp
    unfold globalCampanaIndicator
    refine finprod_eq_zero (fun v => localCampanaIndicator ω m S v (Idele.diag α)) (.fin v₀) ?_ ?_
    · unfold localCampanaIndicator
      rw [ite_eq_right hv₀S]
      dsimp only
      exact ite_eq_right (not_or.mpr ⟨hv₀.1, not_le.mpr hv₀.2⟩)
    · exact eventually_cofinite.mp
        (eventually_localCampanaIndicator_eq_one ω m S (Idele.diag α))

end NumberFieldLemmas

section RatAndComparison

variable {E ι : Type*} [Field E] [NumberField E] [Fintype ι]

lemma ratBasisOfIntBasis_repr_coe (ωℤ : Module.Basis ι ℤ (𝓞 E)) (α : 𝓞 E) (k : ι) :
    (ratBasisOfIntBasis ωℤ).repr (α : E) k = (ωℤ.repr α k : ℚ) := by
  have heval : evalBasis (ratBasisOfIntBasis ωℤ) (fun j : ι => (ωℤ.repr α j : ℚ)) = (α : E) := by
    rw [evalBasis_apply]
    simp_rw [ratBasisOfIntBasis_apply, Algebra.smul_def, map_intCast]
    have hsum := congrArg (fun β : 𝓞 E => (β : E)) (ωℤ.sum_repr α)
    push_cast at hsum
    simpa [zsmul_eq_mul] using hsum
  have hsymm := congrArg (fun β : E => (evalBasis (ratBasisOfIntBasis ωℤ)).symm β k) heval
  simpa only [LinearEquiv.symm_apply_apply, evalBasis_symm_apply] using hsymm.symm

/-- Every `ℤ`-basis `ωℤ` of `𝓞 E` has empty finite exceptional model set `badBasisFinPlaces = ∅`
(Streeter Note 1.2 & Remark 4.4). -/
theorem badBasisFinPlaces_ratBasisOfIntBasis (ωℤ : Module.Basis ι ℤ (𝓞 E)) :
    badBasisFinPlaces (ratBasisOfIntBasis ωℤ) = ∅ := by
  ext v
  simp only [mem_badBasisFinPlaces, Finset.notMem_empty, iff_false, not_not]
  refine ⟨fun i j k => ?_, fun g i k => ?_, fun k => ?_⟩
  · unfold mulCoeff
    rw [ratBasisOfIntBasis_apply, ratBasisOfIntBasis_apply]
    have hmul : (((ωℤ i * ωℤ j : 𝓞 E) : E)) = ((ωℤ i : 𝓞 E) : E) * ((ωℤ j : 𝓞 E) : E) := rfl
    rw [← hmul, ratBasisOfIntBasis_repr_coe]
    exact rat_finPlace_abv_intCast_le_one v _
  · unfold galCoeff
    rw [ratBasisOfIntBasis_apply]
    let β : 𝓞 E := ⟨g ((ωℤ i : 𝓞 E) : E), (RingOfIntegers.isIntegral_coe (ωℤ i)).map g⟩
    have hβ : (β : E) = g ((ωℤ i : 𝓞 E) : E) := rfl
    rw [← hβ, ratBasisOfIntBasis_repr_coe]
    exact rat_finPlace_abv_intCast_le_one v _
  · unfold oneCoeff
    have h1 : (((1 : 𝓞 E) : E)) = (1 : E) := rfl
    rw [← h1, ratBasisOfIntBasis_repr_coe]
    exact rat_finPlace_abv_intCast_le_one v _

theorem badBasisPlaces_ratBasisOfIntBasis (ωℤ : Module.Basis ι ℤ (𝓞 E)) :
    badBasisPlaces (ratBasisOfIntBasis ωℤ) = {v : Place ℚ | v.IsInf} := by
  simp [badBasisPlaces, badBasisFinPlaces_ratBasisOfIntBasis]

@[simp]
lemma intNormForm_neg (ωℤ : Module.Basis ι ℤ (𝓞 E)) (x : ι → ℤ) :
    intNormForm ωℤ (-x) = (-1 : ℤ) ^ Module.finrank ℚ E * intNormForm ωℤ x := by
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [coe_intNormForm, coe_intNormForm]
  have hneg : (fun i : ι => (((-x) i : ℤ) : ℚ)) = (-1 : ℚ) • (fun i : ι => (x i : ℚ)) := by
    ext i; simp
  rw [hneg, normForm_smul]

@[simp]
lemma natAbs_intNormForm_neg (ωℤ : Module.Basis ι ℤ (𝓞 E)) (x : ι → ℤ) :
    (intNormForm ωℤ (-x)).natAbs = (intNormForm ωℤ x).natAbs := by
  rw [intNormForm_neg, Int.natAbs_mul, Int.natAbs_pow]
  simp

lemma IsPrimIntVec.neg {x : ι → ℤ} (hx : IsPrimIntVec x) : IsPrimIntVec (-x) := by
  unfold IsPrimIntVec at hx ⊢
  simpa using hx

lemma IsPrimIntVec.ne_neg {x : ι → ℤ} (hx : IsPrimIntVec x) : x ≠ -x := by
  intro h
  apply hx.ne_zero
  ext i
  have hi : x i = -x i := congrFun h i
  change x i = 0
  omega

/-- Exact `2`-to-`1` identity (`±x`) between primitive integer vectors of bounded
Batyrev–Tschinkel anticanonical toric height with `m`-full norm and weak Campana `ℤ`-points on
`(ℙ^{d-1}_ℚ, Δ_m^ω)`. -/
theorem primPowerfulNormCount_eq_two_mul_weakCampanaCount [IsGalois ℚ E]
    (ωℤ : Module.Basis ι ℤ (𝓞 E)) (m : ℕ) (B : ℝ) :
    primPowerfulNormCount ωℤ m B =
      2 * weakCampanaCount (ratBasisOfIntBasis ωℤ) m {v : Place ℚ | v.IsInf} B := by
  classical
  let ωℚ := ratBasisOfIntBasis ωℤ
  let Sproj := (finite_projToricHeight_le ωℚ B).toFinset.filter
    (IsWeakCampanaPoint ωℚ m {v : Place ℚ | v.IsInf})
  let rep (P : ProjPoint ℚ ι) : ι → ℤ := (exists_primIntVec_primToProj_eq P).choose
  have hrep_prim (P : ProjPoint ℚ ι) : IsPrimIntVec (rep P) :=
    (exists_primIntVec_primToProj_eq P).choose_spec.choose
  have hrep_eq (P : ProjPoint ℚ ι) : primToProj (hrep_prim P) = P :=
    (exists_primIntVec_primToProj_eq P).choose_spec.choose_spec
  have hfin_eq : (finite_primPowerfulNormSet ωℤ m B).toFinset =
      Sproj.biUnion (fun P => ({rep P, -rep P} : Finset (ι → ℤ))) := by
    ext x
    rw [Set.Finite.mem_toFinset, mem_biUnion]
    constructor
    · rintro ⟨hx, hB, hfull⟩
      let P := primToProj hx
      have hP_mem : P ∈ Sproj :=
        mem_filter.mpr ⟨(finite_projToricHeight_le ωℚ B).mem_toFinset.mpr hB,
          (isWeakCampanaPoint_primToProj_iff ωℤ m hx).mpr hfull⟩
      rcases (primToProj_eq_iff hx (hrep_prim P)).mp (hrep_eq P).symm with hxeq | hxeq
      · exact ⟨P, hP_mem, by simp [hxeq]⟩
      · exact ⟨P, hP_mem, by simp [hxeq]⟩
    · rintro ⟨P, hP_mem, hx_pair⟩
      obtain ⟨hPB, hPcamp⟩ := mem_filter.mp hP_mem
      have hB : projToricHeight ωℚ P ≤ B :=
        (finite_projToricHeight_le ωℚ B).mem_toFinset.mp hPB
      have hfull_rep : Campana.Full m (intNormForm ωℤ (rep P)).natAbs := by
        have hc : IsWeakCampanaPoint ωℚ m {v : Place ℚ | v.IsInf} (primToProj (hrep_prim P)) := by
          rwa [hrep_eq P]
        exact (isWeakCampanaPoint_primToProj_iff ωℤ m (hrep_prim P)).mp hc
      simp only [mem_insert, mem_singleton] at hx_pair
      rcases hx_pair with rfl | rfl
      · exact ⟨hrep_prim P, by rwa [hrep_eq P], hfull_rep⟩
      · refine ⟨(hrep_prim P).neg, ?_, ?_⟩
        · have heq_neg : primToProj (hrep_prim P).neg = P :=
            ((primToProj_eq_iff (hrep_prim P).neg (hrep_prim P)).mpr (.inr rfl)).trans (hrep_eq P)
          rwa [heq_neg]
        · rwa [natAbs_intNormForm_neg]
  unfold primPowerfulNormCount weakCampanaCount
  change (finite_primPowerfulNormSet ωℤ m B).toFinset.card = 2 * Sproj.card
  rw [hfin_eq, card_biUnion]
  · have hpair (P : ProjPoint ℚ ι) : ({rep P, -rep P} : Finset (ι → ℤ)).card = 2 :=
      card_pair (hrep_prim P).ne_neg
    simp_rw [hpair, sum_const, smul_eq_mul, mul_comm]
  · intro P₁ _ P₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => hne ?_
    have h1 : primToProj (hrep_prim P₁) = P₁ := hrep_eq P₁
    have h2 : primToProj (hrep_prim P₂) = P₂ := hrep_eq P₂
    simp only [mem_insert, mem_singleton] at hx₁ hx₂
    have hrel : rep P₁ = rep P₂ ∨ rep P₁ = -rep P₂ := by
      rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
      · exact .inl h
      · exact .inr h
      · exact .inr (by ext i; have hi := congrFun h i; dsimp at hi ⊢; omega)
      · exact .inl (neg_injective h)
    rw [← h1, ← h2]
    exact (primToProj_eq_iff (hrep_prim P₁) (hrep_prim P₂)).mpr hrel



attribute [local instance] Place.Above.algebra Place.Above.finite

private lemma abvMax_eq_sup' {K ι : Type*} [Field K] [NumberField K] [Fintype ι]
    (hi : (univ : Finset ι).Nonempty) (v : Place K) (x : ι → K) :
    v.abvMax x = univ.sup' hi (fun i : ι => v.abv (x i)) := by
  apply le_antisymm
  · refine v.abvMax_le ?_ fun i => le_sup' (fun j : ι => v.abv (x j)) (mem_univ i)
    obtain ⟨i₀, hi₀⟩ := hi
    exact (v.abv.nonneg _).trans (le_sup' (fun j : ι => v.abv (x j)) hi₀)
  · exact sup'_le hi _ fun i _ => v.le_abvMax (Set.finite_range x) i

/-- Two-sided bounded-ratio equivalence on `ℙ^{d-1}(K)` between `projToricHeight ω` and the
projective Weil anticanonical height `projWeilAnticanonicalHeight`, certifying that
`projToricHeight ω` is an anticanonical height associated to `-K_{ℙ^{d-1}}`. -/
theorem exists_projToricHeight_asymp_projWeilAnticanonicalHeight
    {K E ι : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [Fintype ι] (ω : Module.Basis ι K E) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ P : ProjPoint K ι,
        C₁ * projWeilAnticanonicalHeight P ≤ projToricHeight ω P ∧
        projToricHeight ω P ≤ C₂ * projWeilAnticanonicalHeight P := by
  classical
  have hi_ne : (univ : Finset ι).Nonempty := basis_univ_nonempty ω
  have hd_eq : Module.finrank K E = Fintype.card ι := Module.finrank_eq_card_basis ω
  let S_fin_bad : Finset (FinPlace K) :=
    (Filter.eventually_cofinite.mp (eventually_localWeilHeightLocal_eq_toric ω)).toFinset
  let S_bad : Finset (Place K) :=
    Place.finite_isInf.toFinset ∪ S_fin_bad.image Place.fin
  let b_up (v : Place K) : ℝ :=
    max 1 (univ.sup' univ_nonempty fun w : Place.Above (algebraMap K E) v =>
      ∑ i : ι, w.1.abv (ω i)) ^ (Module.finrank K E * v.deg)
  let b_dn (v : Place K) : ℝ :=
    max 1 (univ.sup' hi_ne fun i : ι =>
      ∑ w : Place.Above (algebraMap K E) v,
        (Fintype.card (w.1.Completion ≃ₐ[v.Completion] w.1.Completion) : ℝ) *
          w.1.abv (ω.traceDual i)) ^ (Module.finrank K E * v.deg)
  have hb_up_one (v : Place K) : 1 ≤ b_up v := one_le_pow₀ (le_max_left ..)
  have hb_dn_one (v : Place K) : 1 ≤ b_dn v := one_le_pow₀ (le_max_left ..)
  let C₂ : ℝ := ∏ v ∈ S_bad, b_up v
  let C₁ : ℝ := (∏ v ∈ S_bad, b_dn v)⁻¹
  have hC₂_pos : 0 < C₂ := prod_pos fun v _ => zero_lt_one.trans_le (hb_up_one v)
  have hC₁_pos : 0 < C₁ :=
    inv_pos.mpr (prod_pos fun v _ => zero_lt_one.trans_le (hb_dn_one v))
  refine ⟨C₁, C₂, hC₁_pos, hC₂_pos, fun P => ?_⟩
  induction P using Projectivization.ind with
  | h x hx =>
    let α : Eˣ := Units.mk0 (evalBasis ω x) ((LinearEquiv.map_ne_zero_iff (evalBasis ω)).mpr hx)
    let t : Idele E := Idele.diag α
    have hP_toric : projToricHeight ω (Projectivization.mk K x hx) = globalToricHeight K E t := rfl
    have hP_weil : projWeilAnticanonicalHeight (Projectivization.mk K x hx) =
        Height.mulHeight x ^ Fintype.card ι := rfl
    let D_loc (v : Place K) : ℝ :=
      ∏ w : Place.Above (algebraMap K E) v, w.1.moduleCharacter (t w.1)
    have hD_pos (v : Place K) : 0 < D_loc v :=
      prod_pos fun w _ => pow_pos (norm_pos_iff.mpr (t w.1).ne_zero) _
    let f_weil (v : Place K) : ℝ := (v.abvMax x ^ (Module.finrank K E * v.deg)) / D_loc v
    let f_tor (v : Place K) : ℝ := localToricHeight K E v t
    have hf_weil_nonneg (v : Place K) : 0 ≤ f_weil v :=
      div_nonneg (pow_nonneg (v.abvMax_nonneg x) _) (hD_pos v).le
    have hf_tor_nonneg (v : Place K) : 0 ≤ f_tor v :=
      zero_le_one.trans (one_le_localToricHeight v t)
    have hx_symm (v : Place K) :
        (localBasisEquiv ω v).symm (fun w => (t w.1 : w.1.Completion)) =
          fun i => algebraMap K v.Completion (x i) := by
      apply (localBasisEquiv ω v).injective
      rw [LinearEquiv.apply_symm_apply]
      ext w
      change (Idele.diag α w.1 : w.1.Completion) = _
      rw [Idele.diag_apply_val, localBasisEquiv_algebraMap]
      rfl
    have hf_eq_out (v : Place K) (hv : v ∉ S_bad) : f_tor v = f_weil v := by
      cases v with
      | inf v₀ =>
        exfalso
        apply hv
        exact mem_union_left _ (Place.finite_isInf.mem_toFinset.mpr (Place.isInf_inf v₀))
      | fin v₀ =>
        have hv₀_not : v₀ ∉ S_fin_bad := fun hmem =>
          hv (mem_union_right _ (mem_image_of_mem Place.fin hmem))
        have heq_fn :
            localWeilHeightLocal ω v₀ (fun w => t w.1) =
              localToricHeightLocal K E (.fin v₀) (fun w => t w.1) := by
          by_contra hne
          exact hv₀_not ((Filter.eventually_cofinite.mp
            (eventually_localWeilHeightLocal_eq_toric ω)).mem_toFinset.mpr
            (fun hall => hne (hall (fun w => t w.1))))
        unfold f_tor localToricHeight
        rw [← heq_fn]
        unfold localWeilHeightLocal f_weil
        rw [hx_symm (.fin v₀), abvMax_eq_sup' hi_ne (.fin v₀) x]
        congr 2
        refine sup'_congr hi_ne rfl fun i _ => ?_
        exact Place.norm_algebraMap (.fin v₀) (x i)
    have hloc_up (v : Place K) : f_tor v ≤ b_up v * f_weil v := by
      unfold f_tor localToricHeight localToricHeightLocal f_weil b_up
      change _ / D_loc v ≤ _ * (_ / D_loc v)
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (hD_pos v).le
      rw [← mul_pow]
      refine pow_le_pow_left₀
        (by
          let w₀ : Place.Above (algebraMap K E) v := Classical.arbitrary _
          exact (norm_nonneg _).trans
            (le_sup' (fun w : Place.Above (algebraMap K E) v => ‖(t w.1 : w.1.Completion)‖)
              (mem_univ w₀))) ?_ _
      refine sup'_le univ_nonempty _ fun w _ => ?_
      have htw : (t w.1 : w.1.Completion) =
          localBasisEquiv ω v (fun i => algebraMap K v.Completion (x i)) w := by
        rw [localBasisEquiv_algebraMap]
        rfl
      rw [htw, localBasisEquiv_apply]
      calc
        ‖∑ i : ι, Place.map (algebraMap K E) w.2 (algebraMap K v.Completion (x i)) *
            algebraMap E w.1.Completion (ω i)‖
          ≤ ∑ i : ι, ‖Place.map (algebraMap K E) w.2 (algebraMap K v.Completion (x i)) *
              algebraMap E w.1.Completion (ω i)‖ := norm_sum_le _ _
        _ = ∑ i : ι, v.abv (x i) * w.1.abv (ω i) := by
          refine sum_congr rfl fun i _ => ?_
          rw [norm_mul, Place.norm_map, Place.norm_algebraMap, Place.norm_algebraMap]
        _ ≤ ∑ i : ι, v.abvMax x * w.1.abv (ω i) := by
          gcongr with i _
          exact v.le_abvMax (Set.finite_range x) i
        _ = (∑ i : ι, w.1.abv (ω i)) * v.abvMax x := by
          rw [← mul_sum, mul_comm]
        _ ≤ max 1 (univ.sup' univ_nonempty fun u : Place.Above (algebraMap K E) v =>
              ∑ i : ι, u.1.abv (ω i)) * v.abvMax x := by
          refine mul_le_mul_of_nonneg_right ?_ (v.abvMax_nonneg x)
          exact (le_sup' (fun u : Place.Above (algebraMap K E) v => ∑ i : ι, u.1.abv (ω i))
            (mem_univ w)).trans (le_max_right ..)
    have hloc_dn (v : Place K) : f_weil v ≤ b_dn v * f_tor v := by
      unfold f_tor localToricHeight localToricHeightLocal f_weil b_dn
      change _ / D_loc v ≤ _ * (_ / D_loc v)
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (hD_pos v).le
      rw [← mul_pow]
      set Mt : ℝ := univ.sup' univ_nonempty
        fun w : Place.Above (algebraMap K E) v => ‖(t w.1 : w.1.Completion)‖
      have hMt0 : 0 ≤ Mt := by
        let w₀ : Place.Above (algebraMap K E) v := Classical.arbitrary _
        exact (norm_nonneg _).trans
          (le_sup' (fun w : Place.Above (algebraMap K E) v => ‖(t w.1 : w.1.Completion)‖)
            (mem_univ w₀))
      refine pow_le_pow_left₀ (v.abvMax_nonneg x) ?_ _
      rw [abvMax_eq_sup' hi_ne v x]
      refine sup'_le hi_ne _ fun i _ => ?_
      have hxi : algebraMap K v.Completion (x i) =
          localReprBasis ω v (fun w => (t w.1 : w.1.Completion)) i := by
        rw [← localBasisEquiv_symm_eq, hx_symm]
      rw [← Place.norm_algebraMap v (x i), hxi]
      change ‖∑ w : Place.Above (algebraMap K E) v,
        Algebra.trace v.Completion w.1.Completion
          (algebraMap E w.1.Completion (ω.traceDual i) * (t w.1 : w.1.Completion))‖ ≤ _
      calc
        ‖∑ w : Place.Above (algebraMap K E) v,
            Algebra.trace v.Completion w.1.Completion
              (algebraMap E w.1.Completion (ω.traceDual i) * (t w.1 : w.1.Completion))‖
          ≤ ∑ w : Place.Above (algebraMap K E) v,
              ‖Algebra.trace v.Completion w.1.Completion
                (algebraMap E w.1.Completion (ω.traceDual i) * (t w.1 : w.1.Completion))‖ :=
          norm_sum_le _ _
        _ ≤ ∑ w : Place.Above (algebraMap K E) v,
              ((Fintype.card (w.1.Completion ≃ₐ[v.Completion] w.1.Completion) : ℝ) *
                w.1.abv (ω.traceDual i)) * Mt := by
          gcongr with w _
          have : IsGalois v.Completion w.1.Completion := Place.mapAlgebra_isGalois w.2
          set z : w.1.Completion :=
            algebraMap E w.1.Completion (ω.traceDual i) * (t w.1 : w.1.Completion)
          have htr : ‖Algebra.trace v.Completion w.1.Completion z‖ ≤
              (Fintype.card (w.1.Completion ≃ₐ[v.Completion] w.1.Completion) : ℝ) * ‖z‖ := by
            rw [← Place.norm_map (algebraMap K E) w.2
              (Algebra.trace v.Completion w.1.Completion z)]
            change ‖algebraMap v.Completion w.1.Completion
              (Algebra.trace v.Completion w.1.Completion z)‖ ≤ _
            rw [trace_eq_sum_automorphisms]
            refine (norm_sum_le _ _).trans ?_
            have hσ_eq (σ : w.1.Completion ≃ₐ[v.Completion] w.1.Completion) : ‖σ z‖ = ‖z‖ := by
              obtain ⟨g, rfl⟩ := (Place.stabilizerEquiv w.2).surjective σ
              change ‖Place.stabilizerEquiv w.2 g z‖ = ‖z‖
              rw [Place.stabilizerEquiv_apply, Place.norm_map]
            simp_rw [hσ_eq]
            simp [nsmul_eq_mul]
          refine htr.trans ?_
          dsimp only [z]
          rw [norm_mul, Place.norm_algebraMap, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (le_sup' (fun u : Place.Above (algebraMap K E) v => ‖(t u.1 : u.1.Completion)‖)
                (mem_univ w))
              (w.1.abv.nonneg _))
            (Nat.cast_nonneg _)
        _ = (∑ w : Place.Above (algebraMap K E) v,
              (Fintype.card (w.1.Completion ≃ₐ[v.Completion] w.1.Completion) : ℝ) *
                w.1.abv (ω.traceDual i)) * Mt := by
          rw [← sum_mul]
        _ ≤ max 1 (univ.sup' hi_ne fun j : ι =>
              ∑ w : Place.Above (algebraMap K E) v,
                (Fintype.card (w.1.Completion ≃ₐ[v.Completion] w.1.Completion) : ℝ) *
                  w.1.abv (ω.traceDual j)) * Mt := by
          refine mul_le_mul_of_nonneg_right ?_ hMt0
          exact (le_sup' (fun j : ι =>
            ∑ w : Place.Above (algebraMap K E) v,
              (Fintype.card (w.1.Completion ≃ₐ[v.Completion] w.1.Completion) : ℝ) *
                w.1.abv (ω.traceDual j)) (mem_univ i)).trans (le_max_right ..)
    let SK : Finset (Place K) :=
      S_bad ∪
        (hasFiniteMulSupport_localToricHeight (K := K) t).toFinset ∪
        (Place.hasFiniteMulSupport_abvMax_pow (Set.finite_range x) hx).toFinset ∪
        t.finite_moduleCharacter.toFinset.image (Place.comap (algebraMap K E))
    have hS_sub : S_bad ⊆ SK :=
      subset_union_left.trans (subset_union_left.trans subset_union_left)
    have htor_prod : globalToricHeight K E t = ∏ v ∈ SK, f_tor v := by
      unfold globalToricHeight f_tor
      refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
      have hmem : v ∈ (hasFiniteMulSupport_localToricHeight (K := K) t).toFinset :=
        (hasFiniteMulSupport_localToricHeight (K := K) t).mem_toFinset.mpr hv
      exact Finset.mem_coe.mpr
        (mem_union_left _ (mem_union_left _ (mem_union_right _ hmem)))
    have hD_prod : ∏ v ∈ SK, D_loc v = 1 := by
      let SE : Finset (Place E) :=
        SK.biUnion fun v =>
          univ.map ⟨fun w : Place.Above (algebraMap K E) v => w.1, fun a b h => Subtype.ext h⟩
      have hsub_mc : Function.mulSupport (fun u : Place E => u.moduleCharacter (t u)) ⊆
          (SE : Set (Place E)) := by
        intro u hu
        have hu_in : u ∈ t.finite_moduleCharacter.toFinset :=
          t.finite_moduleCharacter.mem_toFinset.mpr hu
        have hv_in : u.comap (algebraMap K E) ∈ SK :=
          mem_union_right _ (mem_image_of_mem _ hu_in)
        exact Finset.mem_coe.mpr (mem_biUnion.mpr ⟨u.comap (algebraMap K E), hv_in,
          Finset.mem_map.mpr ⟨⟨u, rfl⟩, mem_univ _, rfl⟩⟩)
      have h1 : ∏ u ∈ SE, u.moduleCharacter (t u) = 1 := by
        rw [← finprod_eq_prod_of_mulSupport_subset _ hsub_mc]
        exact Idele.moduleCharacter_diag α
      rw [← h1]
      dsimp only [SE, D_loc]
      rw [prod_biUnion]
      · refine prod_congr rfl fun v _ => ?_
        rw [prod_map]; rfl
      · intro v₁ _ v₂ _ hne
        refine Finset.disjoint_left.mpr fun u hu₁ hu₂ => ?_
        obtain ⟨w₁, -, rfl⟩ := Finset.mem_map.mp hu₁
        obtain ⟨w₂, -, heq⟩ := Finset.mem_map.mp hu₂
        have hw12 : w₂.1 = w₁.1 := heq
        exact hne (w₁.2.symm.trans (hw12 ▸ w₂.2))
    have hweil_prod : Height.mulHeight x ^ Fintype.card ι = ∏ v ∈ SK, f_weil v := by
      rw [Place.mulHeight_eq (Set.finite_range x) hx]
      have hpow_prod : (∏ᶠ v : Place K, v.abvMax x ^ v.deg) =
          ∏ v ∈ SK, v.abvMax x ^ v.deg := by
        refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
        have hmem := (Place.hasFiniteMulSupport_abvMax_pow (Set.finite_range x) hx).mem_toFinset.mpr hv
        exact Finset.mem_coe.mpr (mem_union_left _ (mem_union_right _ hmem))
      rw [hpow_prod, ← prod_pow]
      dsimp only [f_weil]
      rw [prod_div_distrib, hD_prod, div_one]
      refine prod_congr rfl fun v _ => ?_
      rw [← pow_mul, mul_comm v.deg, hd_eq]
    rw [hP_toric, hP_weil, htor_prod, hweil_prod]
    have hsplit_tor : ∏ v ∈ SK, f_tor v =
        (∏ v ∈ S_bad, f_tor v) * (∏ v ∈ SK \ S_bad, f_tor v) :=
      (prod_sdiff hS_sub).symm |>.trans (mul_comm _ _)
    have hsplit_weil : ∏ v ∈ SK, f_weil v =
        (∏ v ∈ S_bad, f_weil v) * (∏ v ∈ SK \ S_bad, f_weil v) :=
      (prod_sdiff hS_sub).symm |>.trans (mul_comm _ _)
    have hout_eq : (∏ v ∈ SK \ S_bad, f_tor v) = ∏ v ∈ SK \ S_bad, f_weil v :=
      prod_congr rfl fun v hv => hf_eq_out v (mem_sdiff.mp hv).2
    rw [hsplit_tor, hsplit_weil, hout_eq]
    constructor
    · have hbd : ∏ v ∈ S_bad, f_weil v ≤ (∏ v ∈ S_bad, b_dn v) * ∏ v ∈ S_bad, f_tor v := by
        rw [← prod_mul_distrib]
        gcongr with v _
        · exact fun u _ => hf_weil_nonneg u
        · exact hloc_dn v
      have hbd_pos : 0 < ∏ v ∈ S_bad, b_dn v :=
        prod_pos fun v _ => zero_lt_one.trans_le (hb_dn_one v)
      dsimp only [C₁]
      rw [inv_mul_le_iff₀ hbd_pos, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hbd (prod_nonneg fun v _ => hf_weil_nonneg v)
    · have hbu : ∏ v ∈ S_bad, f_tor v ≤ C₂ * ∏ v ∈ S_bad, f_weil v := by
        dsimp only [C₂]
        rw [← prod_mul_distrib]
        gcongr with v _
        · exact fun u _ => hf_tor_nonneg u
        · exact hloc_up v
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hbu (prod_nonneg fun v _ => hf_weil_nonneg v)

private lemma projWeilAnticanonicalHeight_primToProj {ι : Type*} [Fintype ι]
    (hi : (univ : Finset ι).Nonempty) {x : ι → ℤ} (hx : IsPrimIntVec x) :
    projWeilAnticanonicalHeight (primToProj hx) =
      (univ.sup' hi fun i : ι => ((x i).natAbs : ℝ)) ^ Fintype.card ι := by
  let xℚ : ι → ℚ := fun i => (x i : ℚ)
  change Height.mulHeight xℚ ^ Fintype.card ι = _
  congr 1
  rw [Place.mulHeight_eq (Set.finite_range xℚ) hx.ratCast_ne_zero]
  simp_rw [Place.rat_deg, pow_one]
  let v_inf : InfinitePlace ℚ := Classical.ofNonempty
  rw [finprod_eq_single _ (.inf v_inf)]
  · rw [abvMax_eq_sup' hi (.inf v_inf) xℚ]
    refine sup'_congr hi rfl fun i _ => ?_
    have he : (Place.inf v_inf).abv (x i : ℚ) = ‖((x i : ℚ) : ℝ)‖ := by
      have h := v_inf.map_ratCast (x i : ℚ)
      rw [Rat.cast_id] at h
      exact h
    rw [he, Real.norm_eq_abs]
    change |(x i : ℝ)| = ((x i).natAbs : ℝ)
    rcases Int.natAbs_eq (x i) with h | h
    · conv_lhs => rw [h]
      simp
    · conv_lhs => rw [h]
      simp
  · rintro (w₀ | v₀) hne
    · exact (hne (Place.rat_base_injective rfl)).elim
    · rw [abvMax_eq_sup' hi (.fin v₀) xℚ]
      apply le_antisymm
      · exact sup'_le hi _ fun i _ => rat_finPlace_abv_intCast_le_one v₀ (x i)
      · by_contra hlt
        push Not at hlt
        have hall_dvd : v₀.resPrime.val ∣ univ.gcd (fun i : ι => (x i).natAbs) := by
          refine Finset.dvd_gcd fun i _ => ?_
          have hi_lt : v₀.abv (xℚ i) < 1 :=
            (le_sup' (fun j : ι => v₀.abv (xℚ j)) (mem_univ i)).trans_lt hlt
          have hi_mem : (x i : 𝓞 ℚ) ∈ v₀.asIdeal := (v₀.abv_lt_one_iff _).mp hi_lt
          exact Int.natCast_dvd.mp ((v₀.intCast_mem (x i)).mp hi_mem)
        rw [hx] at hall_dvd
        exact v₀.resPrime.property.not_dvd_one hall_dvd

/-- Over `ℚ`, for every `ℤ`-basis `ωℤ` of `𝓞 E`, `projToricHeight (ratBasisOfIntBasis ωℤ)` on
primitive integer vectors `x ∈ ℤ^ι_prim` is within positive constant factors of the naive
anticanonical coordinate height `(max_{i ∈ ι} |x_i|)^{|ι|}`. -/
theorem exists_projToricHeight_primToProj_asymp_sup_pow
    {E ι : Type*} [Field E] [NumberField E] [IsGalois ℚ E] [Fintype ι]
    (ωℤ : Module.Basis ι ℤ (𝓞 E)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {x : ι → ℤ} (hx : IsPrimIntVec x),
        C₁ * ((univ.sup' (basis_univ_nonempty (ratBasisOfIntBasis ωℤ))
            fun i : ι => ((x i).natAbs : ℝ)) ^ Fintype.card ι) ≤
          projToricHeight (ratBasisOfIntBasis ωℤ) (primToProj hx) ∧
        projToricHeight (ratBasisOfIntBasis ωℤ) (primToProj hx) ≤
          C₂ * ((univ.sup' (basis_univ_nonempty (ratBasisOfIntBasis ωℤ))
            fun i : ι => ((x i).natAbs : ℝ)) ^ Fintype.card ι) := by
  let ωℚ := ratBasisOfIntBasis ωℤ
  obtain ⟨C₁, C₂, hC₁, hC₂, hbound⟩ :=
    exists_projToricHeight_asymp_projWeilAnticanonicalHeight ωℚ
  refine ⟨C₁, C₂, hC₁, hC₂, fun {x} hx => ?_⟩
  simpa only [projWeilAnticanonicalHeight_primToProj (basis_univ_nonempty ωℚ) hx] using
    hbound (primToProj hx)

end RatAndComparison

end TruthMines.Results.NormFormCampanaManin
