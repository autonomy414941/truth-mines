/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Transcendence.Shared.Compound
public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.IntegralMatrix
public import TruthMines.Core.LinearAlgebra.GeneralLinear.Basic
public import TruthMines.Core.NumberTheory.Arith.Place.RelativeLemmas

import TruthMines.Core.NumberTheory.Automorphic.LocalIntegralDeterminant

/-!
# Determinantal dominance for finite-place Cartan classes

The minor filtration supplies the lower-term bounds in the Satake basis.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Spherical

open Matrix
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open scoped BigOperators Classical

noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

local notation "F[" v "]" => Place.Completion (Place.fin v)
local notation "π[" v "]" => (FinPlace.uniformizer v : F[v])

/-- All size-k minors are divisible by the indicated integer uniformizer power. -/
def minorsBound (v : FinPlace K) (k : ℕ) (a : ℤ) (A : Matrix (Fin n) (Fin n) F[v]) : Prop :=
  π[v]^(-a) • A.compound k ∈ (Place.fin v).subring.matrix

theorem minorsBound_mul (v : FinPlace K) (k : ℕ) {a b : ℤ}
    {A B : Matrix (Fin n) (Fin n) F[v]} (hA : minorsBound v k a A) (hB : minorsBound v k b B) :
    minorsBound v k (a+b) (A*B) := by
  have hM : (π[v]^(-a) • A.compound k) * (π[v]^(-b) • B.compound k) =
      π[v]^(-(a+b)) • (A*B).compound k := by
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,← zpow_add₀ v.uniformizer.ne_zero,
      Matrix.compound_mul,show -a + -b = -(a+b) by omega]
  unfold minorsBound at *
  rw [← hM]
  exact ((Place.fin v).subring.matrix).mul_mem hA hB

theorem minorsBound_zero_of_integral (v : FinPlace K) (k : ℕ)
    {A : Matrix (Fin n) (Fin n) F[v]} (hA : A ∈ (Place.fin v).subring.matrix) :
    minorsBound v k 0 A := by
  let M : Matrix (Fin n) (Fin n) (Local.integers F[v]) := fun i j => ⟨A i j,hA i j⟩
  let j := (Local.integers F[v]).toSubring.subtype
  have hMap : A = M.map j := rfl
  unfold minorsBound
  rw [neg_zero,zpow_zero,one_smul,hMap,Matrix.compound_map]
  exact fun i l => (M.compound k i l).property

theorem minorsBound_left_integral (v : FinPlace K) (k : ℕ) (a : ℤ)
    (U : finitePlaceIntegralSubgroup n v) (A : Matrix (Fin n) (Fin n) F[v]) :
    minorsBound v k a (U.val.val * A) ↔ minorsBound v k a A := by
  have hu : minorsBound v k 0 U.val.val :=
    minorsBound_zero_of_integral v k (Minuscule.hasIntegralEntries_of_integralGroup v U)
  have hv : minorsBound v k 0 (U⁻¹).val.val :=
    minorsBound_zero_of_integral v k (Minuscule.hasIntegralEntries_of_integralGroup v U⁻¹)
  have he : (U⁻¹).val.val * U.val.val = 1 :=
    congrArg (fun g : FinitePlaceGL n v => g.val) (inv_mul_cancel U.val)
  constructor
  · intro h
    have hm := minorsBound_mul v k hv h
    rwa [zero_add,← mul_assoc,he,one_mul] at hm
  · intro h
    simpa only [zero_add] using minorsBound_mul v k hu h

theorem minorsBound_right_integral (v : FinPlace K) (k : ℕ) (a : ℤ)
    (U : finitePlaceIntegralSubgroup n v) (A : Matrix (Fin n) (Fin n) F[v]) :
    minorsBound v k a (A * U.val.val) ↔ minorsBound v k a A := by
  have hu : minorsBound v k 0 U.val.val :=
    minorsBound_zero_of_integral v k (Minuscule.hasIntegralEntries_of_integralGroup v U)
  have hv : minorsBound v k 0 (U⁻¹).val.val :=
    minorsBound_zero_of_integral v k (Minuscule.hasIntegralEntries_of_integralGroup v U⁻¹)
  have he : U.val.val * (U⁻¹).val.val = 1 :=
    congrArg (fun g : FinitePlaceGL n v => g.val) (mul_inv_cancel U.val)
  constructor
  · intro h
    have hm := minorsBound_mul v k h hv
    rwa [add_zero,mul_assoc,he,mul_one] at hm
  · intro h
    simpa only [add_zero] using minorsBound_mul v k h hu

private theorem uniformizerZPow_integral (v : FinPlace K) (t : ℤ) :
    π[v]^t ∈ (Place.fin v).subring ↔ 0 ≤ t := by
  change π[v]^t ∈ Local.integers F[v] ↔ _
  rw [Local.mem_integers]
  simpa only [v.ord_zpow, v.ord_uniformizer, mul_one, Units.val_zpow_eq_zpow_val] using
    (v.ord_nonneg_iff (v.uniformizer ^ t)).symm

private theorem product_uniformizer (v : FinPlace K) {ι : Type*}
    (S : Finset ι) (ell : ι → ℤ) : (∏ i ∈ S, π[v]^(ell i)) = π[v]^(∑ i ∈ S, ell i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add₀ v.uniformizer.ne_zero]

theorem minorsBound_diagonal (v : FinPlace K) (ell : Fin n → ℤ) (k : ℕ) (a : ℤ) :
    minorsBound v k a (Matrix.diagonal (fun i => π[v]^(ell i))) ↔
      ∀ I : Set.powersetCard (Fin n) k, a ≤ ∑ i ∈ I.val, ell i := by
  unfold minorsBound
  rw [Matrix.compound_diagonal]
  constructor
  · intro h I
    have hd := h I I
    change π[v]^(-a) * (Matrix.diagonal (fun J : Set.powersetCard (Fin n) k =>
      ∏ i ∈ J.val, π[v]^(ell i))) I I ∈ (Place.fin v).subring at hd
    rw [Matrix.diagonal_apply_eq,product_uniformizer,← zpow_add₀ v.uniformizer.ne_zero,
      uniformizerZPow_integral] at hd
    omega
  · intro h I J
    change π[v]^(-a) * (Matrix.diagonal (fun Q : Set.powersetCard (Fin n) k =>
      ∏ i ∈ Q.val, π[v]^(ell i))) I J ∈ (Place.fin v).subring
    by_cases hij : I = J
    · subst J
      rw [Matrix.diagonal_apply_eq,product_uniformizer,← zpow_add₀ v.uniformizer.ne_zero,
        uniformizerZPow_integral]
      have := h I
      omega
    · rw [Matrix.diagonal_apply_ne _ hij,mul_zero]
      exact (Place.fin v).subring.zero_mem

def prefixSum (ell : Fin n → ℤ) {k : ℕ} (hk : k ≤ n) : ℤ :=
  ∑ i : Fin k, ell (Fin.castLE hk i)

private theorem orderEmb_fin_index_le {k : ℕ} (e : Fin k ↪o Fin n) (i : Fin k) :
    i.val ≤ (e i).val := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hs : (e i.castSucc).val < (e i.succ).val := e.strictMono (Fin.castSucc_lt_succ (i := i))
      change i.val ≤ (e i.castSucc).val at ih
      change i.val + 1 ≤ (e i.succ).val
      omega

private theorem prefixSum_le_subsetSum (ell : Fin n → ℤ) (hm : Monotone ell)
    {k : ℕ} (hk : k ≤ n) (I : Set.powersetCard (Fin n) k) :
    prefixSum ell hk ≤ ∑ i ∈ I.val, ell i := by
  have hcard : I.val.card = k := I.property
  let e := I.val.orderIsoOfFin hcard
  have hsum : (∑ i : Fin k, ell (e i).val) = ∑ i ∈ I.val, ell i :=
    (e.toEquiv.sum_comp (fun i => ell i.val)).trans (Finset.sum_coe_sort _ _)
  rw [← hsum]
  unfold prefixSum
  exact Finset.sum_le_sum (fun i _ => hm (orderEmb_fin_index_le (I.val.orderEmbOfFin hcard) i))

theorem minorsBound_diagonal_prefix (v : FinPlace K) (ell : Fin n → ℤ) (hm : Monotone ell)
    {k : ℕ} (hk : k ≤ n) (a : ℤ) :
    minorsBound v k a (Matrix.diagonal (fun i => π[v]^(ell i))) ↔ a ≤ prefixSum ell hk := by
  rw [minorsBound_diagonal]
  constructor
  · intro h
    let e := (Fin.castLEOrderEmb hk).toEmbedding
    have hc : ((Finset.univ : Finset (Fin k)).map e).card = k := by simp
    let I : Set.powersetCard (Fin n) k :=
      ⟨Finset.univ.map e,hc⟩
    simpa [prefixSum,I,e,Finset.sum_map] using h I
  · intro h I
    exact h.trans (prefixSum_le_subsetSum ell hm hk I)

theorem prefixSum_succ (ell : Fin n → ℤ) {k : ℕ} (hk : k < n) :
    prefixSum ell (Nat.succ_le_of_lt hk) =
      prefixSum ell (Nat.le_of_lt hk) + ell ⟨k,hk⟩ := by
  unfold prefixSum
  rw [Fin.sum_univ_castSucc]
  rfl

theorem eq_of_all_prefixSums_eq (ell eta : Fin n → ℤ)
    (h : ∀ k : ℕ, ∀ hk : k ≤ n, prefixSum ell hk = prefixSum eta hk) : ell = eta := by
  funext i
  have h₀ := h i.val (Nat.le_of_lt i.isLt)
  have h₁ := h (i.val+1) (Nat.succ_le_of_lt i.isLt)
  rw [prefixSum_succ ell i.isLt,prefixSum_succ eta i.isLt,h₀] at h₁
  exact add_left_cancel h₁

theorem diagonal_exponents_unique (v : FinPlace K) (ell eta : Fin n → ℤ)
    (he : Monotone ell) (ht : Monotone eta)
    (U V : finitePlaceIntegralSubgroup n v)
    (h : Matrix.diagonal (fun i => π[v]^(eta i)) =
      U.val.val * Matrix.diagonal (fun i => π[v]^(ell i)) * V.val.val) : ell = eta := by
  apply eq_of_all_prefixSums_eq
  intro k hk
  have hI (a : ℤ) : a ≤ prefixSum eta hk ↔ a ≤ prefixSum ell hk := by
    rw [← minorsBound_diagonal_prefix v eta ht hk, ← minorsBound_diagonal_prefix v ell he hk,
      h,minorsBound_right_integral,minorsBound_left_integral]
  exact le_antisymm ((hI _).mpr le_rfl) ((hI _).mp le_rfl)

open TruthMines.Core.LinearAlgebra.GeneralLinear

def uniformizerDiagonal (v : FinPlace K) (ell : Fin n → ℤ) : FinitePlaceGL n v :=
  Gn.diag (fun i => v.uniformizer^(ell i))

theorem uniformizerDiagonal_matrix (v : FinPlace K) (ell : Fin n → ℤ) :
    (uniformizerDiagonal v ell).val = Matrix.diagonal (fun i => π[v]^(ell i)) := by
  simp [uniformizerDiagonal, Units.val_zpow_eq_zpow_val]

private theorem integral_det_order_zero (v : FinPlace K) (U : finitePlaceIntegralSubgroup n v) :
    v.ord (GeneralLinearGroup.det U.val) = 0 :=
  GodementJacquet.determinant_order_eq_zero_of_integral v U.val U.property

/-- The determinant degree of an actual uniformizer diagonal is the sum of its exponents. -/
theorem uniformizerDiagonal_det_order (v : FinPlace K) (ell : Fin n → ℤ) :
    v.ord (GeneralLinearGroup.det (uniformizerDiagonal v ell)) = ∑ i, ell i := by
  have h : (∏ i, v.uniformizer^(ell i)) = v.uniformizer^(∑ i,ell i) := by
    apply Units.ext
    simpa only [Units.coe_prod,Units.val_zpow_eq_zpow_val] using
      product_uniformizer v (Finset.univ : Finset (Fin n)) ell
  rw [uniformizerDiagonal, Gn.det_diag, h, v.ord_zpow, v.ord_uniformizer, mul_one]

private theorem translatedDiagonal_order (v : FinPlace K) (ell : Fin n → ℤ)
    (U V : finitePlaceIntegralSubgroup n v) :
    v.ord (GeneralLinearGroup.det (U.val * uniformizerDiagonal v ell * V.val)) = ∑ i, ell i := by
  simp [map_mul,integral_det_order_zero,uniformizerDiagonal_det_order]

private theorem translatedDiagonal_prefix (v : FinPlace K) (ell : Fin n → ℤ) (hm : Monotone ell)
    (U V : finitePlaceIntegralSubgroup n v) {k : ℕ} (hk : k ≤ n) (a : ℤ) :
    minorsBound v k a (U.val * uniformizerDiagonal v ell * V.val).val ↔ a ≤ prefixSum ell hk := by
  change minorsBound v k a (U.val.val * (uniformizerDiagonal v ell).val * V.val.val) ↔ _
  rw [minorsBound_right_integral,minorsBound_left_integral,uniformizerDiagonal_matrix,
    minorsBound_diagonal_prefix v ell hm hk]

/-- Any double coset occurring in a product has the same determinant degree and
the correct dominance bound for every ascending Cartan prefix. -/
theorem cartan_product_dominance (v : FinPlace K) (ell eta nu : Fin n → ℤ)
    (he : Monotone ell) (ht : Monotone eta) (hn : Monotone nu)
    {A B : FinitePlaceGL n v} (U V W X Y Z : finitePlaceIntegralSubgroup n v)
    (hA : A = U.val * uniformizerDiagonal v ell * V.val)
    (hB : B = W.val * uniformizerDiagonal v eta * X.val)
    (hAB : A * B = Y.val * uniformizerDiagonal v nu * Z.val) :
    (∑ i, nu i) = (∑ i, ell i) + (∑ i, eta i) ∧
      ∀ k : ℕ, ∀ hk : k ≤ n, prefixSum ell hk + prefixSum eta hk ≤ prefixSum nu hk := by
  constructor
  · rw [← translatedDiagonal_order v nu Y Z,← translatedDiagonal_order v ell U V,
      ← translatedDiagonal_order v eta W X,← hAB,← hA,← hB,map_mul,v.ord_mul]
  · intro k hk
    have ha := (translatedDiagonal_prefix v ell he U V hk _).mpr
      (show prefixSum ell hk ≤ prefixSum ell hk from le_rfl)
    have hb := (translatedDiagonal_prefix v eta ht W X hk _).mpr
      (show prefixSum eta hk ≤ prefixSum eta hk from le_rfl)
    rw [← hA] at ha
    rw [← hB] at hb
    have hc := minorsBound_mul v k ha hb
    change minorsBound v k (prefixSum ell hk + prefixSum eta hk) (A*B).val at hc
    rw [hAB,translatedDiagonal_prefix v nu hn Y Z hk] at hc
    exact hc

private def unitPart (v : FinPlace K) (x : F[v]ˣ) : F[v]ˣ :=
  x / v.uniformizer ^ v.ord x

private theorem unitPart_lift (v : FinPlace K) (x : F[v]ˣ) :
    ∃ u : (Local.integers F[v])ˣ,
      Units.map (Local.integers F[v]).toSubring.subtype.toMonoidHom u = unitPart v x := by
  have hz : v.ord (unitPart v x) = 0 := by
    simp [unitPart,FinPlace.ord_div,FinPlace.ord_zpow]
  have hn := (v.ord_eq_zero_iff _).mp hz
  let q : Local.integers F[v] := ⟨(unitPart v x : F[v]),Local.mem_integers.mpr hn.le⟩
  have hu : IsUnit q := Local.isUnit_iff_norm.mpr hn
  refine ⟨hu.unit,Units.ext ?_⟩
  exact congrArg (fun y : Local.integers F[v] => (y : F[v])) hu.unit_spec

private theorem normalizeCartanDiagonal (v : FinPlace K) (d : Fin n → F[v]ˣ)
    (h : ∀ i j : Fin n, i ≤ j → (d j : F[v]) / (d i : F[v]) ∈ Local.integers F[v]) :
    ∃ ell : Fin n → ℤ, Monotone ell ∧ ∃ U : finitePlaceIntegralSubgroup n v,
      Gn.diag d = uniformizerDiagonal v ell * U.val := by
  let ell := fun i => v.ord (d i)
  have hmono : Monotone ell := by
    intro i j hij
    have he : 0 ≤ v.ord (d j / d i) := (v.ord_nonneg_iff _).mpr
      (by simpa only [Units.val_div_eq_div_val] using Local.mem_integers.mp (h i j hij))
    rw [v.ord_div] at he
    exact sub_nonneg.mp he
  choose u hu using fun i => unitPart_lift v (d i)
  have hmap : GeneralLinearGroup.map (Local.integers F[v]).toSubring.subtype (Gn.diag u) =
      Gn.diag (fun i => unitPart v (d i)) := by
    rw [Gn.map_diag]
    exact congrArg (fun w : Fin n → F[v]ˣ => Gn.diag w) (funext hu)
  refine ⟨ell,hmono,⟨Gn.diag (fun i => unitPart v (d i)),⟨Gn.diag u,hmap⟩⟩,?_⟩
  rw [uniformizerDiagonal,← map_mul]
  apply congrArg (fun w : Fin n → F[v]ˣ => Gn.diag w)
  funext i
  change d i = v.uniformizer^(ell i) * unitPart v (d i)
  dsimp [unitPart,ell]
  rw [div_eq_mul_inv, mul_comm (v.uniformizer ^ v.ord (d i)),
    mul_assoc, inv_mul_cancel, mul_one]

theorem normalizedCoordinates_of_orderedCartan (v : FinPlace K) (g : FinitePlaceGL n v)
    (h : ∃ a ∈ finitePlaceIntegralSubgroup n v, ∃ b ∈ finitePlaceIntegralSubgroup n v,
      ∃ d : Fin n → F[v]ˣ,
        (∀ i j : Fin n, i ≤ j → (d j : F[v]) / (d i : F[v]) ∈ Local.integers F[v]) ∧
          g = a * Gn.diag d * b) :
    ∃ ell : Fin n → ℤ, Monotone ell ∧ ∃ U V : finitePlaceIntegralSubgroup n v,
      g = U.val * uniformizerDiagonal v ell * V.val := by
  obtain ⟨a,ha,b,hb,d,hd,hg⟩ := h
  obtain ⟨ell,hmono,u,hu⟩ := normalizeCartanDiagonal v d hd
  refine ⟨ell,hmono,⟨a,ha⟩,u * ⟨b,hb⟩,?_⟩
  change g = a * uniformizerDiagonal v ell * (u.val*b)
  rw [hg,hu]
  simp only [mul_assoc]

end

end TruthMines.Core.NumberTheory.Automorphic.Spherical
