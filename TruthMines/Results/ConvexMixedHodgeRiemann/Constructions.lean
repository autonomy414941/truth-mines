/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ConvexMixedHodgeRiemann.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Colon Hyperplane-Section Quotient `A / ann_A(L)`

Constructs the colon hyperplane-section graded Poincaré duality `ℝ`-algebra
`cutGPDA A L hpos : GradedPoincareDualityAlgebra n` on `A.Carrier ⧸ annIdeal A L` whenever
`L ∈ A.piece 1` satisfies `0 < A.deg (L ^ (n + 1))` (*IMRN* 2025 `rnaf183`, Lemma 2.6; Cattani
*IMRN* 2008 `rnn025`, Theorem 3.2), together with its projected degree-`1` set `cutCone`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ConvexMixedHodgeRiemann

open scoped BigOperators DirectSum

open scoped BigOperators DirectSum

section HyperplaneCut

variable {n : ℕ} (A : GradedPoincareDualityAlgebra (n + 1)) (L : A.piece 1)

/-- Annihilator ideal `{x ∈ A | L * x = 0}` of a degree-`1` element `L`. -/
def annIdeal : Ideal A.Carrier where
  carrier := {x : A.Carrier | (L : A.Carrier) * x = 0}
  add_mem' {a b} ha hb := by
    change (L : A.Carrier) * (a + b) = 0
    rw [mul_add, ha, hb, add_zero]
  zero_mem' := mul_zero (L : A.Carrier)
  smul_mem' c {x} hx := by
    change (L : A.Carrier) * (c * x) = 0
    rw [← mul_assoc, mul_comm (L : A.Carrier) c, mul_assoc, hx, mul_zero]

@[simp]
theorem mem_annIdeal_iff (x : A.Carrier) :
    x ∈ annIdeal A L ↔ (L : A.Carrier) * x = 0 :=
  Iff.rfl

/-- `annIdeal A L` is homogeneous: every homogeneous component of `x ∈ annIdeal A L` also lies in
`annIdeal A L`. -/
theorem decompose_mem_annIdeal {x : A.Carrier} (hx : x ∈ annIdeal A L) (k : ℕ) :
    ((DirectSum.decompose A.piece x k : A.piece k) : A.Carrier) ∈ annIdeal A L := by
  classical
  let d := DirectSum.decompose A.piece x
  have hsum_x : (∑ i ∈ d.support, ((d i : A.piece i) : A.Carrier)) = x := by
    simpa [d] using (DirectSum.sum_support_decompose A.piece x)
  have hLsum : (∑ i ∈ d.support, (L : A.Carrier) * ((d i : A.piece i) : A.Carrier)) = 0 := by
    rw [← Finset.mul_sum, hsum_x, (mem_annIdeal_iff A L x).mp hx]
  let proj1k : A.Carrier →+ A.Carrier :=
    { toFun := fun z => ((DirectSum.decompose A.piece z (1 + k) : A.piece (1 + k)) : A.Carrier)
      map_zero' := by simp
      map_add' := fun a b => by simp }
  have h0 : proj1k (∑ i ∈ d.support, (L : A.Carrier) * ((d i : A.piece i) : A.Carrier)) = 0 := by
    rw [hLsum, map_zero]
  rw [map_sum] at h0
  by_cases hk : k ∈ d.support
  · have hterm : ∀ i ∈ d.support,
        proj1k ((L : A.Carrier) * ((d i : A.piece i) : A.Carrier)) =
          if i = k then (L : A.Carrier) * ((d k : A.piece k) : A.Carrier) else 0 := by
      intro i _
      have hmem : (L : A.Carrier) * ((d i : A.piece i) : A.Carrier) ∈ A.piece (1 + i) :=
        SetLike.mul_mem_graded L.2 (d i).2
      by_cases hik : i = k
      · subst hik
        simp only [↓reduceIte]
        exact DirectSum.decompose_of_mem_same A.piece hmem
      · have hne : 1 + i ≠ 1 + k := by omega
        simp only [hik, ↓reduceIte]
        exact DirectSum.decompose_of_mem_ne A.piece hmem hne
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' d.support k] at h0
    simpa [hk] using h0
  · have hdk0 : d k = 0 := DFinsupp.notMem_support_iff.mp hk
    change (L : A.Carrier) * ((d k : A.piece k) : A.Carrier) = 0
    rw [hdk0, ZeroMemClass.coe_zero, mul_zero]

/-- Quotient `ℝ`-algebra map `A →ₐ[ℝ] A ⧸ annIdeal A L`. -/
abbrev cutMk : A.Carrier →ₐ[ℝ] (A.Carrier ⧸ annIdeal A L) :=
  Ideal.Quotient.mkₐ ℝ (annIdeal A L)

theorem cutMk_eq_zero_iff (x : A.Carrier) :
    cutMk A L x = 0 ↔ (L : A.Carrier) * x = 0 := by
  change Ideal.Quotient.mk (annIdeal A L) x = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_annIdeal_iff]

/-- Homogeneous degree-`k` submodule of `A ⧸ annIdeal A L`. -/
def cutPiece (k : ℕ) : Submodule ℝ (A.Carrier ⧸ annIdeal A L) :=
  (A.piece k).map (cutMk A L).toLinearMap

/-- Homogeneous degree-`k` projection `A.piece k →ₗ[ℝ] cutPiece A L k`. -/
noncomputable def cutPieceProj (k : ℕ) : A.piece k →ₗ[ℝ] cutPiece A L k where
  toFun u := ⟨cutMk A L u.1, Submodule.mem_map_of_mem u.2⟩
  map_add' u₁ u₂ := by ext; exact map_add (cutMk A L) u₁.1 u₂.1
  map_smul' c u := by ext; exact map_smul (cutMk A L) c u.1

/-- Direct-sum map lifting `DirectSum.decomposeLinearEquiv A.piece` to `A ⧸ annIdeal A L`. -/
noncomputable def cutDecompPre : A.Carrier →ₗ[ℝ] ⨁ k : ℕ, cutPiece A L k :=
  (DirectSum.toModule ℝ ℕ (⨁ k : ℕ, cutPiece A L k) fun k =>
    (DirectSum.lof ℝ ℕ (fun i => ↥(cutPiece A L i)) k).comp (cutPieceProj A L k)).comp
    (DirectSum.decomposeLinearEquiv A.piece).toLinearMap

theorem annIdeal_le_ker_cutDecompPre :
    ∀ x ∈ annIdeal A L, cutDecompPre A L x = 0 := by
  intro x hx
  classical
  let d : ⨁ k : ℕ, A.piece k := DirectSum.decomposeLinearEquiv A.piece x
  have hsum : d = ∑ k ∈ d.support, DirectSum.lof ℝ ℕ (fun i => ↥(A.piece i)) k (d k) := by
    ext k
    by_cases hk : k ∈ d.support
    · simp [DirectSum.lof_eq_of, DirectSum.of_apply, hk]
    · simp [DirectSum.lof_eq_of, DirectSum.of_apply, hk,
        DFinsupp.notMem_support_iff.mp hk]
  change (DirectSum.toModule ℝ ℕ _ _) d = 0
  rw [hsum, map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [DirectSum.toModule_lof, LinearMap.comp_apply]
  have hmem : ((d k : A.piece k) : A.Carrier) ∈ annIdeal A L :=
    decompose_mem_annIdeal A L hx k
  have hmk0 : cutMk A L ((d k : A.piece k) : A.Carrier) = 0 :=
    (cutMk_eq_zero_iff A L _).mpr hmem
  have hu0 : cutPieceProj A L k (d k) = 0 := Subtype.ext hmk0
  rw [hu0, map_zero]

/-- Helper lifting an `ℝ`-linear map `A.Carrier →ₗ[ℝ] M` vanishing on `annIdeal A L` to
`A.Carrier ⧸ annIdeal A L` without `restrictScalars` quotient overhead. -/
noncomputable def liftAnnQuot {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (f : A.Carrier →ₗ[ℝ] M) (hf : ∀ x ∈ annIdeal A L, f x = 0) :
    (A.Carrier ⧸ annIdeal A L) →ₗ[ℝ] M where
  toFun z :=
    Quotient.liftOn' z f fun a b hab => by
      have hmk : Ideal.Quotient.mk (annIdeal A L) a = Ideal.Quotient.mk (annIdeal A L) b :=
        Quotient.sound' hab
      have hsub : a - b ∈ annIdeal A L := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hmk, sub_self]
      have ha : a = (a - b) + b := (sub_add_cancel a b).symm
      calc
        f a = f ((a - b) + b) := congrArg f ha
        _ = f (a - b) + f b := map_add f (a - b) b
        _ = 0 + f b := by rw [hf (a - b) hsub]
        _ = f b := zero_add (f b)
  map_add' z₁ z₂ := Quotient.inductionOn₂' z₁ z₂ fun a b => map_add f a b
  map_smul' c z := Quotient.inductionOn' z fun a => map_smul f c a

@[simp]
theorem liftAnnQuot_mk {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (f : A.Carrier →ₗ[ℝ] M) (hf : ∀ x ∈ annIdeal A L, f x = 0) (x : A.Carrier) :
    liftAnnQuot A L f hf (cutMk A L x) = f x :=
  rfl

/-- Linear decomposition map `(A ⧸ annIdeal A L) →ₗ[ℝ] ⨁ k, cutPiece A L k`. -/
noncomputable def cutDecomp :
    (A.Carrier ⧸ annIdeal A L) →ₗ[ℝ] ⨁ k : ℕ, cutPiece A L k :=
  liftAnnQuot A L (cutDecompPre A L) (annIdeal_le_ker_cutDecompPre A L)

@[simp]
theorem cutDecomp_mk (x : A.Carrier) :
    cutDecomp A L (cutMk A L x) = cutDecompPre A L x :=
  rfl

theorem cutDecomp_left_inv (z : A.Carrier ⧸ annIdeal A L) :
    DirectSum.coeLinearMap (cutPiece A L) (cutDecomp A L z) = z := by
  refine Quotient.inductionOn' z fun x => ?_
  have hcomp :
      (DirectSum.coeLinearMap (cutPiece A L)).comp (cutDecompPre A L) =
        (cutMk A L).toLinearMap := by
    have h1 :
        ((DirectSum.coeLinearMap (cutPiece A L)).comp (cutDecompPre A L)).comp
          (DirectSum.decomposeLinearEquiv A.piece).symm.toLinearMap =
        (cutMk A L).toLinearMap.comp
          (DirectSum.decomposeLinearEquiv A.piece).symm.toLinearMap := by
      refine DirectSum.linearMap_ext ℝ fun k => ?_
      apply LinearMap.ext
      intro u
      have hsymm : (DirectSum.decomposeLinearEquiv A.piece).symm
          (DirectSum.lof ℝ ℕ (fun i => ↥(A.piece i)) k u) = (u : A.Carrier) := by
        change DirectSum.coeLinearMap A.piece (DirectSum.lof ℝ ℕ _ k u) = (u : A.Carrier)
        simp
      simp [cutDecompPre, cutPieceProj, hsymm]
    ext y
    have hy := LinearMap.congr_fun h1 (DirectSum.decomposeLinearEquiv A.piece y)
    simpa using hy
  exact LinearMap.congr_fun hcomp x

theorem cutDecomp_right_inv (d : ⨁ k : ℕ, cutPiece A L k) :
    cutDecomp A L (DirectSum.coeLinearMap (cutPiece A L) d) = d := by
  have hcomp :
      (cutDecomp A L).comp (DirectSum.coeLinearMap (cutPiece A L)) = LinearMap.id := by
    refine DirectSum.linearMap_ext ℝ fun k => ?_
    apply LinearMap.ext
    intro w
    rcases w.2 with ⟨u, hu, hwu⟩
    have hcoe : DirectSum.coeLinearMap (cutPiece A L)
        (DirectSum.lof ℝ ℕ (fun i => ↥(cutPiece A L i)) k w) = cutMk A L u := by
      simp [← hwu]
    have hdu : (DirectSum.decomposeLinearEquiv A.piece).toLinearMap u =
        DirectSum.lof ℝ ℕ (fun i => ↥(A.piece i)) k ⟨u, hu⟩ := by
      change DirectSum.decompose A.piece u = _
      simpa [DirectSum.lof_eq_of] using (DirectSum.decompose_of_mem A.piece hu)
    simp only [LinearMap.comp_apply, LinearMap.id_apply, hcoe, cutDecomp_mk]
    unfold cutDecompPre
    rw [LinearMap.comp_apply, hdu, DirectSum.toModule_lof, LinearMap.comp_apply]
    congr 1
    ext
    exact hwu
  exact LinearMap.congr_fun hcomp d

noncomputable instance cutGradedMonoid : SetLike.GradedMonoid (cutPiece A L) where
  one_mem := ⟨1, one_mem_piece_zero A, map_one (cutMk A L)⟩
  mul_mem i j gi gj hgi hgj := by
    rcases hgi with ⟨u, hu, rfl⟩
    rcases hgj with ⟨v, hv, rfl⟩
    exact ⟨u * v, SetLike.mul_mem_graded hu hv, map_mul (cutMk A L) u v⟩

noncomputable instance cutDecomposition : DirectSum.Decomposition (cutPiece A L) where
  decompose' := cutDecomp A L
  left_inv := cutDecomp_left_inv A L
  right_inv := cutDecomp_right_inv A L

noncomputable instance cutGradedAlgebra : GradedAlgebra (cutPiece A L) where

/-- Orientation functional `[x] ↦ A.deg (L * x)` on `A ⧸ annIdeal A L`. -/
noncomputable def cutDeg : (A.Carrier ⧸ annIdeal A L) →ₗ[ℝ] ℝ :=
  liftAnnQuot A L (A.deg.comp (LinearMap.mulLeft ℝ (L : A.Carrier)))
    (fun x hx => by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
      have hx0 : (L : A.Carrier) * x = 0 := hx
      rw [hx0, map_zero])

@[simp]
theorem cutDeg_mk (x : A.Carrier) :
    cutDeg A L (cutMk A L x) = A.deg ((L : A.Carrier) * x) :=
  rfl

/-- Concrete hyperplane-section graded Poincaré duality algebra `A ⧸ annIdeal A L` of formal
dimension `n`, given `0 < A.deg (L ^ (n + 1))`. -/
noncomputable def cutGPDA (hpos : 0 < A.deg ((L : A.Carrier) ^ (n + 1))) :
    GradedPoincareDualityAlgebra n where
  Carrier := A.Carrier ⧸ annIdeal A L
  commRing := inferInstance
  algebra := inferInstance
  finiteDimensional := Module.Finite.quotient ℝ ((annIdeal A L).restrictScalars ℝ)
  piece := cutPiece A L
  graded := cutGradedAlgebra A L
  connected := by
    constructor
    · unfold cutPiece
      rw [A.connected.1, Submodule.map_span, Set.image_singleton]
      simp
    · intro h10
      have hL0 : (L : A.Carrier) * 1 = 0 := (cutMk_eq_zero_iff A L 1).mp (by simpa using h10)
      rw [mul_one] at hL0
      have hpow0 : (L : A.Carrier) ^ (n + 1) = 0 := by
        rw [hL0, zero_pow (Nat.succ_ne_zero n)]
      rw [hpow0, map_zero] at hpos
      exact lt_irrefl 0 hpos
  vanish_gt := by
    intro k hnk
    rw [Submodule.eq_bot_iff]
    rintro z ⟨u, hu, rfl⟩
    by_cases hk : k = n + 1
    · subst hk
      have hmem : (L : A.Carrier) * u ∈ A.piece (1 + (n + 1)) :=
        SetLike.mul_mem_graded L.2 hu
      rw [A.vanish_gt (1 + (n + 1)) (by omega)] at hmem
      exact (cutMk_eq_zero_iff A L u).mpr hmem
    · rw [A.vanish_gt k (by omega)] at hu
      rw [hu, map_zero]
  deg := cutDeg A L
  deg_vanish := by
    intro k hkn z hz
    rcases hz with ⟨u, hu, rfl⟩
    change cutDeg A L (cutMk A L u) = 0
    rw [cutDeg_mk]
    exact A.deg_vanish (1 + k) (by omega) ((L : A.Carrier) * u) (SetLike.mul_mem_graded L.2 hu)
  poincare_duality := by
    constructor
    · intro k hkn z hz hpair
      rcases hz with ⟨u, hu, rfl⟩
      change cutMk A L u = 0
      rw [cutMk_eq_zero_iff]
      have hLu_mem : (L : A.Carrier) * u ∈ A.piece (k + 1) := by
        simpa [Nat.add_comm] using SetLike.mul_mem_graded L.2 hu
      refine A.poincare_duality.1 (k + 1) (by omega) ((L : A.Carrier) * u) hLu_mem fun v hv => ?_
      have hdeg_eq : (n + 1) - (k + 1) = n - k := by omega
      rw [hdeg_eq] at hv
      have hmv : cutMk A L v ∈ cutPiece A L (n - k) := ⟨v, hv, rfl⟩
      have h0 : cutDeg A L (cutMk A L u * cutMk A L v) = 0 := hpair (cutMk A L v) hmv
      rw [← map_mul, cutDeg_mk, ← mul_assoc] at h0
      exact h0
    · intro k hkn w hw hpair
      rcases hw with ⟨v, hv, rfl⟩
      change cutMk A L v = 0
      rw [cutMk_eq_zero_iff]
      have hLv_mem : (L : A.Carrier) * v ∈ A.piece ((n + 1) - k) := by
        have h1 : 1 + (n - k) = (n + 1) - k := by omega
        rw [← h1]
        exact SetLike.mul_mem_graded L.2 hv
      refine A.poincare_duality.2 k (by omega) ((L : A.Carrier) * v) hLv_mem fun u hu => ?_
      have hmu : cutMk A L u ∈ cutPiece A L k := ⟨u, hu, rfl⟩
      have h0 : cutDeg A L (cutMk A L u * cutMk A L v) = 0 := hpair (cutMk A L u) hmu
      have hmul : u * ((L : A.Carrier) * v) = (L : A.Carrier) * (u * v) := by ring
      rw [← map_mul, cutDeg_mk] at h0
      rw [hmul]
      exact h0

/-- Projected degree-`1` cone on `cutGPDA A L hpos`. -/
def cutCone (KA : Set (A.piece 1)) (hpos : 0 < A.deg ((L : A.Carrier) ^ (n + 1))) :
    Set ((cutGPDA A L hpos).piece 1) :=
  {z : (cutGPDA A L hpos).piece 1 | ∃ x ∈ KA, (z : (cutGPDA A L hpos).Carrier) = cutMk A L x.1}

/-- Degree-`1` linear surjection `A.piece 1 →ₗ[ℝ] (cutGPDA A L hpos).piece 1`. -/
noncomputable def cutPieceOneMap (hpos : 0 < A.deg ((L : A.Carrier) ^ (n + 1))) :
    A.piece 1 →ₗ[ℝ] (cutGPDA A L hpos).piece 1 where
  toFun x := ⟨cutMk A L x.1, x.1, x.2, rfl⟩
  map_add' x₁ x₂ := by ext; exact map_add (cutMk A L) x₁.1 x₂.1
  map_smul' c x := by ext; exact map_smul (cutMk A L) c x.1

theorem cutCone_eq_image (KA : Set (A.piece 1)) (hpos : 0 < A.deg ((L : A.Carrier) ^ (n + 1))) :
    cutCone A L KA hpos = (cutPieceOneMap A L hpos) '' KA := by
  ext z
  simp only [cutCone, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨x, hx, hzx⟩
    refine ⟨x, hx, ?_⟩
    ext
    exact hzx.symm
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩

theorem isHyperplaneCutGPDA_cutGPDA (KA : Set (A.piece 1))
    (hpos : 0 < A.deg ((L : A.Carrier) ^ (n + 1))) :
    IsHyperplaneCutGPDA A KA L (cutGPDA A L hpos) (cutCone A L KA hpos) := by
  refine ⟨cutMk A L, Ideal.Quotient.mk_surjective, cutMk_eq_zero_iff A L,
    fun _ => rfl, fun _ => rfl, rfl⟩

end HyperplaneCut

end TruthMines.Results.ConvexMixedHodgeRiemann
