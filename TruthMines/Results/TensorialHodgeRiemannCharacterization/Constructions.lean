/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TensorialHodgeRiemannCharacterization.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Hyperplane-Section Construction and Upgrade from Hard Lefschetz to Mixed Hard Lefschetz

Constructs the concrete hyperplane-section graded Poincaré duality algebra
`cutGPDA A L hpos : GradedPoincareDualityAlgebra n` on `A.Carrier ⧸ annIdeal A L` whenever
`L ∈ A.piece 1` satisfies `0 < A.deg (L ^ (n + 1))`, verifies `IsHyperplaneCutGPDA`, and proves
that single-polarization `SatisfiesHardLefschetz` across `TensorCutClosure A KA` automatically
upgrades to `SatisfiesMixedHardLefschetz` on every positively oriented open-cone member of
`TensorCutClosure A KA`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.TensorialHodgeRiemannCharacterization

open scoped BigOperators DirectSum

/-- Mixed Hard Lefschetz property (`MHL`) for `(A, K)`: for `0 ≤ 2k ≤ n` and every
`(n - 2k)`-tuple `L : Fin (n - 2k) → A.piece 1` in `K`, multiplication by `∏ i, L i` is a
bijection `A.piece k → A.piece (n - k)`. -/
def SatisfiesMixedHardLefschetz {n : ℕ} (A : GradedPoincareDualityAlgebra n)
    (K : Set (A.piece 1)) : Prop :=
  ∀ k : ℕ, 2 * k ≤ n → ∀ L : Fin (n - 2 * k) → A.piece 1,
    (∀ i, L i ∈ K) →
      IsLefschetzMultiplier A k (∏ i : Fin (n - 2 * k), (L i : A.Carrier))

/-- Mixed Hodge–Riemann bilinear relations (`MHR`) for `(A, K)`. -/
def SatisfiesMixedHodgeRiemann {n : ℕ} (A : GradedPoincareDualityAlgebra n)
    (K : Set (A.piece 1)) : Prop :=
  ∀ k : ℕ, 2 * k ≤ n → ∀ (L₀ : A.piece 1) (L : Fin (n - 2 * k) → A.piece 1),
    L₀ ∈ K → (∀ i, L i ∈ K) → ∀ z ∈ A.piece k,
      z ≠ 0 →
      (L₀ : A.Carrier) * (∏ i : Fin (n - 2 * k), (L i : A.Carrier)) * z = 0 →
        0 < (-1 : ℝ) ^ k *
          A.deg ((∏ i : Fin (n - 2 * k), (L i : A.Carrier)) * z * z)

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

theorem cutPieceOneMap_surjective (hpos : 0 < A.deg ((L : A.Carrier) ^ (n + 1))) :
    Function.Surjective (cutPieceOneMap A L hpos) := by
  intro z
  rcases z.2 with ⟨u, hu, hzu⟩
  refine ⟨⟨u, hu⟩, ?_⟩
  ext
  exact hzu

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

theorem isOpenConvexCone_cutCone {KA : Set (A.piece 1)}
    (hKA : IsOpenConvexCone KA) (hpos : 0 < A.deg ((L : A.Carrier) ^ (n + 1))) :
    IsOpenConvexCone (cutCone A L KA hpos) := by
  rw [cutCone_eq_image]
  exact isOpenConvexCone_map_surjective
    (cutPieceOneMap A L hpos) (cutPieceOneMap_surjective A L hpos) hKA

theorem isHyperplaneCutGPDA_cutGPDA (KA : Set (A.piece 1))
    (hpos : 0 < A.deg ((L : A.Carrier) ^ (n + 1))) :
    IsHyperplaneCutGPDA A KA L (cutGPDA A L hpos) (cutCone A L KA hpos) := by
  refine ⟨cutMk A L, Ideal.Quotient.mk_surjective, cutMk_eq_zero_iff A L,
    fun _ => rfl, fun _ => rfl, rfl⟩

/-- Any surjective hyperplane section of a standard-graded Poincaré duality algebra remains
standard graded. -/
theorem isStandardGraded_of_isHyperplaneCut {C : GradedPoincareDualityAlgebra n}
    {KA : Set (A.piece 1)} {KC : Set (C.piece 1)}
    (hStd : IsStandardGraded A)
    (hCut : IsHyperplaneCutGPDA A KA L C KC) :
    IsStandardGraded C := by
  rcases hCut with ⟨q, hq_surj, _, hpiece, _, _⟩
  unfold IsStandardGraded at hStd ⊢
  rw [eq_top_iff]
  intro z _
  rcases hq_surj z with ⟨x, rfl⟩
  have hx : x ∈ Algebra.adjoin ℝ (A.piece 1 : Set A.Carrier) := by
    rw [hStd]; trivial
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
  · intro a ha
    refine Algebra.subset_adjoin ?_
    rw [hpiece 1]
    exact ⟨a, ha, rfl⟩
  · intro r
    rw [AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ r
  · intro a b _ _ ha hb
    rw [map_add]
    exact Subalgebra.add_mem _ ha hb
  · intro a b _ _ ha hb
    rw [map_mul]
    exact Subalgebra.mul_mem _ ha hb

end HyperplaneCut

section UpgradeMixedHardLefschetz

/-- Single-polarization `SatisfiesHardLefschetz` across `TensorCutClosure A₀ KA₀` upgrades by
hyperplane-section induction to `SatisfiesMixedHardLefschetz` on every positively oriented
open-cone algebra `(X, KX)` in `TensorCutClosure A₀ KA₀`. -/
theorem satisfiesMixedHardLefschetz_of_tensorCutHardLefschetz
    {n₀ : ℕ} {A₀ : GradedPoincareDualityAlgebra n₀} {KA₀ : Set (A₀.piece 1)}
    (hAllHL : ∀ (m : ℕ) (C : GradedPoincareDualityAlgebra m) (KC : Set (C.piece 1)),
      TensorCutClosure A₀ KA₀ m C KC → SatisfiesHardLefschetz C KC) :
    ∀ (d m k : ℕ) (X : GradedPoincareDualityAlgebra m) (KX : Set (X.piece 1)),
      m - 2 * k = d →
      2 * k ≤ m →
      TensorCutClosure A₀ KA₀ m X KX →
      IsOpenConvexCone KX →
      (∃ L₀ ∈ KX, 0 < X.deg ((L₀ : X.Carrier) ^ m)) →
      ∀ L : Fin (m - 2 * k) → X.piece 1,
        (∀ i, L i ∈ KX) →
          IsLefschetzMultiplier X k (∏ i : Fin (m - 2 * k), (L i : X.Carrier)) := by
  intro d
  induction d with
  | zero =>
    intro m k X KX hd hk _ _ _ L _
    have hprod_mem : (∏ i : Fin (m - 2 * k), (L i : X.Carrier)) ∈ X.piece (m - 2 * k) :=
      prod_mem_piece_one X L
    rw [isLefschetzMultiplier_iff_inj X hk hprod_mem]
    intro x _ hx
    have hprod_one : (∏ i : Fin (m - 2 * k), (L i : X.Carrier)) = 1 := by
      have hempty : IsEmpty (Fin (m - 2 * k)) := by
        rw [hd]; infer_instance
      exact Finset.univ_eq_empty_iff.mpr hempty ▸ Finset.prod_empty
    simpa [hprod_one] using hx
  | succ d ih =>
    intro m k X KX hd hk hTC hCone hOrient L hL
    have hm_pos : 1 ≤ m := by omega
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨m', rfl⟩
    have hHL_X : SatisfiesHardLefschetz X KX := hAllHL (m' + 1) X KX hTC
    have hpos_all : ∀ M ∈ KX, 0 < X.deg ((M : X.Carrier) ^ (m' + 1)) := fun M hM =>
      deg_pow_pos_of_hardLefschetz X hCone.2.1 hOrient hHL_X hM
    let idx0 : Fin ((m' + 1) - 2 * k) := ⟨0, by omega⟩
    let Lfirst : X.piece 1 := L idx0
    have hLfirst_mem : Lfirst ∈ KX := hL idx0
    have hLfirst_pos : 0 < X.deg ((Lfirst : X.Carrier) ^ (m' + 1)) :=
      hpos_all Lfirst hLfirst_mem
    let X' := cutGPDA X Lfirst hLfirst_pos
    let KX' := cutCone X Lfirst KX hLfirst_pos
    have hTC' : TensorCutClosure A₀ KA₀ m' X' KX' :=
      TensorCutClosure.cut Lfirst X' KX' hTC hLfirst_mem hLfirst_pos
        (isHyperplaneCutGPDA_cutGPDA X Lfirst KX hLfirst_pos)
    have hCone' : IsOpenConvexCone KX' := isOpenConvexCone_cutCone X Lfirst hCone hLfirst_pos
    have hOrient' : ∃ M₀ ∈ KX', 0 < X'.deg ((M₀ : X'.Carrier) ^ m') := by
      refine ⟨cutPieceOneMap X Lfirst hLfirst_pos Lfirst, ⟨Lfirst, hLfirst_mem, rfl⟩, ?_⟩
      change 0 < cutDeg X Lfirst ((cutMk X Lfirst (Lfirst : X.Carrier)) ^ m')
      rw [← map_pow, cutDeg_mk, ← pow_succ']
      exact hLfirst_pos
    have hk' : 2 * k ≤ m' := by omega
    have hd' : m' - 2 * k = d := by omega
    let Ltail : Fin (m' - 2 * k) → X'.piece 1 := fun j =>
      cutPieceOneMap X Lfirst hLfirst_pos (L ⟨j.1 + 1, by omega⟩)
    have hLtail_mem : ∀ j, Ltail j ∈ KX' := fun j =>
      ⟨L ⟨j.1 + 1, by omega⟩, hL ⟨j.1 + 1, by omega⟩, rfl⟩
    have hMult' := ih m' k X' KX' hd' hk' hTC' hCone' hOrient' Ltail hLtail_mem
    have hprod_mem : (∏ i : Fin ((m' + 1) - 2 * k), (L i : X.Carrier)) ∈
        X.piece ((m' + 1) - 2 * k) :=
      prod_mem_piece_one X L
    rw [isLefschetzMultiplier_iff_inj X hk hprod_mem]
    intro x hx hprod_x
    have hsplit :
        (∏ i : Fin ((m' + 1) - 2 * k), (L i : X.Carrier)) =
          (Lfirst : X.Carrier) *
            (∏ j : Fin (m' - 2 * k), (L ⟨j.1 + 1, by omega⟩ : X.Carrier)) := by
      let e : Fin ((m' - 2 * k) + 1) ≃ Fin ((m' + 1) - 2 * k) :=
        finCongr (by omega)
      have h1 : (∏ i : Fin ((m' + 1) - 2 * k), (L i : X.Carrier)) =
          ∏ i : Fin ((m' - 2 * k) + 1), (L (e i) : X.Carrier) := by
        exact (Equiv.prod_comp e (fun i => (L i : X.Carrier))).symm
      rw [h1, Fin.prod_univ_succ]
      rfl
    rw [hsplit, mul_assoc] at hprod_x
    let x' : X'.Carrier := cutMk X Lfirst x
    have hmk_x_mem : x' ∈ X'.piece k := ⟨x, hx, rfl⟩
    have hmk_prod :
        (∏ j : Fin (m' - 2 * k), (Ltail j : X'.Carrier)) * x' = 0 := by
      change ((∏ j : Fin (m' - 2 * k), cutMk X Lfirst (L ⟨j.1 + 1, by omega⟩ : X.Carrier)) *
        cutMk X Lfirst x : X.Carrier ⧸ annIdeal X Lfirst) = 0
      rw [← map_prod, ← map_mul, cutMk_eq_zero_iff]
      exact hprod_x
    have hmk_x_zero : x' = 0 :=
      hMult'.2.1 x' hmk_x_mem hmk_prod
    have hLx_zero : (Lfirst : X.Carrier) * x = 0 :=
      (cutMk_eq_zero_iff X Lfirst x).mp hmk_x_zero
    have hLpow_x : (Lfirst : X.Carrier) ^ ((m' + 1) - 2 * k) * x = 0 := by
      have hexp : (m' + 1) - 2 * k = (m' - 2 * k) + 1 := by omega
      rw [hexp, pow_succ, mul_assoc, hLx_zero, mul_zero]
    exact (hHL_X k hk Lfirst hLfirst_mem).2.1 x hx hLpow_x

/-- Corollary: under `TensorCutClosure` Hard Lefschetz, every positively oriented open-cone member
of `TensorCutClosure A₀ KA₀` satisfies `SatisfiesMixedHardLefschetz`. -/
theorem satisfiesMixedHardLefschetz_on_closure
    {n₀ : ℕ} {A₀ : GradedPoincareDualityAlgebra n₀} {KA₀ : Set (A₀.piece 1)}
    (hAllHL : ∀ (m : ℕ) (C : GradedPoincareDualityAlgebra m) (KC : Set (C.piece 1)),
      TensorCutClosure A₀ KA₀ m C KC → SatisfiesHardLefschetz C KC)
    {m : ℕ} (X : GradedPoincareDualityAlgebra m) (KX : Set (X.piece 1))
    (hTC : TensorCutClosure A₀ KA₀ m X KX)
    (hCone : IsOpenConvexCone KX)
    (hOrient : ∃ L₀ ∈ KX, 0 < X.deg ((L₀ : X.Carrier) ^ m)) :
    SatisfiesMixedHardLefschetz X KX := by
  intro k hk L hL
  exact satisfiesMixedHardLefschetz_of_tensorCutHardLefschetz hAllHL
    (m - 2 * k) m k X KX rfl hk hTC hCone hOrient L hL

end UpgradeMixedHardLefschetz

end TruthMines.Results.TensorialHodgeRiemannCharacterization
