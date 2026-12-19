import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Noetherian.Basic
import TruthMines.PvsNPCircuitReductions.FairSemiCircuitExtendedOps

/-!
# Basis-Free `𝔽₂` Live-Rank Quotient, Cheap-Coordinate Span Invariant, and `(12, 8, 5)` Potential

Formalizes the basis-free `𝔽₂`-linear-algebraic core of our `5n + 7 u₀ + 5 ≤ |C| + 12d` general
Boolean circuit lower bound inside the single fixed ambient vector space `ℕ →₀ ZMod 2`:

1. **Coordinate Projection `projOn C`, Equation Row-Space `eqRowSpace S`, and Live-Rank Quotient
   `eLive S R`**:
   defines `quotLiveSpace S R := (S.eqRowSpace ⊓ ker (projOn R)).map (projOn S.liveVars)` and
   `eLive S R := finrank (ZMod 2) (S.quotLiveSpace R)`, proving anti-monotonicity in `R` and the
   exact rank-nullity identity `eLive S R + rkOn S R = rkOn S (S.liveVars ∪ R)` for
   `Disjoint R S.liveVars`.
2. **Homogeneous Wire Impulse `wireImpulse S w` and Markovian Invariant `CheapSpanIndep S R`
   (`I_span`)**:
   proves the homogeneous equation law `∑ w ∈ S.eqTerms e, S.wireImpulse w = 0` for every
   `e ∈ S.eqIds`, defines `CheapSpanIndep S R` via `R.card`-dimensional projection onto
   `S.cheapCoords`, and proves the capacity bound `R.card ≤ S.cheapCoords.card` (ruling out
   pre-cashed pure both-active paired parity trees).
3. **Canonical `(12, 8, 5)` Discharging Potential `psiPotential S R : ℤ`**:
   proves the initial embedding upper bound
   `(ofFullBinaryCircuit C).psiPotential ∅ ≤ (C.numGates : ℤ) - 5 * n - 7 * u₀`,
   the terminal affine-disperser lower bound `-12 * (d : ℤ) + 5 ≤ S.psiPotential R` whenever
   `S.effDim ≤ d` (`neg_twelve_mul_dim_add_five_le_psiPotential_of_effDim_le`), and the master
   monotone-trajectory bridge (`five_mul_inputs_add_seven_unused_add_five_le_of_step`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace TruthMines.PvsNPCircuitReductions

local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ## Section A: Coordinate Projections in `ℕ →₀ ZMod 2` -/

/-- Coordinate projection `v ↦ ∑ x ∈ C, v x • single x 1` onto `C : Finset ℕ` in `ℕ →₀ ZMod 2`. -/
noncomputable def projOn (C : Finset ℕ) : (ℕ →₀ ZMod 2) →ₗ[ZMod 2] (ℕ →₀ ZMod 2) where
  toFun := fun v => ∑ x ∈ C, v x • Finsupp.single x (1 : ZMod 2)
  map_add' := fun _ _ => by
    simp only [Finsupp.coe_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' := fun _ _ => by
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.smul_sum, mul_smul]

lemma projOn_apply (C : Finset ℕ) (v : ℕ →₀ ZMod 2) (y : ℕ) :
    projOn C v y = if y ∈ C then v y else 0 := by
  unfold projOn
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Finsupp.finsetSum_apply,
    Finsupp.smul_single, smul_eq_mul, mul_one]
  by_cases hy : y ∈ C
  · simp only [hy, ↓reduceIte]
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hxy
      rw [Finsupp.single_eq_of_ne hxy.symm]
    · intro hnot
      exact (hnot hy).elim
  · simp only [hy, ↓reduceIte]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hxy : y ≠ x := fun h => hy (h ▸ hx)
    rw [Finsupp.single_eq_of_ne hxy]

lemma mem_ker_projOn_iff (C : Finset ℕ) (v : ℕ →₀ ZMod 2) :
    v ∈ LinearMap.ker (projOn C) ↔ ∀ x ∈ C, v x = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hv x hx
    have h0 : projOn C v x = 0 := by rw [hv]; rfl
    rw [projOn_apply] at h0
    simpa [hx] using h0
  · intro hv
    ext y
    rw [projOn_apply, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hy : y ∈ C
    · simp [hy, hv y hy]
    · simp [hy]

lemma ker_projOn_antitone {C₁ C₂ : Finset ℕ} (hsub : C₁ ⊆ C₂) :
    LinearMap.ker (projOn C₂) ≤ LinearMap.ker (projOn C₁) := by
  intro v hv
  rw [mem_ker_projOn_iff] at hv ⊢
  exact fun x hx => hv x (hsub hx)

lemma projOn_comp (C D : Finset ℕ) :
    (projOn C).comp (projOn D) = projOn (C ∩ D) := by
  ext v y
  simp only [LinearMap.comp_apply, projOn_apply, Finset.mem_inter]
  by_cases hyC : y ∈ C <;> by_cases hyD : y ∈ D <;> simp [hyC, hyD]

/-- Indicator vector `∑ x ∈ T, single x 1 : ℕ →₀ ZMod 2` of a finite wire set `T`. -/
noncomputable def finsetVec (T : Finset ℕ) : ℕ →₀ ZMod 2 :=
  ∑ x ∈ T, Finsupp.single x (1 : ZMod 2)

lemma finsetVec_apply (T : Finset ℕ) (y : ℕ) :
    finsetVec T y = if y ∈ T then 1 else 0 := by
  unfold finsetVec
  simp only [Finsupp.finsetSum_apply]
  by_cases hy : y ∈ T
  · simp only [hy, ↓reduceIte]
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hxy; rw [Finsupp.single_eq_of_ne hxy.symm]
    · intro hnot; exact (hnot hy).elim
  · simp only [hy, ↓reduceIte]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hxy : y ≠ x := fun h => hy (h ▸ hx)
    rw [Finsupp.single_eq_of_ne hxy]

/-- Finite-dimensionality and `≤ C.card` dimension bound for `range (projOn C)`. -/
lemma finiteDimensional_range_projOn (C : Finset ℕ) :
    Module.Finite (ZMod 2) (LinearMap.range (projOn C)) ∧
    Module.finrank (ZMod 2) (LinearMap.range (projOn C)) ≤ C.card := by
  let s : Finset (ℕ →₀ ZMod 2) := C.image (fun x => Finsupp.single x (1 : ZMod 2))
  have hEq : LinearMap.range (projOn C) = Submodule.span (ZMod 2) (s : Set (ℕ →₀ ZMod 2)) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      unfold projOn
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ (v x) ?_
      apply Submodule.subset_span
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx)
    · rw [Submodule.span_le]
      intro w hw
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hw) with ⟨x, hx, rfl⟩
      refine ⟨Finsupp.single x 1, ?_⟩
      ext y
      rw [projOn_apply]
      by_cases hy : y = x
      · subst hy; simp [hx]
      · rw [Finsupp.single_eq_of_ne hy, ite_self]
  rw [hEq]
  refine ⟨Module.Finite.span_of_finite (ZMod 2) s.finite_toSet, ?_⟩
  exact le_trans (finrank_span_finset_le_card s) Finset.card_image_le

lemma finiteDimensional_of_le_range_projOn (C : Finset ℕ)
    (W : Submodule (ZMod 2) (ℕ →₀ ZMod 2)) (hW : W ≤ LinearMap.range (projOn C)) :
    Module.Finite (ZMod 2) W := by
  let evalC : ↥W → (C → ZMod 2) := fun v x => v.1 x.1
  have hinj : Function.Injective evalC := by
    intro u v huv
    apply Subtype.ext
    ext y
    by_cases hy : y ∈ C
    · exact congrFun huv ⟨y, hy⟩
    · rcases hW u.2 with ⟨wu, hwu⟩
      rcases hW v.2 with ⟨wv, hwv⟩
      rw [← hwu, ← hwv, projOn_apply, projOn_apply]
      simp [hy]
  have hfin : Finite ↥W := Finite.of_injective evalC hinj
  have hnoeth : @IsNoetherian (ZMod 2) ↥W _ _ W.module :=
    @isNoetherian_of_finite (ZMod 2) ↥W _ _ W.module hfin
  exact @Module.IsNoetherian.finite (ZMod 2) ↥W _ _ W.module hnoeth

/-- Submodule Rank-Nullity over `ZMod 2`: for any finite-dimensional submodule `U` of `ℕ →₀ ZMod 2`
and any linear map `f`, `finrank (U.map f) + finrank ↥(U ⊓ ker f) = finrank U`. -/
lemma finrank_map_add_finrank_inf_ker
    (U : Submodule (ZMod 2) (ℕ →₀ ZMod 2)) [Module.Finite (ZMod 2) U]
    (f : (ℕ →₀ ZMod 2) →ₗ[ZMod 2] (ℕ →₀ ZMod 2)) :
    Module.finrank (ZMod 2) (U.map f) +
      Module.finrank (ZMod 2) ↥(U ⊓ LinearMap.ker f) =
    Module.finrank (ZMod 2) U := by
  have hrange : LinearMap.range (f.domRestrict U) = U.map f := by
    ext y
    simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Submodule.mem_map]
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  let eKer : ↥(LinearMap.ker (f.domRestrict U)) ≃ₗ[ZMod 2] ↥(U ⊓ LinearMap.ker f) :=
    { toFun := fun x => ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker (K := ZMod 2) (V := ↥U) (f.domRestrict U)
  rw [hrange, LinearEquiv.finrank_eq eKer] at hrn
  exact hrn

namespace FairSemiCircuit

/-! ## Section B: Equation Row-Space, Live-Rank Quotient `eLive`, and Rank-Nullity -/

/-- Equation row vector `∑ z ∈ S.eqTerms e, single z 1` in `ℕ →₀ ZMod 2`. -/
noncomputable def eqRow {n : ℕ} (S : FairSemiCircuit n) (e : ℕ) : ℕ →₀ ZMod 2 :=
  finsetVec (S.eqTerms e)

/-- Homogeneous equation row-space `span {eqRow S e | e ∈ S.eqIds}` in `ℕ →₀ ZMod 2`. -/
noncomputable def eqRowSpace {n : ℕ} (S : FairSemiCircuit n) :
    Submodule (ZMod 2) (ℕ →₀ ZMod 2) :=
  Submodule.span (ZMod 2) ((S.eqIds.image S.eqRow : Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2))

instance eqRowSpace_finite {n : ℕ} (S : FairSemiCircuit n) :
    Module.Finite (ZMod 2) S.eqRowSpace :=
  Module.Finite.span_of_finite (ZMod 2) (S.eqIds.image S.eqRow).finite_toSet

/-- Column-restricted equation rank `rank_{𝔽₂}(E(S)|_C)`. -/
noncomputable def rkOn {n : ℕ} (S : FairSemiCircuit n) (C : Finset ℕ) : ℕ :=
  Module.finrank (ZMod 2) (S.eqRowSpace.map (projOn C))

/-- Quotient live equation subspace `(eqRowSpace ⊓ ker (projOn R)).map (projOn S.liveVars)`. -/
noncomputable def quotLiveSpace {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ) :
    Submodule (ZMod 2) (ℕ →₀ ZMod 2) :=
  (S.eqRowSpace ⊓ LinearMap.ker (projOn R)).map (projOn S.liveVars)

/-- Live-rank quotient equation count `e_live(S, R) = dim_{𝔽₂}(quotLiveSpace S R)`. -/
noncomputable def eLive {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ) : ℕ :=
  Module.finrank (ZMod 2) (S.quotLiveSpace R)

lemma rkOn_le_card_cols {n : ℕ} (S : FairSemiCircuit n) (C : Finset ℕ) :
    S.rkOn C ≤ C.card := by
  have hle : S.eqRowSpace.map (projOn C) ≤ LinearMap.range (projOn C) := by
    rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩
  have : Module.Finite (ZMod 2) (LinearMap.range (projOn C)) :=
    (finiteDimensional_range_projOn C).1
  exact le_trans (Submodule.finrank_mono hle) (finiteDimensional_range_projOn C).2

lemma rkOn_le_card_eqIds {n : ℕ} (S : FairSemiCircuit n) (C : Finset ℕ) :
    S.rkOn C ≤ S.eqIds.card := by
  unfold rkOn eqRowSpace
  rw [Submodule.map_span]
  have himg :
      (projOn C) '' ((S.eqIds.image S.eqRow : Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2)) =
      ((S.eqIds.image (fun e => projOn C (S.eqRow e)) : Finset (ℕ →₀ ZMod 2)) :
        Set (ℕ →₀ ZMod 2)) := by
    ext v
    simp
  rw [himg]
  exact le_trans (finrank_span_finset_le_card _) Finset.card_image_le

lemma eLive_antitone {n : ℕ} (S : FairSemiCircuit n) {R₁ R₂ : Finset ℕ} (hsub : R₁ ⊆ R₂) :
    S.eLive R₂ ≤ S.eLive R₁ := by
  unfold eLive quotLiveSpace
  have hle :
      (S.eqRowSpace ⊓ LinearMap.ker (projOn R₂)).map (projOn S.liveVars) ≤
      (S.eqRowSpace ⊓ LinearMap.ker (projOn R₁)).map (projOn S.liveVars) :=
    Submodule.map_mono (inf_le_inf_left _ (ker_projOn_antitone hsub))
  have hrange :
      (S.eqRowSpace ⊓ LinearMap.ker (projOn R₁)).map (projOn S.liveVars) ≤
      LinearMap.range (projOn S.liveVars) := by
    rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩
  have : Module.Finite (ZMod 2)
      ((S.eqRowSpace ⊓ LinearMap.ker (projOn R₁)).map (projOn S.liveVars)) :=
    finiteDimensional_of_le_range_projOn S.liveVars _ hrange
  exact Submodule.finrank_mono hle

/-- **Exact Live-Rank Quotient Identity**:
for every `R` disjoint from `S.liveVars` (in particular every `R ⊆ S.u0Vars`),
`e_live(S, R) + rank(E|_R) = rank(E|_{live(S) ∪ R})`. -/
theorem eLive_add_rkOn_eq {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ)
    (hdisj : Disjoint R S.liveVars) :
    S.eLive R + S.rkOn R = S.rkOn (S.liveVars ∪ R) := by
  let U := S.eqRowSpace.map (projOn (S.liveVars ∪ R))
  have hU_fd : Module.Finite (ZMod 2) U :=
    finiteDimensional_of_le_range_projOn (S.liveVars ∪ R) U (by
      rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
  have hmap_R : U.map (projOn R) = S.eqRowSpace.map (projOn R) := by
    dsimp [U]
    rw [← Submodule.map_comp, projOn_comp]
    have hinter : R ∩ (S.liveVars ∪ R) = R :=
      Finset.inter_eq_left.mpr Finset.subset_union_right
    rw [hinter]
  have hker_R : U ⊓ LinearMap.ker (projOn R) = S.quotLiveSpace R := by
    ext y
    simp only [U, quotLiveSpace, Submodule.mem_inf, Submodule.mem_map]
    constructor
    · rintro ⟨⟨v, hv_eq, rfl⟩, hy_ker⟩
      have hv_ker : v ∈ LinearMap.ker (projOn R) := by
        rw [mem_ker_projOn_iff] at hy_ker ⊢
        intro x hx
        have h1 := hy_ker x hx
        rw [projOn_apply] at h1
        simpa [Finset.mem_union_right _ hx] using h1
      refine ⟨v, ⟨hv_eq, hv_ker⟩, ?_⟩
      ext z
      rw [projOn_apply, projOn_apply]
      by_cases hzL : z ∈ S.liveVars
      · simp [hzL, Finset.mem_union_left R hzL]
      · by_cases hzR : z ∈ R
        · have hvz0 : v z = 0 := (mem_ker_projOn_iff R v).mp hv_ker z hzR
          simp [hzL, hzR, hvz0]
        · simp [hzL, hzR]
    · rintro ⟨v, ⟨hv_eq, hv_ker⟩, rfl⟩
      have hsame : projOn (S.liveVars ∪ R) v = projOn S.liveVars v := by
        ext z
        rw [projOn_apply, projOn_apply]
        by_cases hzL : z ∈ S.liveVars
        · simp [hzL, Finset.mem_union_left R hzL]
        · by_cases hzR : z ∈ R
          · have hvz0 : v z = 0 := (mem_ker_projOn_iff R v).mp hv_ker z hzR
            simp [hzL, hzR, hvz0]
          · simp [hzL, hzR]
      refine ⟨⟨v, hv_eq, hsame⟩, ?_⟩
      rw [mem_ker_projOn_iff]
      intro x hx
      have hx_notL : x ∉ S.liveVars := Finset.disjoint_left.mp hdisj hx
      rw [projOn_apply]
      simp [hx_notL]
  have hrn := finrank_map_add_finrank_inf_ker U (projOn R)
  rw [hmap_R, hker_R] at hrn
  unfold eLive rkOn
  dsimp [U] at hrn
  omega

/-! ## Section C: Block Rank Lower Bound `|auxVars ∩ u0Vars| ≤ rk0`, Wire Impulse, and `I_span` -/

/-- Auxiliary-uniqueness implies that `eqRowSpace` projected onto `S.auxVars ∩ S.u0Vars` has full
dimension `(S.auxVars ∩ S.u0Vars).card`, and hence `(S.auxVars ∩ S.u0Vars).card ≤ S.rkOn S.u0Vars`. -/
theorem card_aux_inter_u0_le_rkOn_u0 {n : ℕ} (S : FairSemiCircuit n) :
    (S.auxVars ∩ S.u0Vars).card ≤ S.rkOn S.u0Vars := by
  let A0 : Finset ℕ := S.auxVars ∩ S.u0Vars
  suffices hsurj : LinearMap.range (projOn A0) ≤ S.eqRowSpace.map (projOn A0) by
    have hbasis_eq :
        Module.finrank (ZMod 2) (LinearMap.range (projOn A0)) = A0.card := by
      let bVec : A0 → ℕ →₀ ZMod 2 := fun x => Finsupp.single x.1 (1 : ZMod 2)
      have hli : LinearIndependent (ZMod 2) bVec := by
        rw [linearIndependent_iff']
        intro s g hsum i hi
        have hval : (∑ j ∈ s, g j • bVec j) i.1 = 0 := by rw [hsum]; rfl
        simp only [bVec, Finsupp.finsetSum_apply, Finsupp.smul_single, smul_eq_mul, mul_one] at hval
        rw [Finset.sum_eq_single i] at hval
        · simpa using hval
        · intro j _ hji
          have hne : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
          rw [Finsupp.single_eq_of_ne hne]
        · intro hnot; exact (hnot hi).elim
      have hspan : Submodule.span (ZMod 2) (Set.range bVec) = LinearMap.range (projOn A0) := by
        apply le_antisymm
        · rw [Submodule.span_le]
          rintro _ ⟨⟨x, hx⟩, rfl⟩
          refine ⟨Finsupp.single x 1, ?_⟩
          ext y
          rw [projOn_apply]
          by_cases hy : y = x
          · subst hy; simp [bVec, hx]
          · dsimp [bVec]
            rw [Finsupp.single_eq_of_ne hy, ite_self]
        · rintro _ ⟨v, rfl⟩
          unfold projOn
          simp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [← Finset.sum_attach (s := A0)]
          refine Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ (v x.1) ?_
          exact Submodule.subset_span ⟨x, rfl⟩
      rw [← hspan, finrank_span_eq_card hli, Fintype.card_coe]
    have hmap_le : (S.eqRowSpace.map (projOn S.u0Vars)).map (projOn A0) =
        S.eqRowSpace.map (projOn A0) := by
      rw [← Submodule.map_comp, projOn_comp]
      have hinter : A0 ∩ S.u0Vars = A0 :=
        Finset.inter_eq_left.mpr Finset.inter_subset_right
      rw [hinter]
    have hfd_u0 : Module.Finite (ZMod 2) (S.eqRowSpace.map (projOn S.u0Vars)) :=
      finiteDimensional_of_le_range_projOn S.u0Vars _ (by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
    have hrn := finrank_map_add_finrank_inf_ker
      (S.eqRowSpace.map (projOn S.u0Vars)) (projOn A0)
    rw [hmap_le] at hrn
    have hfd_mapA0 : Module.Finite (ZMod 2) (S.eqRowSpace.map (projOn A0)) :=
      finiteDimensional_of_le_range_projOn A0 _ (by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
    have hmono : A0.card ≤ Module.finrank (ZMod 2) (S.eqRowSpace.map (projOn A0)) := by
      rw [← hbasis_eq]
      exact Submodule.finrank_mono hsurj
    dsimp [A0] at hmono hrn
    unfold rkOn
    omega
  -- Prove surjectivity `range (projOn A0) ≤ S.eqRowSpace.map (projOn A0)` via finite-dimensional duality
  -- from `S.auxOp_bijective`: the linear map `auxVars → eqIds` is bijective, so every linear
  -- functional on `auxVars` (hence every indicator vector on `A0 ⊆ auxVars`) is a linear combination
  -- of the equation rows restricted to `auxVars` (and hence restricted to `A0`)!
  rintro _ ⟨v, rfl⟩
  let fTarget : S.auxVars → ZMod 2 := fun z => if z.1 ∈ A0 then v z.1 else 0
  -- Dual of `S.auxOp : (S.auxVars → ZMod 2) → (S.eqIds → ZMod 2)`!
  -- Using `(S.auxOp_bijective)`: let `invAux` be the inverse of `S.auxOp`; then for any `w : S.auxVars → ZMod 2`,
  -- `w = invAux (S.auxOp w)`, so `∑ z : S.auxVars, fTarget z * w z` is a linear functional of `S.auxOp w`!
  let invAux : (S.eqIds → ZMod 2) → (S.auxVars → ZMod 2) :=
    Function.surjInv S.auxOp_bijective.2
  have hleft_inv : ∀ w : S.auxVars → ZMod 2, invAux (S.auxOp w) = w := fun w =>
    S.auxOp_bijective.1 (Function.surjInv_eq S.auxOp_bijective.2 (S.auxOp w))
  let cCoeff : S.eqIds → ZMod 2 := fun e =>
    ∑ z : S.auxVars, fTarget z * invAux (fun e' => if e' = e then 1 else 0) z
  have hlin_inv : ∀ y : S.eqIds → ZMod 2,
      (∑ z : S.auxVars, fTarget z * invAux y z) = ∑ e : S.eqIds, cCoeff e * y e := by
    intro y
    have hy_decomp : y = ∑ e : S.eqIds, fun e' => y e * (if e' = e then 1 else 0) := by
      ext e'
      rw [Finset.sum_apply, Finset.sum_eq_single e']
      · simp
      · intro e _ hne; simp [hne.symm]
      · intro hnot; exact (hnot (Finset.mem_univ e')).elim
    have hauxOp_lin :
        S.auxOp (fun z => ∑ e : S.eqIds,
          y e * invAux (fun e' => if e' = e then 1 else 0) z) = y := by
      ext e'
      unfold auxOp
      calc
        (∑ z ∈ S.auxVars.attach,
            if z.val ∈ S.eqTerms e'.val then
              ∑ x : S.eqIds, y x * invAux (fun e'' => if e'' = x then 1 else 0) z
            else 0)
            = ∑ z ∈ S.auxVars.attach, ∑ x : S.eqIds,
                y x * (if z.val ∈ S.eqTerms e'.val then
                  invAux (fun e'' => if e'' = x then 1 else 0) z else 0) := by
              refine Finset.sum_congr rfl fun z _ => ?_
              by_cases hze : z.val ∈ S.eqTerms e'.val
              · simp only [hze, ↓reduceIte]
              · simp [hze]
        _ = ∑ x : S.eqIds, y x * S.auxOp (invAux (fun e'' => if e'' = x then 1 else 0)) e' := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [← Finset.mul_sum]
              rfl
        _ = y e' := by
              conv_rhs => rw [hy_decomp]
              rw [Finset.sum_apply]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Function.surjInv_eq S.auxOp_bijective.2]
    have hinv_eq :
        invAux y = fun z => ∑ e : S.eqIds, y e * invAux (fun e' => if e' = e then 1 else 0) z := by
      calc
        invAux y = invAux (S.auxOp (fun z => ∑ e : S.eqIds,
            y e * invAux (fun e' => if e' = e then 1 else 0) z)) := by rw [hauxOp_lin]
        _ = fun z => ∑ e : S.eqIds, y e * invAux (fun e' => if e' = e then 1 else 0) z :=
            hleft_inv _
    rw [hinv_eq]
    calc
      (∑ z : S.auxVars, fTarget z *
          (∑ e : S.eqIds, y e * invAux (fun e' => if e' = e then 1 else 0) z))
          = ∑ z : S.auxVars, ∑ e : S.eqIds,
              fTarget z * (y e * invAux (fun e' => if e' = e then 1 else 0) z) := by
            refine Finset.sum_congr rfl fun z _ => by rw [Finset.mul_sum]
      _ = ∑ e : S.eqIds, cCoeff e * y e := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ => ?_
            dsimp [cCoeff]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun z _ => by ring
  let rowComb : ℕ →₀ ZMod 2 := ∑ e : S.eqIds, cCoeff e • S.eqRow e.1
  have hmem_eq : rowComb ∈ S.eqRowSpace := by
    refine Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ (cCoeff e) ?_
    apply Submodule.subset_span
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ e.2)
  refine ⟨rowComb, hmem_eq, ?_⟩
  ext z
  rw [projOn_apply, projOn_apply]
  by_cases hzA : z ∈ A0
  · simp only [hzA, ↓reduceIte]
    have hz_aux : z ∈ S.auxVars := (Finset.mem_inter.mp hzA).1
    let wSingle : S.auxVars → ZMod 2 := fun q => if q.1 = z then 1 else 0
    have h1 := hlin_inv (S.auxOp wSingle)
    rw [hleft_inv wSingle] at h1
    have hlhs : (∑ q : S.auxVars, fTarget q * wSingle q) = v z := by
      rw [Finset.sum_eq_single ⟨z, hz_aux⟩]
      · simp [fTarget, wSingle, hzA]
      · intro q _ hne
        have hval_ne : q.1 ≠ z := fun h => hne (Subtype.ext h)
        simp [wSingle, hval_ne]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    have hrhs : (∑ e : S.eqIds, cCoeff e * S.auxOp wSingle e) = rowComb z := by
      dsimp [rowComb]
      rw [Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      congr 1
      unfold auxOp eqRow
      rw [finsetVec_apply, Finset.sum_eq_single ⟨z, hz_aux⟩]
      · simp [wSingle]
      · intro q _ hne
        have hval_ne : q.1 ≠ z := fun h => hne (Subtype.ext h)
        simp [wSingle, hval_ne]
      · intro hnot; exact (hnot (Finset.mem_attach _ ⟨z, hz_aux⟩)).elim
    rw [← hrhs, ← h1, hlhs]
  · simp [hzA]

/-- Gate-isolated unpaired column rank `rk₀(S) = rank_{𝔽₂}(E(S)|_{U₀(S)})`. -/
noncomputable def rk0 {n : ℕ} (S : FairSemiCircuit n) : ℕ :=
  S.rkOn S.u0Vars

/-- Kernel dimension `k_free(S) = |U₀(S)| - rk₀(S)` of free `U₀`-degrees of freedom. -/
noncomputable def kFree {n : ℕ} (S : FairSemiCircuit n) : ℕ :=
  S.u0Vars.card - S.rk0

lemma rk0_le_card_u0Vars {n : ℕ} (S : FairSemiCircuit n) :
    S.rk0 ≤ S.u0Vars.card :=
  S.rkOn_le_card_cols S.u0Vars

lemma card_u0Vars_eq {n : ℕ} (S : FairSemiCircuit n) :
    S.u0Vars.card =
      (S.unpairedParams ∩ S.u0Vars).card + (S.auxVars ∩ S.u0Vars).card := by
  have hdisj : Disjoint (S.unpairedParams ∩ S.u0Vars) (S.auxVars ∩ S.u0Vars) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact Finset.disjoint_left.mp S.disj_params_aux
      (Finset.sdiff_subset (Finset.mem_inter.mp hx1).1)
      (Finset.mem_inter.mp hx2).1
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_inter]
  constructor
  · intro hx
    rcases Finset.mem_filter.mp hx with ⟨hx_sdiff, _⟩
    rcases Finset.mem_sdiff.mp hx_sdiff with ⟨hx_base, hx_np⟩
    rcases Finset.mem_union.mp hx_base with hxp | hxa
    · exact Or.inl ⟨Finset.mem_sdiff.mpr ⟨hxp, hx_np⟩, hx⟩
    · exact Or.inr ⟨hxa, hx⟩
  · rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx

/-- Block-rank upper bound: `k_free(S) ≤ |unpairedParams(S) ∩ U₀(S)|`. -/
theorem kFree_le_card_unpairedParams_inter_u0 {n : ℕ} (S : FairSemiCircuit n) :
    S.kFree ≤ (S.unpairedParams ∩ S.u0Vars).card := by
  have hcard := S.card_u0Vars_eq
  have haux := S.card_aux_inter_u0_le_rkOn_u0
  unfold kFree rk0
  omega

/-- Fundamental `k_free` capacity bound: `k_free(S) ≤ |unpairedParams(S)|`. -/
theorem kFree_le_card_unpairedParams {n : ℕ} (S : FairSemiCircuit n) :
    S.kFree ≤ S.unpairedParams.card :=
  le_trans S.kFree_le_card_unpairedParams_inter_u0
    (Finset.card_le_card Finset.inter_subset_left)

/-- Effective active unpaired parameter count `r_act(S) = |unpairedParams(S)| - k_free(S)`. -/
noncomputable def rAct {n : ℕ} (S : FairSemiCircuit n) : ℕ :=
  S.unpairedParams.card - S.kFree

lemma kFree_add_rAct {n : ℕ} (S : FairSemiCircuit n) :
    S.kFree + S.rAct = S.unpairedParams.card := by
  have hle := S.kFree_le_card_unpairedParams
  unfold rAct
  omega

lemma card_unpairedParams_add_numPairs {n : ℕ} (S : FairSemiCircuit n) :
    S.unpairedParams.card + S.numPairs = S.effDim := by
  have h1 : S.unpairedParams.card = S.params.card - S.pairedVars.card :=
    Finset.card_sdiff_of_subset S.paired_sub
  have h2 := S.two_mul_numPairs_eq_card_pairedVars
  have hle : S.pairedVars.card ≤ S.params.card := Finset.card_le_card S.paired_sub
  unfold effDim
  omega

lemma kFree_add_rAct_add_numPairs {n : ℕ} (S : FairSemiCircuit n) :
    S.kFree + S.rAct + S.numPairs = S.effDim := by
  rw [S.kFree_add_rAct, S.card_unpairedParams_add_numPairs]

/-- Canonical auxiliary impulse relation row
`e_w + ∑ p ∈ S.params, S.homImpulse p w • e_p ∈ ℕ →₀ ZMod 2`. -/
noncomputable def auxImpulseRow {n : ℕ} (S : FairSemiCircuit n) (w : ℕ) : ℕ →₀ ZMod 2 :=
  Finsupp.single w (1 : ZMod 2) +
    ∑ p ∈ S.params, S.homImpulse p w • Finsupp.single p (1 : ZMod 2)

lemma auxImpulseRow_apply {n : ℕ} (S : FairSemiCircuit n) {w : ℕ} (hw : w ∈ S.auxVars) (x : ℕ) :
    S.auxImpulseRow w x =
      if x = w then 1 else if x ∈ S.params then S.homImpulse x w else 0 := by
  have hw_not_param : w ∉ S.params := fun hwp =>
    Finset.disjoint_left.mp S.disj_params_aux hwp hw
  unfold auxImpulseRow
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.finsetSum_apply,
    Finsupp.smul_single, smul_eq_mul, mul_one]
  by_cases hxw : x = w
  · subst hxw
    simp only [↓reduceIte, Finsupp.single_eq_same]
    have hsum0 : (∑ p ∈ S.params, Finsupp.single p (S.homImpulse p x) x) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have hne : x ≠ p := fun h => hw_not_param (h ▸ hp)
      rw [Finsupp.single_eq_of_ne hne]
    rw [hsum0, add_zero]
  · simp only [hxw, ↓reduceIte]
    rw [Finsupp.single_eq_of_ne hxw, zero_add]
    by_cases hxp : x ∈ S.params
    · simp only [hxp, ↓reduceIte]
      rw [Finset.sum_eq_single x]
      · simp
      · intro p _ hne; rw [Finsupp.single_eq_of_ne hne.symm]
      · intro hnot; exact (hnot hxp).elim
    · simp only [hxp, ↓reduceIte]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hne : x ≠ p := fun h => hxp (h ▸ hp)
      rw [Finsupp.single_eq_of_ne hne]

/-- Every canonical auxiliary impulse row `S.auxImpulseRow w` (`w ∈ S.auxVars`) belongs to
`S.eqRowSpace`. -/
theorem auxImpulseRow_mem_eqRowSpace {n : ℕ} (S : FairSemiCircuit n)
    {w : ℕ} (hw : w ∈ S.auxVars) :
    S.auxImpulseRow w ∈ S.eqRowSpace := by
  let invAux : (S.eqIds → ZMod 2) → (S.auxVars → ZMod 2) :=
    Function.surjInv S.auxOp_bijective.2
  have hleft_inv : ∀ u : S.auxVars → ZMod 2, invAux (S.auxOp u) = u := fun u =>
    S.auxOp_bijective.1 (Function.surjInv_eq S.auxOp_bijective.2 (S.auxOp u))
  let cCoeff : S.eqIds → ZMod 2 := fun e =>
    invAux (fun e' => if e' = e then 1 else 0) ⟨w, hw⟩
  have hlin : ∀ y : S.eqIds → ZMod 2,
      invAux y ⟨w, hw⟩ = ∑ e : S.eqIds, cCoeff e * y e := by
    intro y
    have hy_decomp : y = ∑ e : S.eqIds, fun e' => y e * (if e' = e then 1 else 0) := by
      ext e'
      rw [Finset.sum_apply, Finset.sum_eq_single e']
      · simp
      · intro e _ hne; simp [hne.symm]
      · intro hnot; exact (hnot (Finset.mem_univ e')).elim
    have hauxOp_lin :
        S.auxOp (fun z => ∑ e : S.eqIds,
          y e * invAux (fun e' => if e' = e then 1 else 0) z) = y := by
      ext e'
      unfold auxOp
      calc
        (∑ z ∈ S.auxVars.attach,
            if z.val ∈ S.eqTerms e'.val then
              ∑ x : S.eqIds, y x * invAux (fun e'' => if e'' = x then 1 else 0) z
            else 0)
            = ∑ z ∈ S.auxVars.attach, ∑ x : S.eqIds,
                y x * (if z.val ∈ S.eqTerms e'.val then
                  invAux (fun e'' => if e'' = x then 1 else 0) z else 0) := by
              refine Finset.sum_congr rfl fun z _ => ?_
              by_cases hze : z.val ∈ S.eqTerms e'.val
              · simp only [hze, ↓reduceIte]
              · simp [hze]
        _ = ∑ x : S.eqIds, y x * S.auxOp (invAux (fun e'' => if e'' = x then 1 else 0)) e' := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum]; rfl
        _ = y e' := by
              conv_rhs => rw [hy_decomp]
              rw [Finset.sum_apply]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Function.surjInv_eq S.auxOp_bijective.2]
    have hinv_eq :
        invAux y = fun z => ∑ e : S.eqIds, y e * invAux (fun e' => if e' = e then 1 else 0) z := by
      calc
        invAux y = invAux (S.auxOp (fun z => ∑ e : S.eqIds,
            y e * invAux (fun e' => if e' = e then 1 else 0) z)) := by rw [hauxOp_lin]
        _ = fun z => ∑ e : S.eqIds, y e * invAux (fun e' => if e' = e then 1 else 0) z :=
            hleft_inv _
    have hval := congrFun hinv_eq ⟨w, hw⟩
    dsimp at hval
    rw [hval]
    refine Finset.sum_congr rfl fun e _ => mul_comm _ _
  let rowComb : ℕ →₀ ZMod 2 := ∑ e : S.eqIds, cCoeff e • S.eqRow e.1
  have hmem : rowComb ∈ S.eqRowSpace := by
    refine Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ (cCoeff e) ?_
    apply Submodule.subset_span
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ e.2)
  suffices hEq : rowComb = S.auxImpulseRow w by
    rwa [← hEq]
  ext x
  rw [S.auxImpulseRow_apply hw]
  have hrow_apply : rowComb x = ∑ e : S.eqIds, (cCoeff e • S.eqRow e.1) x := by
    dsimp [rowComb]
    rw [Finsupp.finsetSum_apply]
    rfl
  rw [hrow_apply]
  by_cases hxa : x ∈ S.auxVars
  · have hx_not_p : x ∉ S.params := fun hxp =>
      Finset.disjoint_left.mp S.disj_params_aux hxp hxa
    let wSingle : S.auxVars → ZMod 2 := fun q => if q.1 = x then 1 else 0
    have h1 := hlin (S.auxOp wSingle)
    rw [hleft_inv wSingle] at h1
    have hrhs : (∑ e : S.eqIds, cCoeff e * S.auxOp wSingle e) =
        ∑ e : S.eqIds, (cCoeff e • S.eqRow e.1) x := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      congr 1
      unfold auxOp eqRow
      rw [finsetVec_apply, Finset.sum_eq_single ⟨x, hxa⟩]
      · simp [wSingle]
      · intro q _ hne
        have hval_ne : q.1 ≠ x := fun h => hne (Subtype.ext h)
        simp [wSingle, hval_ne]
      · intro hnot; exact (hnot (Finset.mem_attach _ ⟨x, hxa⟩)).elim
    rw [← hrhs, ← h1]
    dsimp [wSingle]
    by_cases hxw : x = w
    · subst hxw; simp
    · simp [hxw, Ne.symm hxw, hx_not_p]
  · have hxw : x ≠ w := fun h => hxa (h ▸ hw)
    by_cases hxp : x ∈ S.params
    · simp only [hxw, hxp, ↓reduceIte]
      let uImp : S.auxVars → ZMod 2 := fun q => S.homImpulse x q.1
      have h1 := hlin (S.auxOp uImp)
      rw [hleft_inv uImp] at h1
      dsimp [uImp] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      congr 1
      unfold auxOp eqRow
      rw [finsetVec_apply]
      have hsum_eq :
          (∑ z ∈ S.auxVars.attach, if z.val ∈ S.eqTerms e.1 then S.homImpulse x z.val else 0) =
          ∑ z ∈ S.eqTerms e.1 ∩ S.auxVars, S.homImpulse x z := by
        rw [Finset.sum_attach S.auxVars (fun z => if z ∈ S.eqTerms e.1 then S.homImpulse x z else 0),
          Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
      dsimp only [uImp]
      rw [hsum_eq, (S.homImpulse_spec x).2 e.1 e.2]
      simp [hxp]
    · simp only [hxw, hxp, ↓reduceIte]
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      have hx_not_e : x ∉ S.eqTerms e.1 := fun hxe => by
        rcases Finset.mem_union.mp (S.eqTerms_sub e.1 e.2 hxe) with hp | ha
        · exact hxp hp
        · exact hxa ha
      unfold eqRow
      rw [finsetVec_apply]
      simp [hx_not_e]

/-- Canonical basis theorem for `S.eqRowSpace`: the equation row-space has dimension
`S.auxVars.card = S.eqIds.card` and is spanned by `{S.auxImpulseRow w | w ∈ S.auxVars}`. -/
theorem eqRowSpace_eq_span_auxImpulseRow {n : ℕ} (S : FairSemiCircuit n) :
    S.eqRowSpace =
      Submodule.span (ZMod 2)
        ((S.auxVars.image S.auxImpulseRow : Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2)) ∧
    Module.finrank (ZMod 2) S.eqRowSpace = S.auxVars.card := by
  let W : Submodule (ZMod 2) (ℕ →₀ ZMod 2) :=
    Submodule.span (ZMod 2)
      ((S.auxVars.image S.auxImpulseRow : Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2))
  have hW_le : W ≤ S.eqRowSpace := by
    rw [Submodule.span_le]
    intro v hv
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨w, hw, rfl⟩
    exact S.auxImpulseRow_mem_eqRowSpace hw
  let b : S.auxVars → ℕ →₀ ZMod 2 := fun w => S.auxImpulseRow w.1
  have hli : LinearIndependent (ZMod 2) b := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    have hval : (∑ j ∈ s, g j • b j) i.1 = 0 := by rw [hsum]; rfl
    simp only [b, Finsupp.finsetSum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hval
    rw [Finset.sum_eq_single i] at hval
    · rw [S.auxImpulseRow_apply i.2 i.1] at hval
      simpa using hval
    · intro j _ hji
      have hne : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
      have hi_not_p : i.1 ∉ S.params := fun hp =>
        Finset.disjoint_left.mp S.disj_params_aux hp i.2
      rw [S.auxImpulseRow_apply j.2 i.1]
      simp [hne, hi_not_p]
    · intro hnot; exact (hnot hi).elim
  have hrange : Set.range b =
      ((S.auxVars.image S.auxImpulseRow : Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2)) := by
    ext v
    simp only [b, Set.mem_range, Subtype.exists, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    constructor <;> rintro ⟨a, ha, rfl⟩ <;> exact ⟨a, ha, rfl⟩
  have hW_eq_span : W = Submodule.span (ZMod 2) (Set.range b) := by
    dsimp [W]
    rw [hrange]
  have hW_rank : Module.finrank (ZMod 2) W = S.auxVars.card := by
    rw [hW_eq_span, finrank_span_eq_card hli, Fintype.card_coe]
  have heq_rank_le : Module.finrank (ZMod 2) S.eqRowSpace ≤ S.auxVars.card := by
    calc
      Module.finrank (ZMod 2) S.eqRowSpace
          ≤ (S.eqIds.image S.eqRow).card := finrank_span_finset_le_card _
      _ ≤ S.eqIds.card := Finset.card_image_le
      _ = S.auxVars.card := S.eq_card
  have hEq : W = S.eqRowSpace :=
    Submodule.eq_of_le_of_finrank_le hW_le (hW_rank ▸ heq_rank_le)
  exact ⟨hEq.symm, hEq ▸ hW_rank⟩

/-- Homogeneous parameter-impulse vector `imp_S(w) ∈ ℕ →₀ ZMod 2` of any wire `w` (supported on
`S.params`). -/
noncomputable def wireImpulse {n : ℕ} (S : FairSemiCircuit n) (w : ℕ) : ℕ →₀ ZMod 2 :=
  if w ∈ S.params then
    Finsupp.single w (1 : ZMod 2)
  else if w ∈ S.auxVars then
    ∑ p ∈ S.params, S.homImpulse p w • Finsupp.single p (1 : ZMod 2)
  else 0

lemma wireImpulse_apply {n : ℕ} (S : FairSemiCircuit n) (w p : ℕ) :
    S.wireImpulse w p =
      if p ∈ S.params then
        (if w ∈ S.params then (if p = w then 1 else 0)
         else if w ∈ S.auxVars then S.homImpulse p w
         else 0)
      else 0 := by
  unfold wireImpulse
  by_cases hwp : w ∈ S.params
  · simp only [hwp, ↓reduceIte]
    by_cases hpp : p ∈ S.params
    · by_cases hEq : p = w
      · subst hEq; simp [hpp]
      · rw [Finsupp.single_eq_of_ne hEq]; simp [hpp, hEq]
    · have hne : p ≠ w := fun h => hpp (h ▸ hwp)
      rw [Finsupp.single_eq_of_ne hne]; simp [hpp]
  · simp only [hwp, ↓reduceIte]
    by_cases hwa : w ∈ S.auxVars
    · simp only [hwa, ↓reduceIte, Finsupp.finsetSum_apply, Finsupp.smul_single,
        smul_eq_mul, mul_one]
      by_cases hpp : p ∈ S.params
      · simp only [hpp, ↓reduceIte]
        rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hne; rw [Finsupp.single_eq_of_ne hne.symm]
        · intro hnot; exact (hnot hpp).elim
      · simp only [hpp, ↓reduceIte]
        refine Finset.sum_eq_zero fun q hq => ?_
        have hne : p ≠ q := fun h => hpp (h ▸ hq)
        rw [Finsupp.single_eq_of_ne hne]
    · simp [hwa]

/-- **Homogeneous Equation Law for `wireImpulse`**:
for every equation `e ∈ S.eqIds`, `∑ w ∈ S.eqTerms e, S.wireImpulse w = 0`. -/
theorem sum_eqTerms_wireImpulse {n : ℕ} (S : FairSemiCircuit n)
    {e : ℕ} (he : e ∈ S.eqIds) :
    (∑ w ∈ S.eqTerms e, S.wireImpulse w) = 0 := by
  ext p
  rw [Finsupp.finsetSum_apply, Finsupp.coe_zero, Pi.zero_apply]
  by_cases hpp : p ∈ S.params
  · have hsub := S.eqTerms_sub e he
    have hunion : (S.eqTerms e ∩ S.params) ∪ (S.eqTerms e ∩ S.auxVars) = S.eqTerms e := by
      ext z
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
      · intro hz
        rcases Finset.mem_union.mp (hsub hz) with hp | ha
        · exact Or.inl ⟨hz, hp⟩
        · exact Or.inr ⟨hz, ha⟩
    have hdisj : Disjoint (S.eqTerms e ∩ S.params) (S.eqTerms e ∩ S.auxVars) := by
      rw [Finset.disjoint_left]
      intro z hzp hza
      exact Finset.disjoint_left.mp S.disj_params_aux
        (Finset.mem_inter.mp hzp).2 (Finset.mem_inter.mp hza).2
    rw [← hunion, Finset.sum_union hdisj]
    have h1 : (∑ w ∈ S.eqTerms e ∩ S.params, S.wireImpulse w p) =
        if p ∈ S.eqTerms e ∩ S.params then 1 else 0 := by
      by_cases hpin : p ∈ S.eqTerms e ∩ S.params
      · simp only [hpin, ↓reduceIte]
        rw [Finset.sum_eq_single p]
        · rw [S.wireImpulse_apply]; simp [hpp]
        · intro w hw hne
          rw [S.wireImpulse_apply]
          simp [hpp, (Finset.mem_inter.mp hw).2, Ne.symm hne]
        · intro hnot; exact (hnot hpin).elim
      · simp only [hpin, ↓reduceIte]
        refine Finset.sum_eq_zero fun w hw => ?_
        have hne : p ≠ w := fun h => hpin (h ▸ hw)
        rw [S.wireImpulse_apply]
        simp [hpp, (Finset.mem_inter.mp hw).2, hne]
    have h2 : (∑ w ∈ S.eqTerms e ∩ S.auxVars, S.wireImpulse w p) =
        ∑ w ∈ S.eqTerms e ∩ S.auxVars, S.homImpulse p w := by
      refine Finset.sum_congr rfl fun w hw => ?_
      have hwa : w ∈ S.auxVars := (Finset.mem_inter.mp hw).2
      have hnotp : w ∉ S.params := fun hp =>
        Finset.disjoint_left.mp S.disj_params_aux hp hwa
      rw [S.wireImpulse_apply]
      simp [hpp, hnotp, hwa]
    rw [h1, h2, (S.homImpulse_spec p).2 e he, zmod_two_add_self]
  · refine Finset.sum_eq_zero fun w _ => ?_
    rw [S.wireImpulse_apply]
    simp [hpp]

/-- **Cheap-Coordinate Impulse Independence Invariant (`I_span`)**:
`R ⊆ U₀(S)` and the `V_cheap(S)`-projected homogeneous impulses
`{projOn S.cheapCoords (S.wireImpulse w) | w ∈ R}` are `𝔽₂`-linearly independent. -/
def CheapSpanIndep {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ) : Prop :=
  R ⊆ S.u0Vars ∧
  LinearIndependent (ZMod 2) (fun w : R => projOn S.cheapCoords (S.wireImpulse w.1))

lemma cheapSpanIndep_empty {n : ℕ} (S : FairSemiCircuit n) :
    S.CheapSpanIndep ∅ :=
  ⟨Finset.empty_subset _, linearIndependent_empty_type⟩

lemma cheapSpanIndep_mono {n : ℕ} (S : FairSemiCircuit n)
    {R₁ R₂ : Finset ℕ} (hsub : R₁ ⊆ R₂) (h₂ : S.CheapSpanIndep R₂) :
    S.CheapSpanIndep R₁ :=
  ⟨Finset.Subset.trans hsub h₂.1,
    h₂.2.comp (fun x : R₁ => (⟨x.1, hsub x.2⟩ : R₂))
      (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))⟩

/-- Capacity bound of `I_span`: every `R` satisfying `S.CheapSpanIndep R` has
`R.card ≤ S.cheapCoords.card`. -/
theorem card_le_cheapCoords_of_cheapSpanIndep {n : ℕ} (S : FairSemiCircuit n)
    {R : Finset ℕ} (hR : S.CheapSpanIndep R) :
    R.card ≤ S.cheapCoords.card := by
  let f : R → ℕ →₀ ZMod 2 := fun w => projOn S.cheapCoords (S.wireImpulse w.1)
  have hle : Submodule.span (ZMod 2) (Set.range f) ≤ LinearMap.range (projOn S.cheapCoords) := by
    rw [Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    exact ⟨S.wireImpulse w.1, rfl⟩
  have : Module.Finite (ZMod 2) (LinearMap.range (projOn S.cheapCoords)) :=
    (finiteDimensional_range_projOn S.cheapCoords).1
  calc
    R.card = Fintype.card R := (Fintype.card_coe R).symm
    _ = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range f)) :=
          (finrank_span_eq_card hR.2).symm
    _ ≤ Module.finrank (ZMod 2) (LinearMap.range (projOn S.cheapCoords)) :=
          Submodule.finrank_mono hle
    _ ≤ S.cheapCoords.card := (finiteDimensional_range_projOn S.cheapCoords).2

/-- In particular, whenever `S.cheapCoords = ∅` (all parameters belong to both-active pairs
`P_{≥1}(S)`), `I_span` forces `R = ∅` (`0` pre-cashed internal parity-tree relays). -/
lemma eq_empty_of_cheapSpanIndep_of_cheapCoords_empty {n : ℕ} (S : FairSemiCircuit n)
    {R : Finset ℕ} (hR : S.CheapSpanIndep R) (hemp : S.cheapCoords = ∅) :
    R = ∅ := by
  have hle := S.card_le_cheapCoords_of_cheapSpanIndep hR
  rw [hemp, Finset.card_empty] at hle
  exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)

/-! ## Section D: Canonical `(12, 8, 5)` Potential, Boundary Bounds, and Trajectory Bridge -/

/-- Homogeneous-free canonical half-pairs: pairs `{p, partner p}` (`p ∈ S.halfPairs`) whose both
halves have zero gate/output out-degree and zero support across `S.quotLiveSpace S.u0Vars`. -/
noncomputable def homFreeHalfPairs {n : ℕ} (S : FairSemiCircuit n) : Finset ℕ := by
  classical
  exact S.halfPairs.filter fun p =>
    S.gateOutDeg p = 0 ∧
    S.gateOutDeg (S.partner p) = 0 ∧
    ∀ v ∈ S.quotLiveSpace S.u0Vars, v p = 0 ∧ v (S.partner p) = 0

/-- Count `q_hf(S) = |homFreeHalfPairs(S)|` of completely gate-free and quotient-equation-free
parameter pairs. -/
noncomputable def qHomFree {n : ℕ} (S : FairSemiCircuit n) : ℕ :=
  S.homFreeHalfPairs.card

lemma qHomFree_le_numPairs {n : ℕ} (S : FairSemiCircuit n) :
    S.qHomFree ≤ S.numPairs := by
  unfold qHomFree homFreeHalfPairs numPairs
  classical
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- **Canonical `(12, 8, 5)` Live-Rank Quotient Potential**:
`Ψ(S, R) = |G(S)| + e_live(S, R) - 5 * r_act(S) - 12 * (k_free(S) + q_hf(S)) - 8 * (q(S) - q_hf(S))`. -/
noncomputable def psiPotential {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ) : ℤ :=
  (S.gateVars.card : ℤ) + (S.eLive R : ℤ) -
    5 * (S.rAct : ℤ) -
    12 * ((S.kFree : ℤ) + (S.qHomFree : ℤ)) -
    8 * ((S.numPairs : ℤ) - (S.qHomFree : ℤ))

/-- Exact non-negative decomposition of `Ψ(S, R) + 12 * effDim(S)`. -/
lemma psiPotential_add_twelve_mul_effDim {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ) :
    S.psiPotential R + 12 * (S.effDim : ℤ) =
      (S.gateVars.card : ℤ) + (S.eLive R : ℤ) +
        7 * (S.rAct : ℤ) + 4 * ((S.numPairs : ℤ) - (S.qHomFree : ℤ)) := by
  have heff := S.kFree_add_rAct_add_numPairs
  unfold psiPotential
  omega

/-- **Initial Embedding Upper Bound**:
`Ψ(ofFullBinaryCircuit C, ∅) ≤ |C| - 5 * n - 7 * u₀`, where `u₀ = |syntacticUnusedInputs(C)|`. -/
theorem psiPotential_ofFullBinaryCircuit_le {n : ℕ} (C : FullBinaryCircuit n) :
    (ofFullBinaryCircuit C).psiPotential ∅ ≤
      (C.numGates : ℤ) - 5 * (n : ℤ) - 7 * (C.syntacticUnusedInputs.card : ℤ) := by
  let S := ofFullBinaryCircuit C
  have hgates : S.gateVars.card = C.numGates := by
    dsimp [S, ofFullBinaryCircuit]
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro a b hab; dsimp at hab; omega
  have heqRow_bot : S.eqRowSpace = ⊥ := by
    unfold eqRowSpace
    have hemp : S.eqIds = ∅ := rfl
    rw [hemp]
    simp
  have helive : S.eLive ∅ = 0 := by
    unfold eLive quotLiveSpace
    rw [heqRow_bot]
    simp
  have hrk0 : S.rk0 = 0 := by
    unfold rk0 rkOn
    rw [heqRow_bot]
    simp
  have hq : S.numPairs = 0 := by
    simp [S, ofFullBinaryCircuit, numPairs, halfPairs]
  have hqhf : S.qHomFree = 0 :=
    Nat.eq_zero_of_le_zero (hq ▸ S.qHomFree_le_numPairs)
  have hunp_card : S.unpairedParams.card = n := by
    simp [S, ofFullBinaryCircuit, unpairedParams]
  have hunused_sub :
      C.syntacticUnusedInputs.map ⟨Fin.val, Fin.val_injective⟩ ⊆ S.u0Vars := by
    intro p hp
    rcases Finset.mem_map.mp hp with ⟨i, hi_unused, rfl⟩
    have hi_not_used : i ∉ C.syntacticUsedInputs :=
      (Finset.mem_sdiff.mp hi_unused).2
    have hi_mem_unp : i.val ∈ S.baseVars \ S.pairedVars := by
      simp [S, ofFullBinaryCircuit, baseVars, i.isLt]
    refine Finset.mem_filter.mpr ⟨hi_mem_unp, ?_⟩
    rw [S.gateOutDeg_eq_zero_iff]
    refine ⟨?_, ?_⟩
    · ext g
      simp only [gateChildren, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hg hlr
      rcases Finset.mem_image.mp hg with ⟨j, hj_range, rfl⟩
      have hj_lt : j < C.numGates := Finset.mem_range.mp hj_range
      have hcond : n ≤ n + j ∧ (n + j) - n < C.numGates := ⟨by omega, by omega⟩
      dsimp [S, ofFullBinaryCircuit] at hlr
      simp only [hcond, and_self, ↓reduceDIte, Option.some.injEq] at hlr
      apply hi_not_used
      rw [FullBinaryCircuit.syntacticUsedInputs, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Or.inl ⟨⟨(n + j) - n, hcond.2⟩, hlr⟩⟩
    · intro hout_eq
      apply hi_not_used
      rw [FullBinaryCircuit.syntacticUsedInputs, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Or.inr ?_⟩
      dsimp [S, ofFullBinaryCircuit] at hout_eq
      cases hcout : C.output with
      | constBit b =>
          simp [hcout] at hout_eq
      | wireLit w neg =>
          simp only [hcout, Option.some.injEq] at hout_eq
          simpa [FullBinaryCircuit.isOutputWire, hcout] using hout_eq
  have hkfree_ge : C.syntacticUnusedInputs.card ≤ S.kFree := by
    unfold kFree
    rw [hrk0, Nat.sub_zero]
    calc
      C.syntacticUnusedInputs.card
          = (C.syntacticUnusedInputs.map ⟨Fin.val, Fin.val_injective⟩).card :=
            (Finset.card_map _).symm
      _ ≤ S.u0Vars.card := Finset.card_le_card hunused_sub
  have hpart_unp : S.kFree + S.rAct = n := S.kFree_add_rAct.trans hunp_card
  change S.psiPotential ∅ ≤ _
  unfold psiPotential
  rw [hgates, helive, hq, hqhf]
  omega

lemma unpairedParams_subset_u0Vars_of_rAct_eq_zero {n : ℕ} (S : FairSemiCircuit n)
    (hr0 : S.rAct = 0) :
    S.unpairedParams ⊆ S.u0Vars := by
  have hk_eq : S.kFree = S.unpairedParams.card := by
    have h := S.kFree_add_rAct
    omega
  have hle := S.kFree_le_card_unpairedParams_inter_u0
  rw [hk_eq] at hle
  have hinter_eq : S.unpairedParams ∩ S.u0Vars = S.unpairedParams :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left hle
  intro p hp
  rw [← hinter_eq] at hp
  exact (Finset.mem_inter.mp hp).2

lemma homImpulse_unpaired_eq_zero_of_rAct_eq_zero_of_notMem_u0 {n : ℕ} (S : FairSemiCircuit n)
    (hr0 : S.rAct = 0) {w p : ℕ} (hw : w ∈ S.auxVars) (hw_not : w ∉ S.u0Vars)
    (hp : p ∈ S.unpairedParams) :
    S.homImpulse p w = 0 := by
  by_contra hne0
  have hsolv : S.homImpulse p w = 1 := by
    have hlt : (S.homImpulse p w).val < 2 := ZMod.val_lt _
    have hcast : ((S.homImpulse p w).val : ZMod 2) = S.homImpulse p w :=
      ZMod.natCast_zmod_val _
    have hv1 : (S.homImpulse p w).val = 1 := by
      by_cases hv0 : (S.homImpulse p w).val = 0
      · exfalso; apply hne0; rw [← hcast, hv0]; rfl
      · omega
    rw [← hcast, hv1]
    rfl
  let S₁ := S.swapParamAux p w hp hw hsolv
  have hu0_eq : S₁.u0Vars = S.u0Vars := (S.u0Vars_swapParamAux p w hp hw hsolv).1
  have heqRow_eq : S₁.eqRowSpace = S.eqRowSpace := rfl
  have hrk0_eq : S₁.rk0 = S.rk0 := by
    unfold rk0 rkOn
    rw [heqRow_eq, hu0_eq]
  have hkfree_eq : S₁.kFree = S.kFree := by
    unfold kFree
    rw [hu0_eq, hrk0_eq]
  have hp_param : p ∈ S.params := (Finset.mem_sdiff.mp hp).1
  have hw_not_param : w ∉ S.params := fun hwp =>
    Finset.disjoint_left.mp S.disj_params_aux hwp hw
  have hw_not_er : w ∉ S.params.erase p := fun h =>
    hw_not_param (Finset.erase_subset _ _ h)
  have hparams_card : S₁.params.card = S.params.card := by
    dsimp [S₁, swapParamAux]
    rw [Finset.card_insert_of_notMem hw_not_er]
    have h1 := Finset.card_erase_add_one hp_param
    omega
  have hunp_card : S₁.unpairedParams.card = S.unpairedParams.card := by
    have h1 : S₁.unpairedParams.card = S₁.params.card - S₁.pairedVars.card :=
      Finset.card_sdiff_of_subset S₁.paired_sub
    have h2 : S.unpairedParams.card = S.params.card - S.pairedVars.card :=
      Finset.card_sdiff_of_subset S.paired_sub
    have hpv : S₁.pairedVars = S.pairedVars := rfl
    rw [h1, h2, hparams_card, hpv]
  have hrAct1 : S₁.rAct = 0 := by
    unfold rAct
    rw [hunp_card, hkfree_eq]
    exact hr0
  have hw_unp1 : w ∈ S₁.unpairedParams := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, ?_⟩
    intro hw_pv
    exact hw_not_param (S.paired_sub hw_pv)
  have hw_in_u0 : w ∈ S₁.u0Vars :=
    S₁.unpairedParams_subset_u0Vars_of_rAct_eq_zero hrAct1 hw_unp1
  rw [hu0_eq] at hw_in_u0
  exact hw_not hw_in_u0

lemma auxImpulseRow_mem_ker_u0_of_rAct_eq_zero {n : ℕ} (S : FairSemiCircuit n)
    (hr0 : S.rAct = 0) {w : ℕ} (hw : w ∈ S.auxVars) (hw_not : w ∉ S.u0Vars) :
    S.auxImpulseRow w ∈ S.eqRowSpace ⊓ LinearMap.ker (projOn S.u0Vars) := by
  refine ⟨S.auxImpulseRow_mem_eqRowSpace hw, ?_⟩
  change S.auxImpulseRow w ∈ LinearMap.ker (projOn S.u0Vars)
  rw [mem_ker_projOn_iff]
  intro x hx
  have hxw : x ≠ w := fun h => hw_not (h ▸ hx)
  rw [S.auxImpulseRow_apply hw x]
  simp only [hxw, ↓reduceIte]
  by_cases hxp : x ∈ S.params
  · have hx_np : x ∉ S.pairedVars := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2
    have hx_unp : x ∈ S.unpairedParams := Finset.mem_sdiff.mpr ⟨hxp, hx_np⟩
    simp [hxp, S.homImpulse_unpaired_eq_zero_of_rAct_eq_zero_of_notMem_u0 hr0 hw hw_not hx_unp]
  · simp [hxp]

/-- **Terminal Affine-Disperser Lower Bound at `effDim ≤ d`**:
whenever `S` computes a dimension-`d` affine disperser `f` on `Z(P)` with `R ⊆ S.u0Vars` and
`S.effDim ≤ d`, `-12 * (d : ℤ) + 5 ≤ S.psiPotential R`. -/
theorem neg_twelve_mul_dim_add_five_le_psiPotential_of_effDim_le
    {n d : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (hR : R ⊆ S.u0Vars) (heff : S.effDim ≤ d) :
    -12 * (d : ℤ) + 5 ≤ S.psiPotential R := by
  have hdecomp := S.psiPotential_add_twelve_mul_effDim R
  have hqhf_le := S.qHomFree_le_numPairs
  by_cases hlt : S.effDim < d
  · omega
  · have heff_eq : S.effDim = d := by omega
    have hfree_ge : d ≤ S.freeCoords.card := by
      rw [S.card_freeCoords, heff_eq]
    by_cases hr_pos : 1 ≤ S.rAct
    · omega
    · have hr0 : S.rAct = 0 := by omega
      by_cases hq_diff2 : 2 ≤ S.numPairs - S.qHomFree
      · omega
      · by_cases hq_diff1 : S.numPairs - S.qHomFree = 1
        · by_cases hge1 : 1 ≤ S.gateVars.card + S.eLive R
          · omega
          · exfalso
            have hg0 : S.gateVars = ∅ := Finset.card_eq_zero.mp (by omega)
            have hel0 : S.eLive R = 0 := by omega
            cases hout : S.output.wire with
            | none =>
                apply S.false_of_constant_on_freeCoords hdisp hcomp hfree_ge S.output.neg
                intro u _
                simp [eval, hout, evalOpt]
            | some wOut =>
                have hw_base : wOut ∈ S.baseVars := by
                  rcases Finset.mem_union.mp (S.output_valid wOut hout) with hb | hg
                  · exact hb
                  · rw [hg0] at hg; exact (Finset.notMem_empty _ hg).elim
                have hw_deg_ne0 : S.gateOutDeg wOut ≠ 0 := by
                  intro h0
                  exact ((S.gateOutDeg_eq_zero_iff wOut).mp h0).2 hout
                have hw_not_u0 : wOut ∉ S.u0Vars := fun hu0 =>
                  hw_deg_ne0 (Finset.mem_filter.mp hu0).2
                rcases Finset.mem_union.mp hw_base with hwp | hwa
                · by_cases hw_pv : wOut ∈ S.pairedVars
                  · let S' := S.fixPairedZero wOut hw_pv
                    have hspec := S.fixPairedZero_spec hcomp wOut hw_pv
                    have hcomp' : S'.ComputesOnPairs f := hspec.1
                    have heff' : S'.effDim = S.effDim := hspec.2.2.2.1
                    have hfree' : d ≤ S'.freeCoords.card := by
                      rw [S'.card_freeCoords, heff', heff_eq]
                    have hout' : S'.output.wire = none := by
                      dsimp [S', fixPairedZero, rerouteSemiOutput]
                      simp [hout]
                    apply S'.false_of_constant_on_freeCoords hdisp hcomp' hfree' S'.output.neg
                    intro u _
                    simp [eval, hout', evalOpt]
                  · have hw_unp : wOut ∈ S.unpairedParams := Finset.mem_sdiff.mpr ⟨hwp, hw_pv⟩
                    exact hw_not_u0 (S.unpairedParams_subset_u0Vars_of_rAct_eq_zero hr0 hw_unp)
                · have hmem_u0 := S.auxImpulseRow_mem_ker_u0_of_rAct_eq_zero hr0 hwa hw_not_u0
                  have hmem_R : S.auxImpulseRow wOut ∈
                      S.eqRowSpace ⊓ LinearMap.ker (projOn R) :=
                    ⟨hmem_u0.1, ker_projOn_antitone hR hmem_u0.2⟩
                  let y : ℕ →₀ ZMod 2 := projOn S.liveVars (S.auxImpulseRow wOut)
                  have hy_mem : y ∈ S.quotLiveSpace R := ⟨S.auxImpulseRow wOut, hmem_R, rfl⟩
                  have hw_live : wOut ∈ S.liveVars :=
                    Finset.mem_sdiff.mpr ⟨hw_base, hw_not_u0⟩
                  have hy_ne : y ≠ 0 := by
                    intro hy0
                    have h1 : y wOut = 0 := by rw [hy0]; rfl
                    dsimp [y] at h1
                    rw [projOn_apply] at h1
                    simp [hw_live, S.auxImpulseRow_apply hwa wOut] at h1
                  have hfd_quot : Module.Finite (ZMod 2) (S.quotLiveSpace R) :=
                    finiteDimensional_of_le_range_projOn S.liveVars _ (by
                      rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
                  have hbot : S.quotLiveSpace R = ⊥ :=
                    Submodule.finrank_eq_zero.mp hel0
                  rw [hbot] at hy_mem
                  exact hy_ne hy_mem
        · exfalso
          have hqhf_eq : S.qHomFree = S.numPairs := by omega
          have hsub_hf : S.homFreeHalfPairs ⊆ S.halfPairs := by
            unfold homFreeHalfPairs
            classical
            exact Finset.filter_subset _ _
          have hhf_all : S.homFreeHalfPairs = S.halfPairs :=
            Finset.eq_of_subset_of_card_le hsub_hf (by
              unfold qHomFree numPairs at hqhf_eq
              omega)
          have hpair_props :
              ∀ p ∈ S.pairedVars,
                S.gateOutDeg p = 0 ∧ ∀ y ∈ S.quotLiveSpace S.u0Vars, y p = 0 := by
            intro p hp
            have hne := Ne.symm (S.partner_ne p hp)
            rcases lt_or_gt_of_ne hne with hlt_p | hgt_p
            · have hp_half : p ∈ S.halfPairs := Finset.mem_filter.mpr ⟨hp, hlt_p⟩
              rw [← hhf_all] at hp_half
              unfold homFreeHalfPairs at hp_half
              classical
              rcases (Finset.mem_filter.mp hp_half).2 with ⟨hd1, _, hq_zero⟩
              exact ⟨hd1, fun y hy => (hq_zero y hy).1⟩
            · have hr_half : S.partner p ∈ S.halfPairs := by
                refine Finset.mem_filter.mpr ⟨S.partner_mem p hp, ?_⟩
                rw [S.partner_invol p hp]
                exact hgt_p
              rw [← hhf_all] at hr_half
              unfold homFreeHalfPairs at hr_half
              classical
              rcases (Finset.mem_filter.mp hr_half).2 with ⟨_, hd2, hq_zero⟩
              rw [S.partner_invol p hp] at hd2
              refine ⟨hd2, fun y hy => ?_⟩
              have hz2 := (hq_zero y hy).2
              rwa [S.partner_invol p hp] at hz2
          have hbase_const :
              ∀ v ∈ S.baseVars, S.gateOutDeg v ≠ 0 →
                ∀ u : ℕ → ZMod 2, S.evalVar u v = S.evalVar 0 v := by
            intro v hv hdeg_ne u
            have hv_not_u0 : v ∉ S.u0Vars := fun hu0 =>
              hdeg_ne (Finset.mem_filter.mp hu0).2
            rcases Finset.mem_union.mp hv with hvp | hva
            · by_cases hv_pv : v ∈ S.pairedVars
              · exact (hdeg_ne (hpair_props v hv_pv).1).elim
              · have hv_unp : v ∈ S.unpairedParams := Finset.mem_sdiff.mpr ⟨hvp, hv_pv⟩
                exact (hv_not_u0 (S.unpairedParams_subset_u0Vars_of_rAct_eq_zero hr0 hv_unp)).elim
            · rw [S.evalVar_aux u hva, S.evalVar_aux 0 hva, S.solveAux_affine_decomp u v]
              have hsum0 : (∑ p ∈ S.params, u p * S.homImpulse p v) = 0 := by
                refine Finset.sum_eq_zero fun p hp => ?_
                by_cases hp_pv : p ∈ S.pairedVars
                · have hmem_u0 := S.auxImpulseRow_mem_ker_u0_of_rAct_eq_zero hr0 hva hv_not_u0
                  let y : ℕ →₀ ZMod 2 := projOn S.liveVars (S.auxImpulseRow v)
                  have hy_mem : y ∈ S.quotLiveSpace S.u0Vars := ⟨S.auxImpulseRow v, hmem_u0, rfl⟩
                  have hp_live : p ∈ S.liveVars := by
                    refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hp, ?_⟩
                    intro hp_u0
                    exact ((Finset.mem_sdiff.mp (Finset.mem_filter.mp hp_u0).1).2) hp_pv
                  have hyp0 : y p = 0 := (hpair_props p hp_pv).2 y hy_mem
                  have hpnv : p ≠ v := fun h =>
                    Finset.disjoint_left.mp S.disj_params_aux (h ▸ hp) hva
                  dsimp [y] at hyp0
                  rw [projOn_apply] at hyp0
                  simp only [hp_live, ↓reduceIte, S.auxImpulseRow_apply hva p, hpnv, hp] at hyp0
                  rw [hyp0, mul_zero]
                · have hp_unp : p ∈ S.unpairedParams := Finset.mem_sdiff.mpr ⟨hp, hp_pv⟩
                  rw [S.homImpulse_unpaired_eq_zero_of_rAct_eq_zero_of_notMem_u0 hr0 hva
                    hv_not_u0 hp_unp, mul_zero]
              rw [hsum0, add_zero]
          have hgate_const :
              ∀ (u : ℕ → ZMod 2) (h g : ℕ), g ∈ S.gateVars → S.topo g = h →
                S.evalVar u g = S.evalVar 0 g := by
            intro u h
            induction h using Nat.strong_induction_on with
            | h h ih =>
              intro g hg htopo
              rw [S.evalVar_gate u hg, S.evalVar_gate 0 hg]
              have hl_eq : S.evalOpt u (S.gates g).left = S.evalOpt 0 (S.gates g).left := by
                cases hl : (S.gates g).left with
                | none => rfl
                | some w =>
                    dsimp [evalOpt]
                    rcases Finset.mem_union.mp (S.gate_left_valid g hg w hl).1 with hwb | hwg
                    · apply hbase_const w hwb
                      intro hd0
                      have hch0 := ((S.gateOutDeg_eq_zero_iff w).mp hd0).1
                      have hmem : g ∈ S.gateChildren w :=
                        Finset.mem_filter.mpr ⟨hg, Or.inl hl⟩
                      rw [hch0] at hmem
                      exact Finset.notMem_empty _ hmem
                    · exact ih (S.topo w) (htopo ▸ (S.gate_left_valid g hg w hl).2 hwg) w hwg rfl
              have hr_eq : S.evalOpt u (S.gates g).right = S.evalOpt 0 (S.gates g).right := by
                cases hr : (S.gates g).right with
                | none => rfl
                | some w =>
                    dsimp [evalOpt]
                    rcases Finset.mem_union.mp (S.gate_right_valid g hg w hr).1 with hwb | hwg
                    · apply hbase_const w hwb
                      intro hd0
                      have hch0 := ((S.gateOutDeg_eq_zero_iff w).mp hd0).1
                      have hmem : g ∈ S.gateChildren w :=
                        Finset.mem_filter.mpr ⟨hg, Or.inr hr⟩
                      rw [hch0] at hmem
                      exact Finset.notMem_empty _ hmem
                    · exact ih (S.topo w) (htopo ▸ (S.gate_right_valid g hg w hr).2 hwg) w hwg rfl
              rw [hl_eq, hr_eq]
          apply S.false_of_constant_on_freeCoords hdisp hcomp hfree_ge (S.eval 0)
          intro u _
          unfold eval
          congr 1
          cases hout : S.output.wire with
          | none => rfl
          | some wOut =>
              dsimp [evalOpt]
              rcases Finset.mem_union.mp (S.output_valid wOut hout) with hwb | hwg
              · apply hbase_const wOut hwb
                intro hd0
                exact ((S.gateOutDeg_eq_zero_iff wOut).mp hd0).2 hout
              · exact hgate_const u (S.topo wOut) wOut hwg rfl

/-- Well-founded termination measure `fullMeasure(S) = stepMeasure(S) + effDim(S)` strictly
decreasing on every gate/equation reduction, variable specialization, and pair creation. -/
def fullMeasure {n : ℕ} (S : FairSemiCircuit n) : ℕ :=
  S.stepMeasure + S.effDim

/-- **Invariant-Carrying Master Monotone-Trajectory Bridge to `5n + 7 u₀ + 5 ≤ |C| + 12 d`**:
if a Markovian bank invariant `Inv : FairSemiCircuit n → Finset ℕ → Prop` holds at
`(ofFullBinaryCircuit C, ∅)`, implies `R ⊆ S.u0Vars`, and every state `(S, R)` computing a
dimension-`d` affine disperser `f` on `Z(P)` with `Inv S R` and `d + 1 ≤ S.effDim` admits a next
state `(S', R')` preserving `ComputesOnPairs f` and `Inv`, non-increasing in `psiPotential`, and
strictly decreasing in `fullMeasure`, then every unrestricted `FullBinaryCircuit n` (`d + 1 ≤ n`)
computing `f` satisfies `5 * n + 7 * C.syntacticUnusedInputs.card + 5 ≤ C.numGates + 12 * d`. -/
theorem five_mul_inputs_add_seven_unused_add_five_le_of_inv_step
    {n d : ℕ} (_hd : d + 1 ≤ n)
    (C : FullBinaryCircuit n) {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f)
    (hcomp : ∀ x : Fin n → ZMod 2, C.eval x = f x)
    (Inv : FairSemiCircuit n → Finset ℕ → Prop)
    (hinv₀ : Inv (ofFullBinaryCircuit C) ∅)
    (hinv_sub : ∀ (S : FairSemiCircuit n) (R : Finset ℕ), Inv S R → R ⊆ S.u0Vars)
    (hstep : ∀ (S : FairSemiCircuit n) (R : Finset ℕ),
      S.ComputesOnPairs f →
      Inv S R →
      d + 1 ≤ S.effDim →
      ∃ (S' : FairSemiCircuit n) (R' : Finset ℕ),
        S'.ComputesOnPairs f ∧
        Inv S' R' ∧
        S'.psiPotential R' ≤ S.psiPotential R ∧
        S'.fullMeasure < S.fullMeasure) :
    5 * n + 7 * C.syntacticUnusedInputs.card + 5 ≤ C.numGates + 12 * d := by
  have htraj :
      ∀ (μ : ℕ) (S : FairSemiCircuit n) (R : Finset ℕ),
        S.fullMeasure = μ →
        S.ComputesOnPairs f →
        Inv S R →
        -12 * (d : ℤ) + 5 ≤ S.psiPotential R := by
    intro μ
    induction μ using Nat.strong_induction_on with
    | h μ ih =>
      intro S R hμ hcompS hinvS
      by_cases heff : d + 1 ≤ S.effDim
      · rcases hstep S R hcompS hinvS heff with
          ⟨S', R', hcomp', hinv', hpsi', hmeas'⟩
        exact le_trans (ih S'.fullMeasure (hμ ▸ hmeas') S' R' rfl hcomp' hinv') hpsi'
      · exact S.neg_twelve_mul_dim_add_five_le_psiPotential_of_effDim_le R
          hdisp hcompS (hinv_sub S R hinvS) (by omega)
  let S₀ := ofFullBinaryCircuit C
  have hlb := htraj S₀.fullMeasure S₀ ∅ rfl
    (ofFullBinaryCircuit_computes C hcomp) hinv₀
  have hub := psiPotential_ofFullBinaryCircuit_le C
  have hchain : -12 * (d : ℤ) + 5 ≤
      (C.numGates : ℤ) - 5 * (n : ℤ) - 7 * (C.syntacticUnusedInputs.card : ℤ) :=
    le_trans hlb hub
  omega

/-- **Master Monotone-Trajectory Bridge to `5n + 7 u₀ + 5 ≤ |C| + 12 d`** (specialized to
`Inv := CheapSpanIndep`). -/
theorem five_mul_inputs_add_seven_unused_add_five_le_of_step
    {n d : ℕ} (hd : d + 1 ≤ n)
    (C : FullBinaryCircuit n) {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f)
    (hcomp : ∀ x : Fin n → ZMod 2, C.eval x = f x)
    (hstep : ∀ (S : FairSemiCircuit n) (R : Finset ℕ),
      S.ComputesOnPairs f →
      S.CheapSpanIndep R →
      d + 1 ≤ S.effDim →
      ∃ (S' : FairSemiCircuit n) (R' : Finset ℕ),
        S'.ComputesOnPairs f ∧
        S'.CheapSpanIndep R' ∧
        S'.psiPotential R' ≤ S.psiPotential R ∧
        S'.fullMeasure < S.fullMeasure) :
    5 * n + 7 * C.syntacticUnusedInputs.card + 5 ≤ C.numGates + 12 * d :=
  five_mul_inputs_add_seven_unused_add_five_le_of_inv_step hd C hdisp hcomp
    FairSemiCircuit.CheapSpanIndep (ofFullBinaryCircuit C).cheapSpanIndep_empty
    (fun _ _ h => h.1) hstep

end FairSemiCircuit

end TruthMines.PvsNPCircuitReductions
