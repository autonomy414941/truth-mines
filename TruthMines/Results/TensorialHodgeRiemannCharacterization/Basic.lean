/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TensorialHodgeRiemannCharacterization.Statement
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Foundational API for Graded Poincaré Duality Algebras and Open Convex Cones

Basic structural properties of `GradedPoincareDualityAlgebra` and `IsOpenConvexCone`:
degree-`0` scalar structure, complementary `finrank` symmetry from Poincaré duality, reduction of
`IsLefschetzMultiplier` to injectivity, propagation of positive top orientation `deg(L^n) > 0`
across an open convex cone under Hard Lefschetz, and preservation of `IsOpenConvexCone` under
surjective linear maps and binary products.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.TensorialHodgeRiemannCharacterization

open scoped BigOperators

section BasicGPDA

variable {n : ℕ} (A : GradedPoincareDualityAlgebra n)

theorem one_mem_piece_zero : (1 : A.Carrier) ∈ A.piece 0 := by
  rw [A.connected.1]
  exact Submodule.subset_span (Set.mem_singleton (1 : A.Carrier))

theorem eq_smul_one_of_mem_piece_zero {x : A.Carrier} (hx : x ∈ A.piece 0) :
    ∃ c : ℝ, x = c • (1 : A.Carrier) := by
  rw [A.connected.1, Submodule.mem_span_singleton] at hx
  rcases hx with ⟨c, rfl⟩
  exact ⟨c, rfl⟩

theorem smul_one_eq_zero_iff (c : ℝ) :
    (c • (1 : A.Carrier) = 0) ↔ c = 0 := by
  constructor
  · intro h
    by_contra hc
    have h1 : (1 : A.Carrier) = c⁻¹ • (c • (1 : A.Carrier)) := by
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [h, smul_zero] at h1
    exact A.connected.2 h1
  · rintro rfl
    exact zero_smul ℝ (1 : A.Carrier)

theorem pow_mem_piece_one {L : A.Carrier} (hL : L ∈ A.piece 1) (m : ℕ) :
    L ^ m ∈ A.piece m := by
  simpa using SetLike.pow_mem_graded m hL

theorem prod_mem_piece_one {m : ℕ} (L : Fin m → A.piece 1) :
    (∏ i : Fin m, (L i : A.Carrier)) ∈ A.piece m := by
  classical
  have haux : ∀ (s : Finset (Fin m)),
      (∏ i ∈ s, (L i : A.Carrier)) ∈ A.piece s.card := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simpa using one_mem_piece_zero A
    · intro a s ha ih
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have hmul := SetLike.mul_mem_graded (L a).2 ih
      simpa [Nat.add_comm] using hmul
  simpa using haux Finset.univ

/-- Left Poincaré pairing `A.piece k →ₗ[ℝ] Module.Dual ℝ (A.piece (n - k))`. -/
def pairingLeft (k : ℕ) : A.piece k →ₗ[ℝ] Module.Dual ℝ (A.piece (n - k)) where
  toFun x :=
    { toFun := fun y => A.deg ((x : A.Carrier) * (y : A.Carrier))
      map_add' := fun y₁ y₂ => by
        change A.deg ((x : A.Carrier) * ((y₁ : A.Carrier) + (y₂ : A.Carrier))) = _
        rw [mul_add, map_add]
      map_smul' := fun c y => by
        change A.deg ((x : A.Carrier) * (c • (y : A.Carrier))) = _
        rw [mul_smul_comm, map_smul, RingHom.id_apply] }
  map_add' x₁ x₂ := by
    ext y
    change A.deg (((x₁ : A.Carrier) + (x₂ : A.Carrier)) * (y : A.Carrier)) = _
    rw [add_mul, map_add]
    rfl
  map_smul' c x := by
    ext y
    change A.deg ((c • (x : A.Carrier)) * (y : A.Carrier)) = _
    rw [smul_mul_assoc, map_smul]
    rfl

/-- Right Poincaré pairing `A.piece (n - k) →ₗ[ℝ] Module.Dual ℝ (A.piece k)`. -/
def pairingRight (k : ℕ) : A.piece (n - k) →ₗ[ℝ] Module.Dual ℝ (A.piece k) where
  toFun y :=
    { toFun := fun x => A.deg ((x : A.Carrier) * (y : A.Carrier))
      map_add' := fun x₁ x₂ => by
        change A.deg (((x₁ : A.Carrier) + (x₂ : A.Carrier)) * (y : A.Carrier)) = _
        rw [add_mul, map_add]
      map_smul' := fun c x => by
        change A.deg ((c • (x : A.Carrier)) * (y : A.Carrier)) = _
        rw [smul_mul_assoc, map_smul, RingHom.id_apply] }
  map_add' y₁ y₂ := by
    ext x
    change A.deg ((x : A.Carrier) * ((y₁ : A.Carrier) + (y₂ : A.Carrier))) = _
    rw [mul_add, map_add]
    rfl
  map_smul' c y := by
    ext x
    change A.deg ((x : A.Carrier) * (c • (y : A.Carrier))) = _
    rw [mul_smul_comm, map_smul]
    rfl

theorem pairingLeft_injective {k : ℕ} (hk : k ≤ n) :
    Function.Injective (pairingLeft A k) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  ext
  refine A.poincare_duality.1 k hk x.1 x.2 fun y hy => ?_
  have hxy := LinearMap.congr_fun hx ⟨y, hy⟩
  simpa [pairingLeft] using hxy

theorem pairingRight_injective {k : ℕ} (hk : k ≤ n) :
    Function.Injective (pairingRight A k) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro y hy
  ext
  refine A.poincare_duality.2 k hk y.1 y.2 fun x hx => ?_
  have hxy := LinearMap.congr_fun hy ⟨x, hx⟩
  simpa [pairingRight] using hxy

/-- Complementary homogeneous pieces of a graded Poincaré duality algebra have equal `finrank`. -/
theorem finrank_piece_symm {k : ℕ} (hk : k ≤ n) :
    Module.finrank ℝ (A.piece k) = Module.finrank ℝ (A.piece (n - k)) := by
  apply le_antisymm
  · calc
      Module.finrank ℝ (A.piece k) ≤
          Module.finrank ℝ (Module.Dual ℝ (A.piece (n - k))) :=
        LinearMap.finrank_le_finrank_of_injective (pairingLeft_injective A hk)
      _ = Module.finrank ℝ (A.piece (n - k)) := Subspace.dual_finrank_eq
  · calc
      Module.finrank ℝ (A.piece (n - k)) ≤
          Module.finrank ℝ (Module.Dual ℝ (A.piece k)) :=
        LinearMap.finrank_le_finrank_of_injective (pairingRight_injective A hk)
      _ = Module.finrank ℝ (A.piece k) := Subspace.dual_finrank_eq

/-- For `2 * k ≤ n` and `P ∈ A.piece (n - 2 * k)`, `IsLefschetzMultiplier A k P` is equivalent
to injectivity of multiplication by `P` on `A.piece k`. -/
theorem isLefschetzMultiplier_iff_inj {k : ℕ} (hk : 2 * k ≤ n)
    {P : A.Carrier} (hP : P ∈ A.piece (n - 2 * k)) :
    IsLefschetzMultiplier A k P ↔ (∀ x ∈ A.piece k, P * x = 0 → x = 0) := by
  constructor
  · exact fun h => h.2.1
  · intro hinj
    have hmap : ∀ x ∈ A.piece k, P * x ∈ A.piece (n - k) := by
      intro x hx
      have hmul := SetLike.mul_mem_graded hP hx
      have hdeg : n - 2 * k + k = n - k := by omega
      rwa [hdeg] at hmul
    let f : A.piece k →ₗ[ℝ] A.piece (n - k) :=
      { toFun := fun x => ⟨P * x.1, hmap x.1 x.2⟩
        map_add' := fun x₁ x₂ => by ext; exact mul_add P x₁.1 x₂.1
        map_smul' := fun c x => by ext; exact mul_smul_comm c P x.1 }
    have hfinj : Function.Injective f := by
      intro x₁ x₂ hfx
      have hsub : P * (x₁.1 - x₂.1) = 0 := by
        have hval : P * x₁.1 = P * x₂.1 := congrArg Subtype.val hfx
        rw [mul_sub, hval, sub_self]
      have hzero := hinj (x₁.1 - x₂.1) (Submodule.sub_mem _ x₁.2 x₂.2) hsub
      ext
      exact sub_eq_zero.mp hzero
    have hdim : Module.finrank ℝ (A.piece k) = Module.finrank ℝ (A.piece (n - k)) :=
      finrank_piece_symm A (by omega)
    have hfsurj : Function.Surjective f :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hfinj
    refine ⟨hmap, hinj, fun y hy => ?_⟩
    rcases hfsurj ⟨y, hy⟩ with ⟨x, hx⟩
    exact ⟨x.1, x.2, congrArg Subtype.val hx⟩

/-- Under `SatisfiesHardLefschetz A K`, every `L ∈ K` satisfies `A.deg (L ^ n) ≠ 0`. -/
theorem deg_pow_ne_zero_of_hardLefschetz {K : Set (A.piece 1)}
    (hHL : SatisfiesHardLefschetz A K) {L : A.piece 1} (hL : L ∈ K) :
    A.deg ((L : A.Carrier) ^ n) ≠ 0 := by
  have h0 : IsLefschetzMultiplier A 0 ((L : A.Carrier) ^ (n - 2 * 0)) :=
    hHL 0 (Nat.zero_le n) L hL
  have hLn_ne : (L : A.Carrier) ^ n ≠ 0 := by
    intro hzero
    have hmul : (L : A.Carrier) ^ (n - 2 * 0) * (1 : A.Carrier) = 0 := by
      simpa using hzero
    exact A.connected.2 (h0.2.1 1 (one_mem_piece_zero A) hmul)
  intro hdeg0
  apply hLn_ne
  refine A.poincare_duality.2 0 (Nat.zero_le n) ((L : A.Carrier) ^ n)
    (by simpa using pow_mem_piece_one A L.2 n) fun x hx => ?_
  rcases eq_smul_one_of_mem_piece_zero A hx with ⟨c, rfl⟩
  rw [smul_mul_assoc, one_mul, map_smul, smul_eq_mul, hdeg0, mul_zero]

/-- Under `SatisfiesHodgeRiemann A K`, every `L ∈ K` satisfies `0 < A.deg (L ^ n)`. -/
theorem deg_pow_pos_of_hodgeRiemann {K : Set (A.piece 1)}
    (hHR : SatisfiesHodgeRiemann A K) {L : A.piece 1} (hL : L ∈ K) :
    0 < A.deg ((L : A.Carrier) ^ n) := by
  have hprim : (L : A.Carrier) ^ (n - 2 * 0 + 1) * (1 : A.Carrier) = 0 := by
    rw [mul_one]
    have hmem : (L : A.Carrier) ^ (n - 2 * 0 + 1) ∈ A.piece (n + 1) := by
      simpa using pow_mem_piece_one A L.2 (n + 1)
    rw [A.vanish_gt (n + 1) (Nat.lt_succ_self n)] at hmem
    exact hmem
  have hpos := hHR 0 (Nat.zero_le n) L hL 1 (one_mem_piece_zero A) A.connected.2 hprim
  simpa using hpos

/-- On a convex cone `K` positively oriented at one ray `L₀ ∈ K`, `SatisfiesHardLefschetz A K`
propagates `0 < A.deg (L ^ n)` to every `L ∈ K`. -/
theorem deg_pow_pos_of_hardLefschetz {K : Set (A.piece 1)}
    (hConv : Convex ℝ K)
    (hOrient : ∃ L₀ ∈ K, 0 < A.deg ((L₀ : A.Carrier) ^ n))
    (hHL : SatisfiesHardLefschetz A K)
    {L : A.piece 1} (hL : L ∈ K) :
    0 < A.deg ((L : A.Carrier) ^ n) := by
  rcases hOrient with ⟨L₀, hL₀, hpos₀⟩
  let _ : TopologicalSpace A.Carrier := moduleTopology ℝ A.Carrier
  have _ : IsModuleTopology ℝ A.Carrier := ⟨rfl⟩
  have _ : ContinuousAdd A.Carrier := ModuleTopology.continuousAdd ℝ A.Carrier
  have _ : ContinuousSMul ℝ A.Carrier := ModuleTopology.continuousSMul ℝ A.Carrier
  have _ : IsTopologicalRing A.Carrier := IsModuleTopology.isTopologicalRing ℝ A.Carrier
  let seg : ℝ → A.Carrier := fun t => (1 - t) • (L₀ : A.Carrier) + t • (L : A.Carrier)
  let g : ℝ → ℝ := fun t => A.deg ((seg t) ^ n)
  have hseg_cont : Continuous seg :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hdeg_cont : Continuous A.deg := IsModuleTopology.continuous_of_linearMap A.deg
  have hg_cont : Continuous g := hdeg_cont.comp (hseg_cont.pow n)
  have hg_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≠ 0 := by
    intro t ht
    have hmemK : (1 - t) • L₀ + t • L ∈ K :=
      hConv hL₀ hL (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hval : ((1 - t) • L₀ + t • L : A.piece 1).1 = seg t := rfl
    have hne := deg_pow_ne_zero_of_hardLefschetz A hHL hmemK
    simpa [g, hval] using hne
  have hg0 : 0 < g 0 := by
    simpa [g, seg] using hpos₀
  have hg1_eq : g 1 = A.deg ((L : A.Carrier) ^ n) := by
    simp [g, seg]
  by_contra hnotpos
  push Not at hnotpos
  have hg1_lt : g 1 < 0 := lt_of_le_of_ne (by rwa [hg1_eq]) (hg_ne 1 ⟨zero_le_one, le_rfl⟩)
  have hmem0 : (0 : ℝ) ∈ Set.Icc (g 1) (g 0) := ⟨le_of_lt hg1_lt, le_of_lt hg0⟩
  have hivt := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hg_cont.continuousOn hmem0
  rcases hivt with ⟨t, ht, hgt⟩
  exact hg_ne t ht hgt

end BasicGPDA

section Cones

/-- Surjective `ℝ`-linear maps preserve `IsOpenConvexCone`. -/
theorem isOpenConvexCone_map_surjective {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (f : V →ₗ[ℝ] W) (hf : Function.Surjective f)
    {K : Set V} (hK : IsOpenConvexCone K) :
    IsOpenConvexCone (f '' K) := by
  let _ : TopologicalSpace V := moduleTopology ℝ V
  let _ : TopologicalSpace W := moduleTopology ℝ W
  have _ : IsModuleTopology ℝ V := ⟨rfl⟩
  have _ : IsModuleTopology ℝ W := ⟨rfl⟩
  have _ : ContinuousAdd V := ModuleTopology.continuousAdd ℝ V
  have _ : ContinuousSMul ℝ V := ModuleTopology.continuousSMul ℝ V
  refine ⟨IsModuleTopology.isOpenMap_of_surjective (R := ℝ) hf K hK.1,
    hK.2.1.linear_image f, hK.2.2.1.image f, ?_⟩
  intro c hc w hw
  rcases hw with ⟨v, hv, rfl⟩
  exact ⟨c • v, hK.2.2.2 c hc v hv, map_smul f c v⟩

/-- Linear equivalences preserve `IsOpenConvexCone`. -/
theorem isOpenConvexCone_equiv {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (e : V ≃ₗ[ℝ] W) {K : Set V} (hK : IsOpenConvexCone K) :
    IsOpenConvexCone (e '' K) :=
  isOpenConvexCone_map_surjective e.toLinearMap e.surjective hK

/-- Binary Cartesian products preserve `IsOpenConvexCone`. -/
theorem isOpenConvexCone_prod {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {KV : Set V} {KW : Set W}
    (hKV : IsOpenConvexCone KV) (hKW : IsOpenConvexCone KW) :
    IsOpenConvexCone (KV ×ˢ KW) := by
  let τV : TopologicalSpace V := moduleTopology ℝ V
  let τW : TopologicalSpace W := moduleTopology ℝ W
  have _ : IsModuleTopology ℝ V := ⟨rfl⟩
  have _ : IsModuleTopology ℝ W := ⟨rfl⟩
  have htop : moduleTopology ℝ (V × W) = @instTopologicalSpaceProd V W τV τW :=
    (eq_moduleTopology ℝ (V × W)).symm
  have hopen : @IsOpen (V × W) (moduleTopology ℝ (V × W)) (KV ×ˢ KW) := by
    rw [htop]
    exact @IsOpen.prod V W τV τW KV KW hKV.1 hKW.1
  refine ⟨hopen, hKV.2.1.prod hKW.2.1, hKV.2.2.1.prod hKW.2.2.1, ?_⟩
  intro c hc p hp
  exact ⟨hKV.2.2.2 c hc p.1 hp.1, hKW.2.2.2 c hc p.2 hp.2⟩

end Cones

end TruthMines.Results.TensorialHodgeRiemannCharacterization
