module

public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import TruthMines.Core.NumberTheory.PadicHodge.RegularRing

/-!
# Comparison of `D_B` for a filtered ring and its graded ring

Let `B` be a ring with an action of a group `G` and a separated, exhaustive, decreasing filtration
`Fil^i B`, `i ∈ ℤ`, stable under `G`, and let `B'` be a graded ring whose component of degree `i`
is `Fil^i B / Fil^(i+1) B`. For a representation `V` of `G` such that `D_B(V)` and `D_B'(V)` are
finite-dimensional, `dim D_B(V) ≤ dim D_B'(V)` (`finrank_periodModule_le_of_filtration`). This is
used for `B = B_dR` and `B' = B_HT`.

The filtration is given in the form which occurs for `B_dR`. All the `Fil^i B` are images of one
module `A` under injective maps `m i` with `m (i + 1) = m i ∘ τ`, and all the quotients are
`C = A / τ A`. The ring `B'` contains `C` in every degree, through the maps `s i`.

For the proof, put `Fil^i D_B(V) = D_B(V) ∩ (Fil^i B ⊗ V)`. The projection to degree `i` maps
`Fil^i D_B(V)` to the elements of degree `i` of `D_B'(V)`, with kernel `Fil^(i+1) D_B(V)`. The
dimensions are then added over `i`.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.PadicHodge

open Module
open TensorProduct.AlgebraTensorModule
open scoped TensorProduct

/-- One step of the dimension count. Let `W, W'` be subspaces of `X` and `S ≤ S'` subspaces of
`Y`. If `φ : X → Y` maps `W` to `S'`, and the elements of `W` which it maps to `S` are in `W'`,
then `dim W + dim S ≤ dim W' + dim S'`. -/
theorem finrank_add_finrank_le_of_chain {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K X] {W W' : Submodule K X}
    {S S' : Submodule K Y} [FiniteDimensional K S'] (hS : S ≤ S') (φ : X →ₗ[K] Y)
    (h₁ : ∀ x ∈ W, φ x ∈ S') (h₂ : ∀ x ∈ W, φ x ∈ S → x ∈ W') :
    finrank K W + finrank K S ≤ finrank K W' + finrank K S' := by
  let ψ : W →ₗ[K] S' ⧸ S.comap S'.subtype :=
    (S.comap S'.subtype).mkQ.comp ((φ.comp W.subtype).codRestrict S' fun x ↦ h₁ x x.2)
  have e1 := ψ.finrank_range_add_finrank_ker
  have e2 := Submodule.finrank_quotient_add_finrank (S.comap S'.subtype)
  have e3 : finrank K (S.comap S'.subtype) = finrank K S :=
    (Submodule.comapSubtypeEquivOfLe hS).finrank_eq
  have e4 : finrank K (LinearMap.ker ψ) ≤ finrank K W' := by
    refine LinearMap.finrank_le_finrank_of_injective
      (f := (W.subtype.comp (LinearMap.ker ψ).subtype).codRestrict W' fun x ↦ ?_) ?_
    · refine h₂ x x.1.2 ?_
      have h := x.2
      rw [LinearMap.mem_ker] at h
      exact (Submodule.Quotient.mk_eq_zero (S.comap S'.subtype)).1 h
    · intro x y hxy
      have h := congrArg Subtype.val hxy
      exact Subtype.ext (Subtype.ext h)
  have e5 := Submodule.finrank_le (LinearMap.range ψ)
  lia

section Filtration

variable {E G F B B' A C : Type*} [Field E] [Group G] [Field F] [Algebra E F]
  [CommRing B] [Algebra E B] [Algebra F B] [IsScalarTower E F B]
  [MulSemiringAction G B] [SMulCommClass G E B] [SMulCommClass G F B]
  [CommRing B'] [Algebra E B'] [Algebra F B'] [IsScalarTower E F B']
  [MulSemiringAction G B'] [SMulCommClass G E B'] [SMulCommClass G F B']
  [AddCommGroup A] [Module F A] [Module E A] [IsScalarTower E F A]
  {V : Type*} [AddCommGroup V] [Module E V]
  {m : ℤ → A →ₗ[F] B} {τ : A →ₗ[F] A}

variable (E V m) in
/-- The subspace `Fil^i B ⊗ V` of `B ⊗ V`, where `Fil^i B` is the image of `m i`. -/
noncomputable def filTensor (i : ℤ) : Submodule F (B ⊗[E] V) := LinearMap.range (rTensor E V (m i))

/-- The filtration `Fil^i B ⊗ V` is decreasing. -/
theorem filTensor_antitone (hτ : ∀ i, m (i + 1) = (m i).comp τ) : Antitone (filTensor E V m) := by
  refine antitone_int_of_succ_le fun i ↦ ?_
  rintro _ ⟨y, rfl⟩
  exact ⟨rTensor E V τ y, by rw [hτ, rTensor_comp]; rfl⟩

/-- If the filtration of `B` is exhaustive, then so is the one of `B ⊗ V`. -/
theorem exists_mem_filTensor (hτ : ∀ i, m (i + 1) = (m i).comp τ)
    (hm : ∀ b, ∃ i, b ∈ LinearMap.range (m i)) (x : B ⊗[E] V) : ∃ i, x ∈ filTensor E V m i := by
  induction x with
  | tmul b v =>
    obtain ⟨i, a, rfl⟩ := hm b
    exact ⟨i, a ⊗ₜ v, rfl⟩
  | add x y hx hy =>
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    exact ⟨min i j, add_mem (filTensor_antitone hτ (min_le_left i j) hi)
      (filTensor_antitone hτ (min_le_right i j) hj)⟩

/-- If the filtration of `B` is separated, then so is the one of `B ⊗ V`. -/
theorem eq_zero_of_forall_mem_filTensor
    (hm : ∀ b, (∀ i, b ∈ LinearMap.range (m i)) → b = 0) {x : B ⊗[E] V}
    (hx : ∀ i, x ∈ filTensor E V m i) : x = 0 := by
  have e := Module.Free.chooseBasis E V
  refine (Algebra.TensorProduct.basis B e).repr.injective (Finsupp.ext fun j ↦ ?_)
  rw [map_zero, Finsupp.zero_apply]
  refine hm _ fun i ↦ ?_
  obtain ⟨y, rfl⟩ := hx i
  clear hx
  induction y with
  | tmul a v =>
    refine ⟨e.repr v j • a, ?_⟩
    rw [LinearMap.map_smul_of_tower, rTensor_tmul, Algebra.TensorProduct.basis_repr_tmul]
    simp [Algebra.smul_def, mul_comm]
  | add x y hx hy =>
    rw [map_add, map_add, Finsupp.add_apply]
    exact add_mem hx hy

/-- Let `B` have the separated and exhaustive filtration `Fil^i B = m i (A)`, with
`m (i + 1) = m i ∘ τ`, and let `θ : A → C` be surjective with kernel `τ A`, so that `C` is every
quotient of the filtration. Let `B'` contain `C` in every degree `i`, through `s i`, with
projections `c i`. If the maps `m i y ↦ s i (θ y)` are equivariant, then
`dim D_B(V) ≤ dim D_B'(V)`. -/
theorem finrank_periodModule_le_of_filtration (hτ : ∀ i, m (i + 1) = (m i).comp τ)
    (hinj : ∀ i, Function.Injective (m i))
    (hm : ∀ b, ∃ i, b ∈ LinearMap.range (m i))
    (hm' : ∀ b, (∀ i, b ∈ LinearMap.range (m i)) → b = 0)
    [AddCommGroup C] [Module F C] [Module E C] [IsScalarTower E F C]
    {θ : A →ₗ[F] C} (hθ : Function.Surjective θ) (hex : Function.Exact τ θ)
    (s : ℤ → C →ₗ[F] B') (c : ℤ → B' →ₗ[F] C) (hc : ∀ i, (c i).comp (s i) = LinearMap.id)
    (hc' : ∀ i j, i ≠ j → (c i).comp (s j) = 0)
    (hG : ∀ i (g : G) y, ∃ y', g • m i y = m i y' ∧ g • s i (θ y) = s i (θ y'))
    (ρ : Representation E G V) [FiniteDimensional F (periodModule F B ρ)]
    [FiniteDimensional F (periodModule F B' ρ)] :
    finrank F (periodModule F B ρ) ≤ finrank F (periodModule F B' ρ) := by
  -- the filtration of `D_B(V)`
  let W (i : ℤ) : Submodule F (periodModule F B ρ) :=
    (filTensor E V m i).comap (Submodule.subtype _)
  have hW : Antitone W := fun i j hij x hx ↦ filTensor_antitone hτ hij hx
  -- the elements of `D_B'(V)` of degree less than `i`
  let S (i : ℤ) : Submodule F (B' ⊗[E] V) :=
    periodModule F B' ρ ⊓ ⨅ n : {n // i ≤ n}, LinearMap.ker (rTensor E V (c n))
  have hSD (i : ℤ) : S i ≤ periodModule F B' ρ := inf_le_left
  have (i : ℤ) : FiniteDimensional F (S i) := Submodule.finiteDimensional_of_le (hSD i)
  have step (i : ℤ) : finrank F (W i) + finrank F (S i) ≤
      finrank F (W (i + 1)) + finrank F (S (i + 1)) := by
    -- `r` is a retraction of `m i`
    obtain ⟨r, hr⟩ := (m i).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (hinj i))
    let φ : B ⊗[E] V →ₗ[F] B' ⊗[E] V := rTensor E V (((s i).comp θ).comp r)
    have hφ (y : A ⊗[E] V) : φ (rTensor E V (m i) y) = rTensor E V ((s i).comp θ) y := by
      rw [← LinearMap.comp_apply, ← rTensor_comp, LinearMap.comp_assoc, hr, LinearMap.comp_id]
    have hφG (g : G) (y : A ⊗[E] V) : φ (periodAction B ρ g (rTensor E V (m i) y)) =
        periodAction B' ρ g (φ (rTensor E V (m i) y)) := by
      induction y with
      | tmul a v =>
        obtain ⟨y', h1, h2⟩ := hG i g a
        rw [hφ, rTensor_tmul, rTensor_tmul, periodAction_tmul, periodAction_tmul, h1]
        refine (hφ (y' ⊗ₜ ρ g v)).trans ?_
        rw [rTensor_tmul, LinearMap.comp_apply, LinearMap.comp_apply, h2]
      | add x y hx hy => simp only [map_add, hx, hy]
    let Φ : periodModule F B ρ →ₗ[F] B' ⊗[E] V := φ.comp (Submodule.subtype _)
    have hS : S i ≤ S (i + 1) := inf_le_inf_left _
      (le_iInf fun n ↦ iInf_le_of_le ⟨n, (lt_add_one i).le.trans n.2⟩ le_rfl)
    have h₁ : ∀ x ∈ W i, Φ x ∈ S (i + 1) := by
      rintro x ⟨y, hy⟩
      have hx : Φ x = φ (rTensor E V (m i) y) := congrArg φ hy.symm
      refine ⟨fun g ↦ ?_, (Submodule.mem_iInf _).2 fun n ↦ ?_⟩
      · rw [hx, ← hφG, hy]
        exact congrArg φ (x.2 g)
      · rw [LinearMap.mem_ker, hx, hφ, ← LinearMap.comp_apply, ← rTensor_comp,
          ← LinearMap.comp_assoc, hc' n i (Int.lt_iff_add_one_le.2 n.2).ne', LinearMap.zero_comp,
          map_zero, LinearMap.zero_apply]
    have h₂ : ∀ x ∈ W i, Φ x ∈ S i → x ∈ W (i + 1) := by
      rintro x ⟨y, hy⟩ hxS
      have h := (Submodule.mem_iInf _).1 hxS.2 ⟨i, le_rfl⟩
      have hx : Φ x = φ (rTensor E V (m i) y) := congrArg φ hy.symm
      rw [LinearMap.mem_ker, hx, hφ, ← LinearMap.comp_apply, ← rTensor_comp, ← LinearMap.comp_assoc,
        hc, LinearMap.id_comp] at h
      obtain ⟨z, hz⟩ := (rTensor_exact V (f := τ.restrictScalars E) (g := θ.restrictScalars E)
        hex hθ y).1 h
      refine ⟨z, ?_⟩
      rw [hτ, rTensor_comp]
      exact (congrArg _ hz).trans hy
    exact finrank_add_finrank_le_of_chain (X := periodModule F B ρ) (Y := B' ⊗[E] V) hS Φ h₁ h₂
  have hNoeth : IsNoetherian F (periodModule F B ρ) :=
    isNoetherian_of_isNoetherianRing_of_finite F (periodModule F B ρ)
  have hArt : IsArtinian F (periodModule F B ρ) :=
    isArtinian_of_fg_of_artinian' (R := F) (M := periodModule F B ρ)
  obtain ⟨a, ha⟩ : ∃ a, W a = ⊤ := by
    obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.2 hNoeth
      (⟨fun n : ℕ ↦ W (-n), fun i j hij ↦ hW (by lia)⟩ : ℕ →o Submodule F (periodModule F B ρ))
    refine ⟨-N, eq_top_iff.2 fun x _ ↦ ?_⟩
    obtain ⟨i, hi⟩ := exists_mem_filTensor hτ hm (x : B ⊗[E] V)
    have h : W (-N) = W (-(max N i.natAbs : ℕ)) := hN _ (le_max_left _ _)
    rw [h]
    exact hW (by lia) hi
  obtain ⟨b, hb⟩ : ∃ b, W b = ⊥ := by
    obtain ⟨N, hN⟩ := IsArtinian.monotone_stabilizes (⟨fun n : ℕ ↦ W n, fun i j hij ↦
      hW (by lia)⟩ : ℕ →o (Submodule F (periodModule F B ρ))ᵒᵈ)
    refine ⟨N, eq_bot_iff.2 fun x hx ↦ Subtype.ext (eq_zero_of_forall_mem_filTensor hm' fun i ↦ ?_)⟩
    have h : W N = W (max N i.natAbs : ℕ) := hN _ (le_max_left _ _)
    rw [h] at hx
    exact hW (by lia) hx
  have chain (k : ℕ) : finrank F (W a) + finrank F (S a) ≤
      finrank F (W (a + k)) + finrank F (S (a + k)) := by
    induction k with
    | zero => rw [Nat.cast_zero, add_zero]
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
      exact ih.trans (step (a + k))
  have h1 := chain (b - a).toNat
  have h2 : W (a + (b - a).toNat) = ⊥ := eq_bot_iff.2 (hb ▸ hW (by lia))
  rw [ha, h2, finrank_top, finrank_bot] at h1
  have h3 := Submodule.finrank_mono (hSD (a + (b - a).toNat))
  lia

end Filtration

end TruthMines.Core.NumberTheory.PadicHodge
