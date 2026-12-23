module

public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import TruthMines.Core.NumberTheory.PadicHodge.RegularRing

/-!
# Comparison of `D_B` for a filtered ring and its graded ring

Let `B` be a ring with an action of a group `G`, and let `Fil^i B`, `i ∈ ℤ`, be a separated,
exhaustive, decreasing filtration of `B` by subspaces stable under `G`. Let `B'` be a second ring
with an action of `G`, which contains the quotients `Fil^i B / Fil^(i+1) B`, equivariantly, as
independent subspaces; for instance, the graded ring of `B`. For a representation `V` of `G` such
that `D_B(V)` and `D_B'(V)` are finite-dimensional, `dim D_B(V) ≤ dim D_B'(V)`
(`finrank_periodModule_le_of_filtration`). This is used for `B = B_dR` and `B' = B_HT`.

The embeddings of the quotients are given as linear maps `σ i : Fil^i B → B'` with kernel
`Fil^(i+1) B`. The multiplication of `B` need not respect the filtration.

For the proof, put `Fil^i D_B(V) = D_B(V) ∩ (Fil^i B ⊗ V)`. The map `σ i` sends `Fil^i D_B(V)` to
the elements of degree `i` of `D_B'(V)`, with kernel `Fil^(i+1) D_B(V)`. The dimensions are then
added over `i`.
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

variable {E G F B B' : Type*} [Field E] [Group G] [Field F] [Algebra E F]
  [CommRing B] [Algebra E B] [Algebra F B] [IsScalarTower E F B]
  [MulSemiringAction G B] [SMulCommClass G E B] [SMulCommClass G F B]
  [CommRing B'] [Algebra E B'] [Algebra F B'] [IsScalarTower E F B']
  [MulSemiringAction G B'] [SMulCommClass G E B'] [SMulCommClass G F B']
  {V : Type*} [AddCommGroup V] [Module E V] {Fil : ℤ → Submodule F B}

variable (E V) in
/-- For a subspace `N` of `B`, the subspace `N ⊗ V` of `B ⊗ V`. -/
noncomputable def subspaceTensor (N : Submodule F B) : Submodule F (B ⊗[E] V) :=
  LinearMap.range (rTensor E V N.subtype)

theorem subspaceTensor_mono : Monotone (subspaceTensor E V : Submodule F B → _) := by
  rintro N N' h _ ⟨y, rfl⟩
  refine ⟨rTensor E V (Submodule.inclusion h) y, ?_⟩
  rw [← LinearMap.comp_apply, ← rTensor_comp, Submodule.subtype_comp_inclusion]

/-- If the filtration of `B` is exhaustive, then so is the one of `B ⊗ V`. -/
theorem exists_mem_subspaceTensor (hFil : Antitone Fil) (hsup : ∀ b, ∃ i, b ∈ Fil i)
    (x : B ⊗[E] V) : ∃ i, x ∈ subspaceTensor E V (Fil i) := by
  induction x with
  | tmul b v =>
    obtain ⟨i, hi⟩ := hsup b
    exact ⟨i, (⟨b, hi⟩ : Fil i) ⊗ₜ v, rfl⟩
  | add x y hx hy =>
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    exact ⟨min i j, add_mem (subspaceTensor_mono (hFil (min_le_left i j)) hi)
      (subspaceTensor_mono (hFil (min_le_right i j)) hj)⟩

/-- If the filtration of `B` is separated, then so is the one of `B ⊗ V`. -/
theorem eq_zero_of_forall_mem_subspaceTensor (hinf : ∀ b, (∀ i, b ∈ Fil i) → b = 0)
    {x : B ⊗[E] V} (hx : ∀ i, x ∈ subspaceTensor E V (Fil i)) : x = 0 := by
  have e := Module.Free.chooseBasis E V
  refine (Algebra.TensorProduct.basis B e).repr.injective (Finsupp.ext fun j ↦ ?_)
  rw [map_zero, Finsupp.zero_apply]
  refine hinf _ fun i ↦ ?_
  obtain ⟨y, rfl⟩ := hx i
  clear hx
  induction y with
  | tmul a v =>
    rw [rTensor_tmul, Algebra.TensorProduct.basis_repr_tmul]
    have h : ((e.repr v j • a : Fil i) : B) ∈ Fil i := (e.repr v j • a : Fil i).2
    simpa [Algebra.smul_def, mul_comm] using h
  | add x y hx hy =>
    rw [map_add, map_add, Finsupp.add_apply]
    exact add_mem hx hy

/-- Let `Fil` be a decreasing, exhaustive and separated filtration of `B` by subspaces. For every
`i`, let `σ i : Fil i → B'` be a linear map with kernel `Fil (i + 1)`, and suppose that the images
of the `σ i` are independent. Suppose that the group `G` stabilizes the filtration, and that the
maps `σ i` are equivariant. Then `dim D_B(V) ≤ dim D_B'(V)`, if both are finite-dimensional. -/
theorem finrank_periodModule_le_of_filtration (hFil : Antitone Fil)
    (hsup : ∀ b, ∃ i, b ∈ Fil i) (hinf : ∀ b, (∀ i, b ∈ Fil i) → b = 0)
    (σ : ∀ i, Fil i →ₗ[F] B') (hker : ∀ i (x : Fil i), σ i x = 0 ↔ (x : B) ∈ Fil (i + 1))
    (hind : iSupIndep fun i ↦ LinearMap.range (σ i))
    (hG : ∀ i (g : G) (x : Fil i), ∃ y : Fil i, (y : B) = g • (x : B) ∧ σ i y = g • σ i x)
    (ρ : Representation E G V) [FiniteDimensional F (periodModule F B ρ)]
    [FiniteDimensional F (periodModule F B' ρ)] :
    finrank F (periodModule F B ρ) ≤ finrank F (periodModule F B' ρ) := by
  -- the filtration of `D_B(V)`
  let W (i : ℤ) : Submodule F (periodModule F B ρ) :=
    (subspaceTensor E V (Fil i)).comap (Submodule.subtype _)
  have hW : Antitone W := fun i j hij x hx ↦ subspaceTensor_mono (hFil hij) hx
  -- `c i` is a projection from `B'` to the image of `σ i`
  have hc (i : ℤ) : ∃ c : B' →ₗ[F] LinearMap.range (σ i),
      c.comp (σ i) = (σ i).rangeRestrict ∧ ∀ j ≠ i, c.comp (σ j) = 0 := by
    obtain ⟨Q, hQ, hQ'⟩ := (hind i).symm.exists_isCompl
    refine ⟨Submodule.projectionOnto _ Q hQ'.symm, LinearMap.ext fun x ↦ ?_,
      fun j hj ↦ LinearMap.ext fun x ↦ ?_⟩
    · exact Submodule.projectionOnto_apply_left hQ'.symm ((σ i).rangeRestrict x)
    · exact Submodule.projectionOnto_apply_of_mem_right hQ'.symm
        (hQ (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj ⟨x, rfl⟩)))
  choose c hc hc' using hc
  -- the elements of `D_B'(V)` of degree less than `i`
  let S (i : ℤ) : Submodule F (B' ⊗[E] V) :=
    periodModule F B' ρ ⊓ ⨅ n : {n // i ≤ n}, LinearMap.ker (rTensor E V (c n))
  have hSD (i : ℤ) : S i ≤ periodModule F B' ρ := inf_le_left
  have (i : ℤ) : FiniteDimensional F (S i) := Submodule.finiteDimensional_of_le (hSD i)
  have step (i : ℤ) : finrank F (W i) + finrank F (S i) ≤
      finrank F (W (i + 1)) + finrank F (S (i + 1)) := by
    -- `σ'` extends `σ i` to `B`
    obtain ⟨σ', hσ'⟩ := (σ i).exists_extend
    let φ : B ⊗[E] V →ₗ[F] B' ⊗[E] V := rTensor E V σ'
    have hφ (y : Fil i ⊗[E] V) : φ (rTensor E V (Fil i).subtype y) = rTensor E V (σ i) y := by
      rw [← LinearMap.comp_apply, ← rTensor_comp, hσ']
    have hφG (g : G) (y : Fil i ⊗[E] V) :
        φ (periodAction B ρ g (rTensor E V (Fil i).subtype y)) =
          periodAction B' ρ g (φ (rTensor E V (Fil i).subtype y)) := by
      induction y with
      | tmul a v =>
        obtain ⟨y', h1, h2⟩ := hG i g a
        rw [hφ, rTensor_tmul, rTensor_tmul, periodAction_tmul, periodAction_tmul, ← h2,
          Submodule.subtype_apply, ← h1]
        exact hφ (y' ⊗ₜ ρ g v)
      | add x y hx hy => simp only [map_add, hx, hy]
    let Φ : periodModule F B ρ →ₗ[F] B' ⊗[E] V := φ.comp (Submodule.subtype _)
    have hS : S i ≤ S (i + 1) := inf_le_inf_left _
      (le_iInf fun n ↦ iInf_le_of_le ⟨n, (lt_add_one i).le.trans n.2⟩ le_rfl)
    have h₁ : ∀ x ∈ W i, Φ x ∈ S (i + 1) := by
      rintro x ⟨y, hy⟩
      have hx : Φ x = φ (rTensor E V (Fil i).subtype y) := congrArg φ hy.symm
      refine ⟨fun g ↦ ?_, (Submodule.mem_iInf _).2 fun n ↦ ?_⟩
      · rw [hx, ← hφG, hy]
        exact congrArg φ (x.2 g)
      · rw [LinearMap.mem_ker, hx, hφ, ← LinearMap.comp_apply, ← rTensor_comp,
          hc' n i (Int.lt_iff_add_one_le.2 n.2).ne, map_zero, LinearMap.zero_apply]
    have h₂ : ∀ x ∈ W i, Φ x ∈ S i → x ∈ W (i + 1) := by
      rintro x ⟨y, hy⟩ hxS
      have h := (Submodule.mem_iInf _).1 hxS.2 ⟨i, le_rfl⟩
      have hx : Φ x = φ (rTensor E V (Fil i).subtype y) := congrArg φ hy.symm
      rw [LinearMap.mem_ker, hx, hφ, ← LinearMap.comp_apply, ← rTensor_comp, hc] at h
      have hle : Fil (i + 1) ≤ Fil i := hFil (lt_add_one i).le
      have hex : Function.Exact (Submodule.inclusion hle) (σ i).rangeRestrict := fun z ↦ by
        rw [← Subtype.coe_inj, LinearMap.codRestrict_apply, ZeroMemClass.coe_zero, hker]
        exact ⟨fun hz ↦ ⟨⟨z, hz⟩, rfl⟩, by rintro ⟨w, rfl⟩; exact w.2⟩
      obtain ⟨z, hz⟩ := (rTensor_exact V (f := (Submodule.inclusion hle).restrictScalars E)
        (g := (σ i).rangeRestrict.restrictScalars E) hex (σ i).surjective_rangeRestrict y).1 h
      refine ⟨z, ?_⟩
      rw [← Submodule.subtype_comp_inclusion _ _ hle, rTensor_comp]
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
    obtain ⟨i, hi⟩ := exists_mem_subspaceTensor hFil hsup (x : B ⊗[E] V)
    have h : W (-N) = W (-(max N i.natAbs : ℕ)) := hN _ (le_max_left _ _)
    rw [h]
    exact hW (by lia) hi
  obtain ⟨b, hb⟩ : ∃ b, W b = ⊥ := by
    obtain ⟨N, hN⟩ := IsArtinian.monotone_stabilizes (⟨fun n : ℕ ↦ W n, fun i j hij ↦
      hW (by lia)⟩ : ℕ →o (Submodule F (periodModule F B ρ))ᵒᵈ)
    refine ⟨N, eq_bot_iff.2 fun x hx ↦
      Subtype.ext (eq_zero_of_forall_mem_subspaceTensor hinf fun i ↦ ?_)⟩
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
