module

public import TruthMines.QuarticCMSplitTangentSurface.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.Projection

/-!
# Codimension-two exterior-algebra free-germ annihilation equivalence

This module proves the exact converse and rank characterization of Bhattacharjee–Bhattacharya's
free-germ annihilation test (`lem:freegerm` and `thm:quarticlocal(iii)` at codimension `c = 2`):
for a four-dimensional complex vector space `V = T₁ ⊕ T₂` decomposed into two complementary
two-dimensional eigenplanes and any two-dimensional complex tangent plane `W ≤ V`, both eigen-bivectors
`π₁ ∈ ⋀² T₁` and `π₂ ∈ ⋀² T₂` vanish in the normal exterior algebra `⋀* (V ⧸ W)` if and only if
`dim_ℂ (W ∩ T₁) = 1` and `dim_ℂ (W ∩ T₂) = 1` (equivalently, `W = ℂ·u₁ ⊕ ℂ·u₂` splits across the
two eigenplanes).
-/

namespace TruthMines.QuarticCMSplitTangentSurface

@[expose] public section

noncomputable section

section WedgeTwoCriterion

private def spinMatrix4 {K : Type*} [CommRing K] (a b : K) : Matrix (Fin 4) (Fin 4) K
  | 0, 1 => a
  | 0, 2 => b
  | 1, 3 => -b
  | 2, 3 => a
  | _, _ => 0

private theorem spinMatrix4_sq_zero {K : Type*} [CommRing K] (a b : K) :
    spinMatrix4 a b * spinMatrix4 a b = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [spinMatrix4, Matrix.mul_apply, Fin.sum_univ_four]; try ring)

private def spinMatrix4Hom {K Q : Type*} [Field K] [AddCommGroup Q] [Module K Q]
    (α β : Q →ₗ[K] K) : ExteriorAlgebra K Q →ₐ[K] Matrix (Fin 4) (Fin 4) K :=
  ExteriorAlgebra.lift K
    ⟨{ toFun := fun q => spinMatrix4 (α q) (β q)
       map_add' := fun x y => by
         ext i j
         fin_cases i <;> fin_cases j <;> (simp [spinMatrix4]; try ring)
       map_smul' := fun c x => by
         ext i j
         fin_cases i <;> fin_cases j <;> simp [spinMatrix4] },
     fun q => spinMatrix4_sq_zero (α q) (β q)⟩

/-- Over any field `K`, the exterior product `ι u * ι v` of two vectors `u, v ∈ Q` vanishes in
`ExteriorAlgebra K Q` if and only if `u` and `v` are `K`-linearly dependent. -/
theorem exterior_mul_eq_zero_iff_not_linearIndependent
    {K Q : Type*} [Field K] [AddCommGroup Q] [Module K Q] (u v : Q) :
    ExteriorAlgebra.ι K u * ExteriorAlgebra.ι K v = 0 ↔ ¬ LinearIndependent K ![u, v] := by
  constructor
  · intro hmul hli
    let S : Submodule K Q := Submodule.span K (Set.range ![u, v])
    let bS : Module.Basis (Fin 2) K S := Module.Basis.span hli
    obtain ⟨C, hC⟩ := S.exists_isCompl
    let pS : Q →ₗ[K] S := S.projectionOnto C hC
    let α : Q →ₗ[K] K := (bS.coord 0).comp pS
    let β : Q →ₗ[K] K := (bS.coord 1).comp pS
    have huS : u ∈ S := Submodule.subset_span ⟨0, rfl⟩
    have hvS : v ∈ S := Submodule.subset_span ⟨1, rfl⟩
    have hpu : pS u = ⟨u, huS⟩ := Submodule.projectionOnto_apply_left hC ⟨u, huS⟩
    have hpv : pS v = ⟨v, hvS⟩ := Submodule.projectionOnto_apply_left hC ⟨v, hvS⟩
    have hb0 : bS 0 = ⟨u, huS⟩ := Module.Basis.span_apply hli 0
    have hb1 : bS 1 = ⟨v, hvS⟩ := Module.Basis.span_apply hli 1
    have hαu : α u = 1 := by
      change bS.coord 0 (pS u) = 1
      rw [hpu, ← hb0]
      simp
    have hαv : α v = 0 := by
      change bS.coord 0 (pS v) = 0
      rw [hpv, ← hb1]
      simp
    have hβu : β u = 0 := by
      change bS.coord 1 (pS u) = 0
      rw [hpu, ← hb0]
      simp
    have hβv : β v = 1 := by
      change bS.coord 1 (pS v) = 1
      rw [hpv, ← hb1]
      simp
    have hmat := congrArg (fun x => spinMatrix4Hom α β x 0 3) hmul
    simp only [map_mul, map_zero, spinMatrix4Hom, ExteriorAlgebra.lift_ι_apply,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.zero_apply, Matrix.mul_apply,
      Fin.sum_univ_four, spinMatrix4, hαu, hαv, hβu, hβv] at hmat
    norm_num at hmat
  · intro hdep
    rw [LinearIndependent.pair_iff] at hdep
    push Not at hdep
    obtain ⟨s, t, hst, hne⟩ := hdep
    have hne' : s ≠ 0 ∨ t ≠ 0 := by
      by_contra hboth
      push Not at hboth
      exact hne hboth.1 hboth.2
    rcases hne' with hs | ht
    · have hu : u = (-(s⁻¹ * t)) • v := by
        have h1 : s • u = -(t • v) := eq_neg_iff_add_eq_zero.mpr hst
        calc
          u = (s⁻¹ * s) • u := by rw [inv_mul_cancel₀ hs, one_smul]
          _ = s⁻¹ • (s • u) := mul_smul s⁻¹ s u
          _ = s⁻¹ • (-(t • v)) := by rw [h1]
          _ = (-(s⁻¹ * t)) • v := by rw [smul_neg, smul_smul, neg_smul]
      rw [hu, map_smul, Algebra.smul_mul_assoc, ExteriorAlgebra.ι_sq_zero, smul_zero]
    · have hv : v = (-(t⁻¹ * s)) • u := by
        have hst' : t • v + s • u = 0 := by rw [add_comm]; exact hst
        have h1 : t • v = -(s • u) := eq_neg_iff_add_eq_zero.mpr hst'
        calc
          v = (t⁻¹ * t) • v := by rw [inv_mul_cancel₀ ht, one_smul]
          _ = t⁻¹ • (t • v) := mul_smul t⁻¹ t v
          _ = t⁻¹ • (-(s • u)) := by rw [h1]
          _ = (-(t⁻¹ * s)) • u := by rw [smul_neg, smul_smul, neg_smul]
      rw [hv, map_smul, Algebra.mul_smul_comm, ExteriorAlgebra.ι_sq_zero, smul_zero]

end WedgeTwoCriterion

section SplitPlaneCriterion

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- For a two-dimensional complex plane `T ≤ V` with basis `b : Module.Basis (Fin 2) ℂ T` and any
complex subspace `W ≤ V`, the generator `ι(b 0) * ι(b 1)` maps to `0` in `⋀* (V ⧸ W)` if and only if
`W ⊓ T ≠ ⊥`. -/
theorem normalExteriorProj_bivector_eq_zero_iff
    (T : Submodule ℂ V) (b : Module.Basis (Fin 2) ℂ T) (W : Submodule ℂ V) :
    normalExteriorProj W (ExteriorAlgebra.ι ℂ (b 0 : V) * ExteriorAlgebra.ι ℂ (b 1 : V)) = 0 ↔
      (W ⊓ T) ≠ ⊥ := by
  have hproj :
      normalExteriorProj W (ExteriorAlgebra.ι ℂ (b 0 : V) * ExteriorAlgebra.ι ℂ (b 1 : V)) =
        ExteriorAlgebra.ι ℂ (W.mkQ (b 0 : V)) * ExteriorAlgebra.ι ℂ (W.mkQ (b 1 : V)) := by
    simp [normalExteriorProj]
  rw [hproj, exterior_mul_eq_zero_iff_not_linearIndependent, LinearIndependent.pair_iff]
  push Not
  constructor
  · rintro ⟨s, t, hst, hne⟩
    let y : T := s • b 0 + t • b 1
    have hy_val : (y : V) = s • (b 0 : V) + t • (b 1 : V) := rfl
    have hyW : (y : V) ∈ W := by
      have hq : W.mkQ (y : V) = 0 := by
        rw [hy_val, map_add, map_smul, map_smul]
        exact hst
      rw [Submodule.mkQ_apply] at hq
      exact (Submodule.Quotient.mk_eq_zero W).1 hq
    have hy_ne : (y : V) ≠ 0 := by
      intro h0
      have hy0 : y = 0 := Subtype.ext h0
      have hrep := congrArg b.repr hy0
      have hs0 : s = 0 := by simpa [y] using congrArg (fun f => f 0) hrep
      have ht0 : t = 0 := by simpa [y] using congrArg (fun f => f 1) hrep
      exact hne hs0 ht0
    intro hbot
    have hmem : (y : V) ∈ (⊥ : Submodule ℂ V) := hbot ▸ ⟨hyW, y.property⟩
    exact hy_ne ((Submodule.mem_bot ℂ).1 hmem)
  · intro hne_bot
    obtain ⟨x, hx_mem, hx_ne⟩ := (Submodule.ne_bot_iff _).1 hne_bot
    let xt : T := ⟨x, hx_mem.2⟩
    let s : ℂ := b.repr xt 0
    let t : ℂ := b.repr xt 1
    have hxt : s • b 0 + t • b 1 = xt := by
      have hs := b.sum_repr xt
      rw [Fin.sum_univ_two] at hs
      exact hs
    have hx_eq : s • (b 0 : V) + t • (b 1 : V) = x := congrArg Subtype.val hxt
    refine ⟨s, t, ?_, ?_⟩
    · calc
        s • W.mkQ (b 0 : V) + t • W.mkQ (b 1 : V) =
            W.mkQ (s • (b 0 : V) + t • (b 1 : V)) := by rw [map_add, map_smul, map_smul]
        _ = W.mkQ x := by rw [hx_eq]
        _ = 0 := by
            rw [Submodule.mkQ_apply]
            exact (Submodule.Quotient.mk_eq_zero W).2 hx_mem.1
    · intro hs0 ht0
      apply hx_ne
      rw [← hx_eq, hs0, ht0, zero_smul, zero_smul, add_zero]

/-- **Split-Generator Characterization of Free-Germ Annihilation**:
For `D : RMEigenDecomposition V L` and any two-dimensional complex subspace `W ≤ V`, both
eigen-bivectors `π₁, π₂` map to `0` in `⋀* (V ⧸ W)` if and only if `W = ℂ·u₁ ⊕ ℂ·u₂` is spanned by
nonzero vectors `u₁ ∈ W ⊓ D.T₁` and `u₂ ∈ W ⊓ D.T₂`. -/
theorem killsBothEigenBivectors_iff_exists_split_generators
    {L : Submodule ℤ V} (D : RMEigenDecomposition V L)
    (W : Submodule ℂ V) (hW : Module.finrank ℂ W = 2) :
    D.KillsBothEigenBivectors W ↔
      ∃ u₁ ∈ W ⊓ D.T₁, ∃ u₂ ∈ W ⊓ D.T₂, u₁ ≠ 0 ∧ u₂ ≠ 0 ∧ W = Submodule.span ℂ {u₁, u₂} := by
  unfold RMEigenDecomposition.KillsBothEigenBivectors
    RMEigenDecomposition.eigenBivector₁ RMEigenDecomposition.eigenBivector₂
  rw [normalExteriorProj_bivector_eq_zero_iff, normalExteriorProj_bivector_eq_zero_iff]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨u₁, hu₁_mem, hu₁_ne⟩ := (Submodule.ne_bot_iff _).1 h1
    obtain ⟨u₂, hu₂_mem, hu₂_ne⟩ := (Submodule.ne_bot_iff _).1 h2
    refine ⟨u₁, hu₁_mem, u₂, hu₂_mem, hu₁_ne, hu₂_ne, ?_⟩
    let w₁ : W := ⟨u₁, hu₁_mem.1⟩
    let w₂ : W := ⟨u₂, hu₂_mem.1⟩
    have hliW : LinearIndependent ℂ ![w₁, w₂] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      have hval : s • u₁ + t • u₂ = 0 := congrArg Subtype.val hst
      have hsu : s • u₁ = (-t) • u₂ := by
        rw [neg_smul]
        exact eq_neg_iff_add_eq_zero.mpr hval
      have hmem : s • u₁ ∈ D.T₁ ⊓ D.T₂ :=
        ⟨D.T₁.smul_mem s hu₁_mem.2, hsu ▸ D.T₂.smul_mem (-t) hu₂_mem.2⟩
      rw [D.isCompl.inf_eq_bot, Submodule.mem_bot] at hmem
      have hs0 : s = 0 := (smul_eq_zero.1 hmem).resolve_right hu₁_ne
      have ht_smul : t • u₂ = 0 := by simpa [hs0] using hval
      have ht0 : t = 0 := (smul_eq_zero.1 ht_smul).resolve_right hu₂_ne
      exact ⟨hs0, ht0⟩
    have hfinW : Module.Finite ℂ W := Module.finite_of_finrank_pos (by omega)
    let S_W : Submodule ℂ W := Submodule.span ℂ (Set.range ![w₁, w₂])
    have hS_fin : Module.finrank ℂ S_W = 2 := by
      rw [finrank_span_eq_card hliW, Fintype.card_fin]
    have hS_top : S_W = ⊤ := Submodule.eq_top_of_finrank_eq (hS_fin.trans hW.symm)
    ext x
    constructor
    · intro hxW
      have hxS : (⟨x, hxW⟩ : W) ∈ S_W := hS_top ▸ Submodule.mem_top
      have hrange : (Set.range ![w₁, w₂] : Set W) = {w₁, w₂} := by
        ext z
        constructor
        · rintro ⟨i, rfl⟩
          fin_cases i <;> simp
        · intro hz
          rcases Set.mem_insert_iff.1 hz with rfl | h2'
          · exact ⟨0, rfl⟩
          · rw [Set.mem_singleton_iff.1 h2']
            exact ⟨1, rfl⟩
      rw [show S_W = Submodule.span ℂ {w₁, w₂} by rw [← hrange]] at hxS
      rw [Submodule.mem_span_pair] at hxS ⊢
      obtain ⟨a, b, hab⟩ := hxS
      exact ⟨a, b, congrArg Subtype.val hab⟩
    · intro hx
      exact Submodule.span_le.2 (by
        intro z hz
        rcases Set.mem_insert_iff.1 hz with rfl | h2'
        · exact hu₁_mem.1
        · rw [Set.mem_singleton_iff.1 h2']
          exact hu₂_mem.1) hx
  · rintro ⟨u₁, hu₁_mem, u₂, hu₂_mem, hu₁_ne, hu₂_ne, _⟩
    exact ⟨(Submodule.ne_bot_iff _).2 ⟨u₁, hu₁_mem, hu₁_ne⟩,
      (Submodule.ne_bot_iff _).2 ⟨u₂, hu₂_mem, hu₂_ne⟩⟩

/-- **Dimension Characterization of Codimension-Two Free-Germ Annihilation**:
For `D : RMEigenDecomposition V L` and any two-dimensional complex subspace `W ≤ V`, both
eigen-bivectors `π₁, π₂` vanish in `⋀* (V ⧸ W)` if and only if
`dim_ℂ (W ∩ T₁) = 1` and `dim_ℂ (W ∩ T₂) = 1`. -/
theorem killsBothEigenBivectors_iff_split_intersections
    {L : Submodule ℤ V} (D : RMEigenDecomposition V L)
    (W : Submodule ℂ V) (hW : Module.finrank ℂ W = 2) :
    D.KillsBothEigenBivectors W ↔
      Module.finrank ℂ ↥(W ⊓ D.T₁) = 1 ∧ Module.finrank ℂ ↥(W ⊓ D.T₂) = 1 := by
  constructor
  · intro hk
    obtain ⟨u₁, hu₁_mem, u₂, hu₂_mem, hu₁_ne, hu₂_ne, hspan⟩ :=
      (killsBothEigenBivectors_iff_exists_split_generators D W hW).1 hk
    have hint₁ : W ⊓ D.T₁ = Submodule.span ℂ {u₁} := by
      ext x
      constructor
      · intro hx
        have hxW : x ∈ Submodule.span ℂ {u₁, u₂} := hspan ▸ hx.1
        rw [Submodule.mem_span_pair] at hxW
        obtain ⟨a, b, rfl⟩ := hxW
        have hbu : b • u₂ ∈ D.T₁ ⊓ D.T₂ := by
          refine ⟨?_, D.T₂.smul_mem b hu₂_mem.2⟩
          have hsub : (a • u₁ + b • u₂) - a • u₁ ∈ D.T₁ :=
            D.T₁.sub_mem hx.2 (D.T₁.smul_mem a hu₁_mem.2)
          simpa using hsub
        rw [D.isCompl.inf_eq_bot, Submodule.mem_bot] at hbu
        have hb0 : b = 0 := (smul_eq_zero.1 hbu).resolve_right hu₂_ne
        rw [hb0, zero_smul, add_zero]
        exact Submodule.mem_span_singleton.2 ⟨a, rfl⟩
      · intro hx
        exact Submodule.span_le.2 (Set.singleton_subset_iff.2 hu₁_mem) hx
    have hint₂ : W ⊓ D.T₂ = Submodule.span ℂ {u₂} := by
      ext x
      constructor
      · intro hx
        have hxW : x ∈ Submodule.span ℂ {u₁, u₂} := hspan ▸ hx.1
        rw [Submodule.mem_span_pair] at hxW
        obtain ⟨a, b, rfl⟩ := hxW
        have hau : a • u₁ ∈ D.T₁ ⊓ D.T₂ := by
          refine ⟨D.T₁.smul_mem a hu₁_mem.2, ?_⟩
          have hsub : (a • u₁ + b • u₂) - b • u₂ ∈ D.T₂ :=
            D.T₂.sub_mem hx.2 (D.T₂.smul_mem b hu₂_mem.2)
          simpa using hsub
        rw [D.isCompl.inf_eq_bot, Submodule.mem_bot] at hau
        have ha0 : a = 0 := (smul_eq_zero.1 hau).resolve_right hu₁_ne
        rw [ha0, zero_smul, zero_add]
        exact Submodule.mem_span_singleton.2 ⟨b, rfl⟩
      · intro hx
        exact Submodule.span_le.2 (Set.singleton_subset_iff.2 hu₂_mem) hx
    rw [hint₁, hint₂, finrank_span_singleton hu₁_ne, finrank_span_singleton hu₂_ne]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    unfold RMEigenDecomposition.KillsBothEigenBivectors
      RMEigenDecomposition.eigenBivector₁ RMEigenDecomposition.eigenBivector₂
    rw [normalExteriorProj_bivector_eq_zero_iff, normalExteriorProj_bivector_eq_zero_iff]
    refine ⟨?_, ?_⟩
    · intro hbot
      rw [hbot, finrank_bot] at h1
      omega
    · intro hbot
      rw [hbot, finrank_bot] at h2
      omega

end SplitPlaneCriterion

end
end
end TruthMines.QuarticCMSplitTangentSurface
