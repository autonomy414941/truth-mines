module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Rational

/-!
# Projectivity on the dual side

The rational polarizing map identifies the Tate-twisted dual
with the original weight-one space. It transfers projectivity
to every rational marking of the dual.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification TruthMines.MixedRamification.KS
open scoped TensorProduct

open Module
variable {X : Type} [AddCommGroup X] [Module ℚ X]
  [FiniteDimensional ℚ X] {J : Module.End ℝ (ℝ ⊗[ℚ] X)}


theorem dualJ_cov (u : ℝ ⊗[ℚ] Dual ℚ X) :
    dualReal X (dualJ J u) = -(J.dualMap (dualReal X u)) :=
  LinearMap.ext (dualJ_apply J u)

theorem polarizing_iso (h : Polarizable J) :
    ∃ f : Dual ℚ X ≃ₗ[ℚ] X, Compatible (dualJ J) J f.toLinearMap := by
  obtain ⟨E,ha,hs,hp⟩ := h
  obtain ⟨p,ep⟩ := rational_alternating ha.rat
  have hne : Function.Injective p := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro v hv
    by_contra hn
    let z : ℝ ⊗[ℚ] Dual ℚ X := 1 ⊗ₜ[ℚ] v
    have he : dualReal X z ≠ 0 := (map_ne_zero_iff _ rationalPoint_inj).mpr hn
    have hpos := hp _ he
    let w := (dualReal X).symm (J.dualMap (dualReal X z))
    have e := extend_pairing ep z w
    rw [show dualReal X w = J.dualMap (dualReal X z) from (dualReal X).apply_symm_apply _,
      show p.baseChange ℝ z = 0 by
        unfold z;rw [LinearMap.baseChange_tmul,hv,TensorProduct.tmul_zero],map_zero] at e
    exact (ne_of_gt hpos) e.symm
  have hr : finrank ℚ (Dual ℚ X) = finrank ℚ X :=
    (finrank_eq_card_basis (finBasis ℚ X).dualBasis).trans (Fintype.card_fin _)
  let f := LinearEquiv.ofBijective p
    ⟨hne,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp hne⟩
  refine ⟨f,?_⟩
  change Compatible (dualJ J) J p
  intro u
  apply (evalEquiv ℝ (ℝ ⊗[ℚ] X)).injective
  apply LinearMap.ext
  intro z
  obtain ⟨w,rfl⟩ := (dualReal X).surjective z
  change dualReal X w (p.baseChange ℝ (dualJ J u)) =
    dualReal X w (J (p.baseChange ℝ u))
  have e := extend_pairing ep u (dualJ J w)
  rw [dualJ_apply] at e
  rw [extend_pairing ep, dualJ_cov,map_neg,LinearMap.neg_apply,hs,neg_neg]
  rw [dualJ_cov,map_neg] at e
  exact (neg_inj.mp e).symm

theorem polarizable_dual (h : Polarizable J) : Polarizable (dualJ J) := by
  obtain ⟨f,hf⟩ := polarizing_iso h
  apply h.transfer f.symm
  let g := f.toLinearMap.baseChange ℝ
  let k := f.symm.toLinearMap.baseChange ℝ
  have he (u) : k (g u) = u := by
    change (f.symm.toLinearMap.baseChange ℝ ∘ₗ f.toLinearMap.baseChange ℝ) u = _
    rw [← LinearMap.baseChange_comp,show f.symm.toLinearMap ∘ₗ f.toLinearMap = LinearMap.id by
      apply LinearMap.ext; exact f.symm_apply_apply,LinearMap.baseChange_id,LinearMap.id_apply]
  have he' (u) : g (k u) = u := by
    change (f.toLinearMap.baseChange ℝ ∘ₗ f.symm.toLinearMap.baseChange ℝ) u = _
    rw [← LinearMap.baseChange_comp,show f.toLinearMap ∘ₗ f.symm.toLinearMap = LinearMap.id by
      apply LinearMap.ext; exact f.apply_symm_apply,LinearMap.baseChange_id,LinearMap.id_apply]
  intro v
  have e : g (dualJ J (k v)) = J (g (k v)) := hf _
  rw [he'] at e
  change k (J v) = dualJ J (k v)
  rw [← e,he]

end

end TruthMines.ElevenTwist
