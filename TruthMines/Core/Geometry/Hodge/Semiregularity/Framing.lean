module

public import TruthMines.Core.Geometry.Hodge.Semiregularity.MovingIdeal

/-!
# Linear changes of a filtered complex over a parameter algebra

A B-linear trivialization congruent to the identity gives the
original subspace over an ideal J annihilated by the parameters.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.Geometry.Hodge.Semiregularity

open TensorProduct

variable {K B V : Type*} [Field K] [CommRing B] [Algebra K B] [AddCommGroup V] [Module K V]
  {m J S : Ideal B} {x y : B ⊗[K] V} {N : Submodule K V}

namespace coefficients

theorem extract_zero (hx : x ∈ coefficients J (⊤ : Submodule K V)) (l : B →ₗ[K] K)
    (hl : ∀ a ∈ J, l a = 0) : extract B l x = 0 := by
  apply coefficients.induction hx
  · intro a ha z _
    rw [extract_tmul, hl a ha, zero_smul]
  · intro z w hz hw
    rw [map_add,hz,hw,add_zero]

/-- Membership in the coefficient ideal is tested on functionals
vanishing on that ideal. -/
theorem of_extract_zero (hx : ∀ l : B →ₗ[K] K, (∀ a ∈ J, l a = 0) → extract B l x = 0) :
    x ∈ coefficients J (⊤ : Submodule K V) := by
  let L := J.restrictScalars K
  obtain ⟨p,hp⟩ := retraction L
  let f := L.subtype.comp p
  have e : TensorProduct.map f (LinearMap.id : V →ₗ[K] V) x = x := by
    apply tensor_ext
    intro l
    rw [extract_map,LinearMap.id_apply]
    have h := hx (l.comp f - l) (fun a ha => sub_eq_zero.mpr
      (congrArg l (congrArg L.subtype (hp ⟨a,ha⟩))))
    have hsub (w : B ⊗[K] V) :
        extract B (l.comp f - l) w = extract B (l.comp f) w - extract B l w := by
      induction w using TensorProduct.inductionOn with
      | tmul b z => rw [extract_tmul,extract_tmul,extract_tmul,LinearMap.sub_apply,sub_smul]
      | add a b ha hb => rw [map_add,ha,hb,map_add,map_add,add_sub_add_comm]
    exact sub_eq_zero.mp ((hsub x).symm.trans h)
  rw [← e]
  clear e hx
  induction x using TensorProduct.inductionOn with
  | tmul b z =>
    rw [TensorProduct.map_tmul]
    exact coefficients.tmul (p b).property Submodule.mem_top
  | add a b ha hb =>
    rw [map_add]
    exact Submodule.add_mem _ ha hb

theorem degree_representative {d : V →ₗ[K] V} (hd : N ⊓ LinearMap.range d ≤ N.map d)
    (hy : y ∈ coefficients S (⊤ : Submodule K V))
    (he : ∀ l : B →ₗ[K] K, (∀ a ∈ J, l a = 0) → extract B l y ∈ N ⊓ LinearMap.range d) :
    ∃ u ∈ coefficients S N, y - d.lTensor B u ∈ coefficients J (⊤ : Submodule K V) := by
  let L := N.map d
  obtain ⟨p,hp⟩ := retraction L
  let f := L.subtype.comp p
  have hv : f.lTensor B y ∈ coefficients S L :=
    coefficients.map_mem f (fun z _ => (p z).property) hy
  have hp' : ∃ u ∈ coefficients S N, d.lTensor B u = f.lTensor B y := by
    refine coefficients.induction (p := fun w => ∃ u ∈ coefficients S N, d.lTensor B u = w)
      hv ?_ ?_
    · rintro b hb _ ⟨v,hv,rfl⟩
      exact ⟨b ⊗ₜ[K] v,tmul hb hv,LinearMap.lTensor_tmul _ _ _ _⟩
    · rintro a b ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
      exact ⟨u+v,Submodule.add_mem _ hu hv,map_add _ _ _⟩
  obtain ⟨u,hu,heu⟩ := hp'
  refine ⟨u,hu,of_extract_zero ?_⟩
  intro l hl
  rw [heu,map_sub,extract_lTensor,sub_eq_zero]
  exact (congrArg L.subtype (hp ⟨_,hd (he l hl)⟩)).symm

end coefficients

/-- A trivialization of a moving subspace over the parameter algebra.
Reduction to the central fibre is the identity. -/
structure Framing (m : Ideal B) (N : Submodule K V) (W : Submodule K (B ⊗[K] V)) where
  g : B ⊗[K] V ≃ₗ[B] B ⊗[K] V
  central : ∀ x, g x - x ∈ coefficients m (⊤ : Submodule K V)
  mem : ∀ x, x ∈ W ↔ g x ∈ coefficients (⊤ : Ideal B) N

namespace Framing
variable {W : Submodule K (B ⊗[K] V)} (F : Framing m N W)

theorem central_symm (x : B ⊗[K] V) : F.g.symm x - x ∈ coefficients m (⊤ : Submodule K V) := by
  simpa only [LinearEquiv.apply_symm_apply,neg_sub] using
    Submodule.neg_mem _ (F.central (F.g.symm x))

theorem close_linear (g : B ⊗[K] V →ₗ[B] B ⊗[K] V)
    (hg : ∀ x, g x - x ∈ coefficients m (⊤ : Submodule K V))
    (hx : x ∈ coefficients S (⊤ : Submodule K V)) :
    g x - x ∈ coefficients (S*m) (⊤ : Submodule K V) := by
  refine coefficients.induction (p := fun a => g a - a ∈ coefficients (S*m) (⊤ : Submodule K V))
    hx ?_ ?_
  · intro b hb v _
    rw [show b ⊗ₜ[K] v = b • ((1:B) ⊗ₜ[K] v) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],map_smul]
    erw [← smul_sub b (g ((1:B) ⊗ₜ[K] v)) ((1:B) ⊗ₜ[K] v)]
    refine coefficients.induction (p := fun w => b • w ∈ coefficients (S*m) (⊤ : Submodule K V))
      (hg _) ?_ ?_
    · intro a ha u _
      rw [TensorProduct.smul_tmul',smul_eq_mul]
      exact coefficients.tmul (Ideal.mul_mem_mul hb ha) Submodule.mem_top
    · intro a c ha hc
      rw [smul_add]
      exact Submodule.add_mem _ ha hc
  · intro a b ha hb
    rw [map_add,add_sub_add_comm]
    exact Submodule.add_mem _ ha hb

theorem close (hx : x ∈ coefficients S (⊤ : Submodule K V)) :
    F.g x - x ∈ coefficients (S*m) (⊤ : Submodule K V) :=
  close_linear F.g.toLinearMap F.central hx

theorem close_symm (hx : x ∈ coefficients S (⊤ : Submodule K V)) :
    F.g.symm x - x ∈ coefficients (S*m) (⊤ : Submodule K V) :=
  close_linear F.g.symm.toLinearMap F.central_symm hx

include F in
theorem special (h : Small m J) : W ⊓ coefficients J (⊤ : Submodule K V) = coefficients J N := by
  have e {a : B ⊗[K] V} (ha : a ∈ coefficients J (⊤ : Submodule K V)) : F.g a = a := by
    have h' := F.close ha
    rw [mul_comm,h.annihilated] at h'
    apply sub_eq_zero.mp
    apply tensor_ext
    intro l
    rw [coefficients.extract_zero h' l (by simp),map_zero]
  apply le_antisymm
  · intro x hx
    have he := (F.mem x).mp hx.1
    rw [e hx.2] at he
    exact coefficients.of_extract hx.2 (fun l => coefficients.extract_mem l he)
  · intro x hx
    have h₁ := coefficients.mono le_rfl (le_top : N ≤ ⊤) hx
    refine ⟨(F.mem _).mpr ?_,h₁⟩
    rw [e h₁]
    exact coefficients.mono le_top le_rfl hx

end Framing
end TruthMines.Core.Geometry.Hodge.Semiregularity
