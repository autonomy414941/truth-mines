module

public import TruthMines.Core.Geometry.Hodge.Pure.Basic

/-!
# The Hodge coniveau filtration

The corrected definition takes the largest rational sub-Hodge structure with
both indices at least the prescribed bound. We construct it as a supremum,
prove its universal property, and identify the diagonal step with the rational
Hodge classes. We do not assume effectivity, so the indices and the bounds
may be negative.

See A. Grothendieck, *Hodge's general conjecture is false for trivial
reasons*, Topology 8 (1969), 299–303. C. Voisin, *Hodge and generalized Hodge
conjectures, coniveau and algebraic cycles* (2025), Section 4.
-/

@[expose] public noncomputable section

open scoped ComplexConjugate TensorProduct
open LinearMap

namespace TruthMines.Core.Geometry.Hodge

namespace PureHodge

variable {V U : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup U] [Module ℚ U]
variable [FiniteDimensional ℚ V] [FiniteDimensional ℚ U] {w : ℤ}
variable {H : PureHodge V w} {K : PureHodge U w}

variable {c c' : ℤ} {W W' : Submodule ℚ V} {f : V →ₗ[ℚ] U}

/-- The complexification of `W` has zero projection outside the indicated band.
This condition alone does not require stability under the projections. -/
def InBand (H : PureHodge V w) (c : ℤ) (W : Submodule ℚ V) : Prop :=
  ∀ p, p < c ∨ w - p < c → ∀ z ∈ W.baseChange ℂ, H.proj p z = 0

/-- Sum of all rational sub-Hodge structures with both indices at least `c`. -/
def coniveau (H : PureHodge V w) (c : ℤ) : Submodule ℚ V :=
  ⨆ T : {T : Submodule ℚ V // H.IsSub T ∧ H.InBand c T}, T.val

theorem InBand.mono (h : H.InBand c W) (hW : W' ≤ W) : H.InBand c W' :=
  fun p hp z hz => h p hp z (Submodule.baseChange_mono ℂ hW hz)

theorem InBand.lower (h : H.InBand c W) (hle : c' ≤ c) : H.InBand c' W :=
  fun p hp => h p (hp.imp (fun ht => lt_of_lt_of_le ht hle) (fun ht => lt_of_lt_of_le ht hle))

theorem isSub_iSup {ι : Sort*} {F : ι → Submodule ℚ V} (h : ∀ i, H.IsSub (F i)) :
    H.IsSub (⨆ i, F i) := by
  intro p z hz
  rw [complexification_iSup] at hz ⊢
  refine Submodule.iSup_induction (fun i => (F i).baseChange ℂ)
    (motive := fun x => H.proj p x ∈ ⨆ i, (F i).baseChange ℂ) hz ?_ ?_ ?_
  · exact fun i x hx => Submodule.mem_iSup_of_mem i (h i p x hx)
  · simp
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy

theorem inBand_iSup {ι : Sort*} {F : ι → Submodule ℚ V} (h : ∀ i, H.InBand c (F i)) :
    H.InBand c (⨆ i, F i) := by
  intro p hp z hz
  rw [complexification_iSup] at hz
  refine Submodule.iSup_induction (fun i => (F i).baseChange ℂ)
    (motive := fun x => H.proj p x = 0) hz ?_ ?_ ?_
  · exact fun i => h i p hp
  · exact map_zero _
  · intro x y hx hy
    rw [map_add, hx, hy, add_zero]

theorem isSub_coniveau (H : PureHodge V w) (c : ℤ) : H.IsSub (H.coniveau c) :=
  isSub_iSup fun T => T.property.1

theorem inBand_coniveau (H : PureHodge V w) (c : ℤ) : H.InBand c (H.coniveau c) :=
  inBand_iSup fun T => T.property.2

theorem le_coniveau (hs : H.IsSub W) (hb : H.InBand c W) : W ≤ H.coniveau c :=
  le_iSup (fun T : {T : Submodule ℚ V // H.IsSub T ∧ H.InBand c T} => T.val) ⟨W, hs, hb⟩

theorem IsSub.le_coniveau_iff (hs : H.IsSub W) : W ≤ H.coniveau c ↔ H.InBand c W :=
  ⟨(H.inBand_coniveau c).mono, le_coniveau hs⟩

theorem coniveau_antitone (H : PureHodge V w) : Antitone H.coniveau :=
  fun _ c h => le_coniveau (H.isSub_coniveau c) ((H.inBand_coniveau c).lower h)

theorem coniveau_eq_top_iff (H : PureHodge V w) (c : ℤ) :
    H.coniveau c = ⊤ ↔ H.InBand c ⊤ :=
  eq_top_iff.trans H.isSub_top.le_coniveau_iff

theorem coniveau_eq_bot (H : PureHodge V w) (hc : w < 2 * c) : H.coniveau c = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  change x = 0
  apply one_tmul_eq_zero.mp
  apply H.eq_zero_of_proj_eq_zero
  exact fun p => H.inBand_coniveau c p (by omega) _ (Submodule.tmul_mem_baseChange_of_mem 1 hx)

theorem IsMorphism.inBand_map (hf : H.IsMorphism K f) (h : H.InBand c W) :
    K.InBand c (W.map f) := by
  intro p hp z hz
  rw [complexification_map] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  rw [← hf, h p hp x hx, map_zero]

theorem IsMorphism.map_coniveau_le (hf : H.IsMorphism K f) (c : ℤ) :
    (H.coniveau c).map f ≤ K.coniveau c :=
  le_coniveau (hf.map (H.isSub_coniveau c)) (hf.inBand_map (H.inBand_coniveau c))

/-- A rational vector of pure diagonal type spans a rational Hodge line or zero. -/
theorem span_hodge_class (hw : w = 2 * c) {x : V}
    (hx : H.proj c ((1 : ℂ) ⊗ₜ[ℚ] x) = (1 : ℂ) ⊗ₜ[ℚ] x) :
    H.IsSub (Submodule.span ℚ {x}) ∧ H.InBand c (Submodule.span ℚ {x}) := by
  have hproj (p : ℤ) (z : ℂ ⊗[ℚ] V) (hz : z ∈ (Submodule.span ℚ {x}).baseChange ℂ) :
      H.proj p z = if p = c then z else 0 := by
    rw [Submodule.baseChange_span, Set.image_singleton, Submodule.mem_span_singleton] at hz
    obtain ⟨a, rfl⟩ := hz
    change H.proj p (a • ((1 : ℂ) ⊗ₜ[ℚ] x)) = _
    have he := H.proj_proj p c ((1 : ℂ) ⊗ₜ[ℚ] x)
    rw [hx] at he
    rw [map_smul, he]
    split
    · rfl
    · exact smul_zero _
  constructor
  · intro p z hz
    rw [hproj p z hz]
    split
    · exact hz
    · exact Submodule.zero_mem _
  · intro p hp z hz
    have hpc : p ≠ c := by omega
    simp [hproj p z hz, hpc]

/-- On the diagonal the corrected definition recovers the ordinary Hodge classes. -/
theorem mem_coniveau_diagonal_iff (H : PureHodge V w) (hw : w = 2 * c) (x : V) :
    x ∈ H.coniveau c ↔ H.proj c ((1 : ℂ) ⊗ₜ[ℚ] x) = (1 : ℂ) ⊗ₜ[ℚ] x := by
  constructor
  · intro hx
    apply H.proj_eq_self_of_others_zero
    exact fun q hq => H.inBand_coniveau c q (by omega) _
      (Submodule.tmul_mem_baseChange_of_mem 1 hx)
  · intro hx
    obtain ⟨hs, hb⟩ := span_hodge_class hw hx
    exact le_coniveau hs hb (Submodule.subset_span (Set.mem_singleton x))

end PureHodge

end TruthMines.Core.Geometry.Hodge
