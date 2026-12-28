module

public import TruthMines.Results.FewDistances.ThreeDistance64.SupportRay
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Equal-radius supports over a line or plane in finite dimension -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A nonzero real functional whose kernel includes a full hyperplane
has exactly that kernel. -/
theorem dual_kernel_eq_of_full_hyperplane
    (L : Submodule ℝ E) (hL : Module.finrank ℝ E ≤ Module.finrank ℝ L + 1)
    (f : StrongDual ℝ E) (z : E) (hz : f z ≠ 0)
    (hLf : L ≤ LinearMap.ker f.toLinearMap) : L = LinearMap.ker f.toLinearMap := by
  have hsurj : Function.Surjective f.toLinearMap := by
    intro r
    refine ⟨(r/f z) • z, ?_⟩
    change f ((r/f z) • z) = r
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hz]
  have hr : Module.finrank ℝ (LinearMap.range f.toLinearMap) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj]
    simp
  have ht := f.toLinearMap.finrank_range_add_finrank_ker
  rw [hr] at ht
  exact Submodule.eq_of_le_of_finrank_le hLf (by omega)

/-- A common positive margin makes supports killing one full hyperplane
agree on a single level. The target need not span its ambient space. -/
theorem exists_common_level_of_full_hyperplane (L : Submodule ℝ E)
    (hL : Module.finrank ℝ E ≤ Module.finrank ℝ L + 1) {T : Set E} {m : E} {ρ : ℝ}
    (hn : T.Nonempty) (hρ : 0 < ρ)
    (hd : ∀ x ∈ T, ∀ y ∈ T, ‖x-y‖ < 2*ρ)
    (hsup : ∀ x ∈ T, ∃ f : StrongDual ℝ E,
      ‖f‖ ≤ 1 ∧ L ≤ LinearMap.ker f.toLinearMap ∧ ρ ≤ f (x-m) ∧
        ∀ y ∈ T, f y ≤ f x) :
    ∃ f : StrongDual ℝ E, ∃ a : ℝ, L = LinearMap.ker f.toLinearMap ∧ ∀ x ∈ T, f x = a := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨f,hf,hLf,hM,hF⟩ := hsup x hx
  have hnz : f (x-m) ≠ 0 := (hρ.trans_le hM).ne'
  have hL' := dual_kernel_eq_of_full_hyperplane L hL f (x-m) hnz hLf
  refine ⟨f,f x,hL',?_⟩
  intro y hy
  obtain ⟨g,hg,hLg,hMy,hG⟩ := hsup y hy
  have hker : LinearMap.ker f.toLinearMap ≤ LinearMap.ker g.toLinearMap := by
    rw [← hL']
    exact hLg
  have he := dual_eq_smul_of_kernel_le f g hker (x-m) hnz
  exact (support_level_eq_of_proportional_duals hf hg hρ hM hMy he (hF y hy) (hG x hx) (hd x hx y hy)).symm

/-- In a normed plane, targets at the common diameter distance from
two distinct anchors lie along their anchor line direction, provided
the target diameter is strictly smaller. -/
theorem planar_two_anchor_collinear {S T : Set E} {p q : E} {R : ℝ}
    (hdim : Module.finrank ℝ E ≤ 2) (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q)
    (hTS : T ⊆ S) (hn : T.Nonempty)
    (hd : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ R)
    (ht : ∀ x ∈ T, ∀ y ∈ T, ‖x-y‖ < R)
    (heq : ∀ x ∈ T, ‖x-p‖ = R ∧ ‖x-q‖ = R) :
    ∃ x ∈ T, ∀ y ∈ T, ∃ a : ℝ, y-x = a • (p-q) := by
  let L : Submodule ℝ E := Submodule.span ℝ ({p-q} : Set E)
  let m := (1/2 : ℝ) • (p+q)
  let ρ := R - ‖p-q‖ / 2
  have hD : ‖p-q‖ ≤ R := hd p hp q hq
  have hD' : 0 < ‖p-q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hLr : Module.finrank ℝ L = 1 :=
    finrank_span_singleton (sub_ne_zero.mpr hpq)
  obtain ⟨f,w,hfK,hF⟩ := exists_common_level_of_full_hyperplane (m := m) (ρ := ρ) L
    (by rw [hLr]; simpa using hdim) hn hρ (by
      intro x hx y hy
      dsimp [ρ]
      linarith [ht x hx y hy]) (by
        intro x hx
        obtain ⟨f,hf,hq',hs,hM⟩ := exists_two_anchor_support hp hq hd (heq x hx).1 (heq x hx).2
        refine ⟨f,hf,?_,hM,fun y hy => hs y (hTS hy)⟩
        apply Submodule.span_le.mpr
        intro a ha
        have ha' : a = p-q := Set.mem_singleton_iff.mp ha
        subst a
        exact LinearMap.mem_ker.mpr hq')
  obtain ⟨x,hx⟩ := hn
  refine ⟨x,hx,?_⟩
  intro y hy
  have hxy : y-x ∈ L := by
    rw [hfK]
    apply LinearMap.mem_ker.mpr
    change f (y-x) = 0
    rw [map_sub, hF y hy, hF x hx, sub_self]
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hxy
  exact ⟨a,ha.symm⟩

end TruthMines.FewDistances.ThreeDistance64
