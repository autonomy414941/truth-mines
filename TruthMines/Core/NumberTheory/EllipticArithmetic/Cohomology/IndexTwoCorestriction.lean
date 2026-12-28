module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ContinuousCorestriction
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ContinuousTransferCochain

/-!
# Index-two corestriction on continuous degree-one cohomology

The explicit index-two transfer formula is obtained from the actual inverse
Shapiro image followed by the native coefficient trace, not a second
cohomology transfer.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

open CategoryTheory Filter Topology groupCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open scoped Classical Topology

variable {G : Type} [Group G]

theorem idx2_sq_mem (N : Subgroup G) (g₀ : G) (hg₀ : g₀ ∉ N)
    (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N) :
    g₀ * g₀ ∈ N := by
  rcases hcov g₀⁻¹ with h1 | h2
  · exact absurd (N.inv_mem_iff.mp h1) hg₀
  · have h3 := N.inv_mem h2
    simpa only [mul_inv_rev, inv_inv] using h3

theorem idx2_mul_mem_of_not_mem (N : Subgroup G) [N.Normal] (g₀ : G) (hg₀ : g₀ ∉ N)
    (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N) {x : G} (hx : x ∉ N) :
    g₀ * x ∈ N := by
  have hx' : x * g₀⁻¹ ∈ N := (hcov x).resolve_left hx
  have hc : g₀ * (x * g₀⁻¹) * g₀⁻¹ ∈ N := Subgroup.Normal.conj_mem ‹_› _ hx' g₀
  have hm : (g₀ * (x * g₀⁻¹) * g₀⁻¹) * (g₀ * g₀) ∈ N :=
    N.mul_mem hc (idx2_sq_mem N g₀ hg₀ hcov)
  convert hm using 1
  group

theorem idx2_mul_not_mem_of_mem (N : Subgroup G) (g₀ : G) (hg₀ : g₀ ∉ N)
    {x : G} (hx : x ∈ N) :
    g₀ * x ∉ N := by
  intro h
  apply hg₀
  have h1 := N.mul_mem h (N.inv_mem hx)
  simpa only [mul_assoc, mul_inv_cancel, mul_one] using h1

def idx2Retract (N : Subgroup G) (g₀ : G) (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N) (x : G) : N :=
  if hx : x ∈ N then ⟨x, hx⟩ else ⟨x * g₀⁻¹, (hcov x).resolve_left hx⟩

theorem idx2Retract_of_mem (N : Subgroup G) (g₀ : G) (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N)
    {x : G} (hx : x ∈ N) :
    idx2Retract N g₀ hcov x = ⟨x, hx⟩ := by
  simp only [idx2Retract, hx, ↓reduceDIte]

theorem idx2Retract_of_not_mem (N : Subgroup G) (g₀ : G) (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N)
    {x : G} (hx : x ∉ N) :
    idx2Retract N g₀ hcov x = ⟨x * g₀⁻¹, (hcov x).resolve_left hx⟩ := by
  simp only [idx2Retract, hx, ↓reduceDIte]

theorem idx2Retract_left_mul (N : Subgroup G) (g₀ : G) (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N)
    (s : N) (x : G) :
    idx2Retract N g₀ hcov (s.val * x) = s * idx2Retract N g₀ hcov x := by
  by_cases hx : x ∈ N
  · have hsx : s.val * x ∈ N := N.mul_mem s.prop hx
    rw [idx2Retract_of_mem N g₀ hcov hsx, idx2Retract_of_mem N g₀ hcov hx]
    rfl
  · have hsx : s.val * x ∉ N := by
      intro h
      apply hx
      have h1 := N.mul_mem (N.inv_mem s.prop) h
      simpa only [inv_mul_cancel_left] using h1
    rw [idx2Retract_of_not_mem N g₀ hcov hsx, idx2Retract_of_not_mem N g₀ hcov hx]
    ext
    exact mul_assoc s.val x g₀⁻¹

theorem continuous_idx2Retract [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) (hN_open : IsOpen (N : Set G))
    (g₀ : G) (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N) :
    Continuous (idx2Retract N g₀ hcov) := by
  refine Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun x₀ ↦ ?_) _
  by_cases hx₀ : x₀ ∈ N
  · have h_ev : (fun x : G ↦ (idx2Retract N g₀ hcov x : G)) =ᶠ[𝓝 x₀] id :=
      Filter.eventually_of_mem (hN_open.mem_nhds hx₀) fun x hx ↦
        congrArg Subtype.val (idx2Retract_of_mem N g₀ hcov hx)
    exact continuousAt_id.congr h_ev.symm
  · have h_closed : IsClosed (N : Set G) := N.isClosed_of_isOpen hN_open
    have h_ev : (fun x : G ↦ (idx2Retract N g₀ hcov x : G)) =ᶠ[𝓝 x₀] fun x : G ↦ x * g₀⁻¹ :=
      Filter.eventually_of_mem (h_closed.isOpen_compl.mem_nhds hx₀) fun x hx ↦
        congrArg Subtype.val (idx2Retract_of_not_mem N g₀ hcov hx)
    exact (continuous_id.mul continuous_const).continuousAt.congr h_ev.symm

def idx2TraceFun (N : Subgroup G) (g₀ : G) (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N)
    (A : Rep ℤ G) (z : N → A) (x : G) : A :=
  z (idx2Retract N g₀ hcov x) + A.ρ g₀⁻¹ (z (idx2Retract N g₀ hcov (g₀ * x)))

theorem idx2TraceFun_of_mem (N : Subgroup G) [N.Normal] (g₀ : G) (hg₀ : g₀ ∉ N)
    (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N) (A : Rep ℤ G) (z : N → A)
    {x : G} (hx : x ∈ N) :
    idx2TraceFun N g₀ hcov A z x =
      z ⟨x, hx⟩ + A.ρ g₀⁻¹ (z ⟨g₀ * x * g₀⁻¹, Subgroup.Normal.conj_mem ‹_› x hx g₀⟩) := by
  unfold idx2TraceFun
  rw [idx2Retract_of_mem N g₀ hcov hx,
    idx2Retract_of_not_mem N g₀ hcov (idx2_mul_not_mem_of_mem N g₀ hg₀ hx)]

theorem idx2TraceFun_of_not_mem (N : Subgroup G) [N.Normal] (g₀ : G) (hg₀ : g₀ ∉ N)
    (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N) (A : Rep ℤ G) (z : N → A)
    {x : G} (hx : x ∉ N) :
    idx2TraceFun N g₀ hcov A z x =
      z ⟨x * g₀⁻¹, (hcov x).resolve_left hx⟩ +
        A.ρ g₀⁻¹ (z ⟨g₀ * x, idx2_mul_mem_of_not_mem N g₀ hg₀ hcov hx⟩) := by
  unfold idx2TraceFun
  rw [idx2Retract_of_not_mem N g₀ hcov hx,
    idx2Retract_of_mem N g₀ hcov (idx2_mul_mem_of_not_mem N g₀ hg₀ hcov hx)]

theorem idx2TraceFun_isLocallyConstant [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) (hN_open : IsOpen (N : Set G))
    (g₀ : G) (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N) (A : Rep ℤ G)
    {z : N → A} (hz : IsLocallyConstant z) :
    IsLocallyConstant (idx2TraceFun N g₀ hcov A z) := by
  have hret := continuous_idx2Retract N hN_open g₀ hcov
  have h₁ : IsLocallyConstant (fun x : G ↦ z (idx2Retract N g₀ hcov x)) :=
    hz.comp_continuous hret
  have h₂ : IsLocallyConstant (fun x : G ↦ z (idx2Retract N g₀ hcov (g₀ * x))) :=
    hz.comp_continuous (hret.comp (continuous_const.mul continuous_id))
  exact h₁.add (h₂.comp (A.ρ g₀⁻¹))

theorem idx2TraceFun_mem_cocycles₁ (N : Subgroup G) [N.Normal] (g₀ : G) (hg₀ : g₀ ∉ N)
    (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N) (A : Rep ℤ G)
    (z : cocycles₁ (Rep.res N.subtype A)) :
    idx2TraceFun N g₀ hcov A z ∈ cocycles₁ A := by
  rw [mem_cocycles₁_iff]
  intro g₁ g₂
  have hzcoc := (mem_cocycles₁_iff z).mp z.prop
  by_cases hg₁ : g₁ ∈ N
  · let s₁ : N := ⟨g₁, hg₁⟩
    let u₁ : N := ⟨g₀ * g₁ * g₀⁻¹, Subgroup.Normal.conj_mem ‹_› g₁ hg₁ g₀⟩
    have hr₁ : idx2Retract N g₀ hcov (g₁ * g₂) = s₁ * idx2Retract N g₀ hcov g₂ :=
      idx2Retract_left_mul N g₀ hcov s₁ g₂
    have hmul_u : g₀ * (g₁ * g₂) = u₁.val * (g₀ * g₂) := by dsimp [u₁]; group
    have hr₂ : idx2Retract N g₀ hcov (g₀ * (g₁ * g₂)) = u₁ * idx2Retract N g₀ hcov (g₀ * g₂) := by
      rw [hmul_u]
      exact idx2Retract_left_mul N g₀ hcov u₁ (g₀ * g₂)
    have hr₁0 : idx2Retract N g₀ hcov g₁ = s₁ := idx2Retract_of_mem N g₀ hcov hg₁
    have hr₂0 : idx2Retract N g₀ hcov (g₀ * g₁) = u₁ :=
      idx2Retract_of_not_mem N g₀ hcov (idx2_mul_not_mem_of_mem N g₀ hg₀ hg₁)
    unfold idx2TraceFun
    rw [hr₁, hr₂, hr₁0, hr₂0, hzcoc s₁ _, hzcoc u₁ _]
    have hρ₁ : (Rep.res N.subtype A).ρ s₁ (z (idx2Retract N g₀ hcov g₂)) =
        A.ρ g₁ (z (idx2Retract N g₀ hcov g₂)) := rfl
    have hρ₂ : (Rep.res N.subtype A).ρ u₁ (z (idx2Retract N g₀ hcov (g₀ * g₂))) =
        A.ρ (g₀ * g₁ * g₀⁻¹) (z (idx2Retract N g₀ hcov (g₀ * g₂))) := rfl
    rw [hρ₁, hρ₂, map_add, map_add]
    have hcomm : A.ρ g₀⁻¹ (A.ρ (g₀ * g₁ * g₀⁻¹) (z (idx2Retract N g₀ hcov (g₀ * g₂)))) =
        A.ρ g₁ (A.ρ g₀⁻¹ (z (idx2Retract N g₀ hcov (g₀ * g₂)))) := by
      rw [← Module.End.mul_apply, ← A.ρ.map_mul, ← Module.End.mul_apply, ← A.ρ.map_mul]
      congr 1
      group
    rw [hcomm]
    abel
  · let v₁ : N := ⟨g₁ * g₀⁻¹, (hcov g₁).resolve_left hg₁⟩
    let w₁ : N := ⟨g₀ * g₁, idx2_mul_mem_of_not_mem N g₀ hg₀ hcov hg₁⟩
    have hmul_v : g₁ * g₂ = v₁.val * (g₀ * g₂) := by dsimp [v₁]; group
    have hr₁ : idx2Retract N g₀ hcov (g₁ * g₂) = v₁ * idx2Retract N g₀ hcov (g₀ * g₂) := by
      rw [hmul_v]
      exact idx2Retract_left_mul N g₀ hcov v₁ (g₀ * g₂)
    have hmul_w : g₀ * (g₁ * g₂) = w₁.val * g₂ := by dsimp [w₁]; group
    have hr₂ : idx2Retract N g₀ hcov (g₀ * (g₁ * g₂)) = w₁ * idx2Retract N g₀ hcov g₂ := by
      rw [hmul_w]
      exact idx2Retract_left_mul N g₀ hcov w₁ g₂
    have hr₁0 : idx2Retract N g₀ hcov g₁ = v₁ := idx2Retract_of_not_mem N g₀ hcov hg₁
    have hr₂0 : idx2Retract N g₀ hcov (g₀ * g₁) = w₁ :=
      idx2Retract_of_mem N g₀ hcov (idx2_mul_mem_of_not_mem N g₀ hg₀ hcov hg₁)
    unfold idx2TraceFun
    rw [hr₁, hr₂, hr₁0, hr₂0, hzcoc v₁ _, hzcoc w₁ _]
    have hρ₁ : (Rep.res N.subtype A).ρ v₁ (z (idx2Retract N g₀ hcov (g₀ * g₂))) =
        A.ρ (g₁ * g₀⁻¹) (z (idx2Retract N g₀ hcov (g₀ * g₂))) := rfl
    have hρ₂ : (Rep.res N.subtype A).ρ w₁ (z (idx2Retract N g₀ hcov g₂)) =
        A.ρ (g₀ * g₁) (z (idx2Retract N g₀ hcov g₂)) := rfl
    rw [hρ₁, hρ₂, map_add, map_add]
    have hc₁ : A.ρ (g₁ * g₀⁻¹) (z (idx2Retract N g₀ hcov (g₀ * g₂))) =
        A.ρ g₁ (A.ρ g₀⁻¹ (z (idx2Retract N g₀ hcov (g₀ * g₂)))) := by
      rw [A.ρ.map_mul, Module.End.mul_apply]
    have hc₂ : A.ρ g₀⁻¹ (A.ρ (g₀ * g₁) (z (idx2Retract N g₀ hcov g₂))) =
        A.ρ g₁ (z (idx2Retract N g₀ hcov g₂)) := by
      rw [← Module.End.mul_apply, ← A.ρ.map_mul, inv_mul_cancel_left]
    rw [hc₁, hc₂]
    abel

theorem idx2TraceFun_coboundary (N : Subgroup G) [N.Normal] (g₀ : G) (hg₀ : g₀ ∉ N)
    (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N) (A : Rep ℤ G)
    (z : N → A) (b : A) (hz : ∀ s : N, z s = A.ρ s.val b - b) (x : G) :
    idx2TraceFun N g₀ hcov A z x = A.ρ x (b + A.ρ g₀⁻¹ b) - (b + A.ρ g₀⁻¹ b) := by
  by_cases hx : x ∈ N
  · rw [idx2TraceFun_of_mem N g₀ hg₀ hcov A z hx, hz, hz, map_sub]
    have hc : A.ρ g₀⁻¹ (A.ρ (g₀ * x * g₀⁻¹) b) = A.ρ x (A.ρ g₀⁻¹ b) := by
      rw [← Module.End.mul_apply, ← A.ρ.map_mul, ← Module.End.mul_apply, ← A.ρ.map_mul]
      congr 1
      group
    rw [hc, map_add]
    abel
  · rw [idx2TraceFun_of_not_mem N g₀ hg₀ hcov A z hx, hz, hz, map_sub]
    have hc₁ : A.ρ (x * g₀⁻¹) b = A.ρ x (A.ρ g₀⁻¹ b) := by
      rw [A.ρ.map_mul, Module.End.mul_apply]
    have hc₂ : A.ρ g₀⁻¹ (A.ρ (g₀ * x) b) = A.ρ x b := by
      rw [← Module.End.mul_apply, ← A.ρ.map_mul, inv_mul_cancel_left]
    rw [hc₁, hc₂, map_add]
    abel

theorem idx2TraceFun_change_rep (N : Subgroup G) [N.Normal]
    (g₀ : G) (hg₀ : g₀ ∉ N) (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N)
    (g₁ : G) (hg₁ : g₁ ∉ N) (hcov₁ : ∀ x : G, x ∈ N ∨ x * g₁⁻¹ ∈ N)
    (A : Rep ℤ G) (z : cocycles₁ (Rep.res N.subtype A)) :
    ∃ c₀ : A, ∀ x : G,
      idx2TraceFun N g₁ hcov₁ A z x - idx2TraceFun N g₀ hcov A z x = A.ρ x c₀ - c₀ := by
  have hs₀_mem : g₀ * g₁⁻¹ ∈ N :=
    idx2_mul_mem_of_not_mem N g₀ hg₀ hcov fun h ↦ hg₁ (N.inv_mem_iff.mp h)
  let s₀ : N := ⟨g₀ * g₁⁻¹, hs₀_mem⟩
  have hzcoc := (mem_cocycles₁_iff z).mp z.prop
  have hz_inv : z s₀⁻¹ = - A.ρ s₀⁻¹.val (z s₀) := by
    have h1 := hzcoc s₀⁻¹ s₀
    rw [inv_mul_cancel, cocycles₁_map_one] at h1
    have hρ : (Rep.res N.subtype A).ρ s₀⁻¹ (z s₀) = A.ρ s₀⁻¹.val (z s₀) := rfl
    rw [hρ] at h1
    exact eq_neg_of_add_eq_zero_right h1.symm
  have hc_s₀ (a : A) : A.ρ g₁⁻¹ (A.ρ s₀⁻¹.val a) = A.ρ g₀⁻¹ a := by
    rw [← Module.End.mul_apply, ← A.ρ.map_mul]
    congr 1
    dsimp [s₀]
    group
  refine ⟨A.ρ g₀⁻¹ (z s₀), fun x ↦ ?_⟩
  by_cases hx : x ∈ N
  · rw [idx2TraceFun_of_mem N g₁ hg₁ hcov₁ A z hx,
      idx2TraceFun_of_mem N g₀ hg₀ hcov A z hx]
    let u₀ : N := ⟨g₀ * x * g₀⁻¹, Subgroup.Normal.conj_mem ‹_› x hx g₀⟩
    let u₁ : N := ⟨g₁ * x * g₁⁻¹, Subgroup.Normal.conj_mem ‹_› x hx g₁⟩
    have hu_eq : u₁ = s₀⁻¹ * u₀ * s₀ := by
      ext
      dsimp [u₁, u₀, s₀]
      group
    change (z ⟨x, hx⟩ + A.ρ g₁⁻¹ (z u₁)) - (z ⟨x, hx⟩ + A.ρ g₀⁻¹ (z u₀)) = _
    rw [hu_eq, hzcoc (s₀⁻¹ * u₀) s₀, hzcoc s₀⁻¹ u₀, hz_inv]
    have hρ_a : (Rep.res N.subtype A).ρ (s₀⁻¹ * u₀) (z s₀) =
        A.ρ (s₀⁻¹ * u₀).val (z s₀) := rfl
    have hρ_b : (Rep.res N.subtype A).ρ s₀⁻¹ (z u₀) = A.ρ s₀⁻¹.val (z u₀) := rfl
    rw [hρ_a, hρ_b, map_add, map_add, map_neg]
    have hc₁ : A.ρ g₁⁻¹ (A.ρ (s₀⁻¹ * u₀).val (z s₀)) = A.ρ x (A.ρ g₀⁻¹ (z s₀)) := by
      rw [← Module.End.mul_apply, ← A.ρ.map_mul, ← Module.End.mul_apply, ← A.ρ.map_mul]
      congr 1
      dsimp [s₀, u₀]
      group
    rw [hc₁, hc_s₀ (z u₀), hc_s₀ (z s₀)]
    abel
  · rw [idx2TraceFun_of_not_mem N g₁ hg₁ hcov₁ A z hx,
      idx2TraceFun_of_not_mem N g₀ hg₀ hcov A z hx]
    let v₀ : N := ⟨x * g₀⁻¹, (hcov x).resolve_left hx⟩
    let v₁ : N := ⟨x * g₁⁻¹, (hcov₁ x).resolve_left hx⟩
    let w₀ : N := ⟨g₀ * x, idx2_mul_mem_of_not_mem N g₀ hg₀ hcov hx⟩
    let w₁ : N := ⟨g₁ * x, idx2_mul_mem_of_not_mem N g₁ hg₁ hcov₁ hx⟩
    have hv_eq : v₁ = v₀ * s₀ := by
      ext
      dsimp [v₁, v₀, s₀]
      group
    have hw_eq : w₁ = s₀⁻¹ * w₀ := by
      ext
      dsimp [w₁, w₀, s₀]
      group
    change (z v₁ + A.ρ g₁⁻¹ (z w₁)) - (z v₀ + A.ρ g₀⁻¹ (z w₀)) = _
    rw [hv_eq, hw_eq, hzcoc v₀ s₀, hzcoc s₀⁻¹ w₀, hz_inv]
    have hρ_v : (Rep.res N.subtype A).ρ v₀ (z s₀) = A.ρ (x * g₀⁻¹) (z s₀) := rfl
    have hρ_w : (Rep.res N.subtype A).ρ s₀⁻¹ (z w₀) = A.ρ s₀⁻¹.val (z w₀) := rfl
    rw [hρ_v, hρ_w, map_add, map_neg]
    have hc₁ : A.ρ (x * g₀⁻¹) (z s₀) = A.ρ x (A.ρ g₀⁻¹ (z s₀)) := by
      rw [A.ρ.map_mul, Module.End.mul_apply]
    rw [hc₁, hc_s₀ (z w₀), hc_s₀ (z s₀)]
    abel

theorem idx2TraceFun_comp_res (N : Subgroup G) [N.Normal] (g₀ : G) (hg₀ : g₀ ∉ N)
    (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N) (A : Rep ℤ G)
    (Z : cocycles₁ A) (x : G) :
    idx2TraceFun N g₀ hcov A (mapCocycles₁ N.subtype (𝟙 (Rep.res N.subtype A)) Z) x =
      (2 : ℕ) • Z x - (A.ρ x (A.ρ g₀⁻¹ (Z g₀)) - A.ρ g₀⁻¹ (Z g₀)) := by
  have hZcoc := (mem_cocycles₁_iff Z).mp Z.prop
  have hZ_inv : Z g₀⁻¹ = - A.ρ g₀⁻¹ (Z g₀) := by
    have h1 := hZcoc g₀⁻¹ g₀
    rw [inv_mul_cancel, cocycles₁_map_one] at h1
    exact eq_neg_of_add_eq_zero_right h1.symm
  by_cases hx : x ∈ N
  · rw [idx2TraceFun_of_mem N g₀ hg₀ hcov A _ hx]
    change Z x + A.ρ g₀⁻¹ (Z (g₀ * x * g₀⁻¹)) = _
    rw [hZcoc (g₀ * x) g₀⁻¹, hZcoc g₀ x, hZ_inv, map_add, map_add, map_neg, map_neg]
    have hc₁ : A.ρ g₀⁻¹ (A.ρ (g₀ * x) (A.ρ g₀⁻¹ (Z g₀))) = A.ρ x (A.ρ g₀⁻¹ (Z g₀)) := by
      rw [← Module.End.mul_apply, ← A.ρ.map_mul, inv_mul_cancel_left]
    have hc₂ : A.ρ g₀⁻¹ (A.ρ g₀ (Z x)) = Z x := by
      rw [← Module.End.mul_apply, ← A.ρ.map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    rw [hc₁, hc₂, two_nsmul]
    abel
  · rw [idx2TraceFun_of_not_mem N g₀ hg₀ hcov A _ hx]
    change Z (x * g₀⁻¹) + A.ρ g₀⁻¹ (Z (g₀ * x)) = _
    rw [hZcoc x g₀⁻¹, hZcoc g₀ x, hZ_inv, map_neg, map_add]
    have hc : A.ρ g₀⁻¹ (A.ρ g₀ (Z x)) = Z x := by
      rw [← Module.End.mul_apply, ← A.ρ.map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    rw [hc, two_nsmul]
    abel

theorem idx2TraceFun_comp_twisted_res (N : Subgroup G) [N.Normal] (g₀ : G) (hg₀ : g₀ ∉ N)
    (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N) (A₁ A₂ : Rep ℤ G)
    (E : A₁ →+ A₂)
    (hE_mem : ∀ {s : G}, s ∈ N → ∀ a : A₁, E (A₁.ρ s a) = A₂.ρ s (E a))
    (hE_not : ∀ {x : G}, x ∉ N → ∀ a : A₁, E (A₁.ρ x a) = - A₂.ρ x (E a))
    (Z : cocycles₁ A₁) (x : G) :
    idx2TraceFun N g₀ hcov A₂ (fun s : N ↦ E (Z s.val)) x =
      A₂.ρ x (E (A₁.ρ g₀⁻¹ (Z g₀))) - E (A₁.ρ g₀⁻¹ (Z g₀)) := by
  have hZcoc := (mem_cocycles₁_iff Z).mp Z.prop
  have hZ_inv : Z g₀⁻¹ = - A₁.ρ g₀⁻¹ (Z g₀) := by
    have h1 := hZcoc g₀⁻¹ g₀
    rw [inv_mul_cancel, cocycles₁_map_one] at h1
    exact eq_neg_of_add_eq_zero_right h1.symm
  have hg₀_inv : g₀⁻¹ ∉ N := fun h ↦ hg₀ (N.inv_mem_iff.mp h)
  have hE_g₀_inv (a : A₁) : A₂.ρ g₀⁻¹ (E a) = - E (A₁.ρ g₀⁻¹ a) := by
    have h := hE_not hg₀_inv a
    rw [← neg_neg (A₂.ρ g₀⁻¹ (E a)), ← h]
  by_cases hx : x ∈ N
  · rw [idx2TraceFun_of_mem N g₀ hg₀ hcov A₂ _ hx]
    dsimp only
    rw [hE_g₀_inv, ← sub_eq_add_neg, ← map_sub]
    have hsub : Z x - A₁.ρ g₀⁻¹ (Z (g₀ * x * g₀⁻¹)) =
        A₁.ρ x (A₁.ρ g₀⁻¹ (Z g₀)) - A₁.ρ g₀⁻¹ (Z g₀) := by
      rw [hZcoc (g₀ * x) g₀⁻¹, hZcoc g₀ x, hZ_inv, map_add, map_add, map_neg, map_neg]
      have hc₁ : A₁.ρ g₀⁻¹ (A₁.ρ (g₀ * x) (A₁.ρ g₀⁻¹ (Z g₀))) =
          A₁.ρ x (A₁.ρ g₀⁻¹ (Z g₀)) := by
        rw [← Module.End.mul_apply, ← A₁.ρ.map_mul, inv_mul_cancel_left]
      have hc₂ : A₁.ρ g₀⁻¹ (A₁.ρ g₀ (Z x)) = Z x := by
        rw [← Module.End.mul_apply, ← A₁.ρ.map_mul, inv_mul_cancel, map_one,
          Module.End.one_apply]
      rw [hc₁, hc₂]
      abel
    rw [hsub, map_sub, hE_mem hx]
  · rw [idx2TraceFun_of_not_mem N g₀ hg₀ hcov A₂ _ hx]
    dsimp only
    rw [hE_g₀_inv, ← sub_eq_add_neg, ← map_sub]
    have hsub : Z (x * g₀⁻¹) - A₁.ρ g₀⁻¹ (Z (g₀ * x)) =
        - A₁.ρ x (A₁.ρ g₀⁻¹ (Z g₀)) - A₁.ρ g₀⁻¹ (Z g₀) := by
      rw [hZcoc x g₀⁻¹, hZcoc g₀ x, hZ_inv, map_neg, map_add]
      have hc : A₁.ρ g₀⁻¹ (A₁.ρ g₀ (Z x)) = Z x := by
        rw [← Module.End.mul_apply, ← A₁.ρ.map_mul, inv_mul_cancel, map_one,
          Module.End.one_apply]
      rw [hc]
      abel
    rw [hsub, map_sub, map_neg, hE_not hx, neg_neg]

def idx2TraceCocycle (N : Subgroup G) [N.Normal] (g₀ : G) (hg₀ : g₀ ∉ N)
    (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N) (A : Rep ℤ G) :
    cocycles₁ (Rep.res N.subtype A) →+ cocycles₁ A where
  toFun z := ⟨idx2TraceFun N g₀ hcov A z, idx2TraceFun_mem_cocycles₁ N g₀ hg₀ hcov A z⟩
  map_zero' := by
    ext x
    change (0 : A) + A.ρ g₀⁻¹ 0 = 0
    rw [map_zero, add_zero]
  map_add' z₁ z₂ := by
    ext x
    change (z₁ _ + z₂ _) + A.ρ g₀⁻¹ (z₁ _ + z₂ _) =
      (z₁ _ + A.ρ g₀⁻¹ (z₁ _)) + (z₂ _ + A.ρ g₀⁻¹ (z₂ _))
    rw [map_add]
    abel

theorem idx2TraceCocycle_class_eq (N : Subgroup G) [N.Normal] (g₀ : G) (hg₀ : g₀ ∉ N)
    (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N) (A : Rep ℤ G)
    {z₁ z₂ : cocycles₁ (Rep.res N.subtype A)}
    (h12 : H1π (Rep.res N.subtype A) z₁ = H1π (Rep.res N.subtype A) z₂) :
    H1π A (idx2TraceCocycle N g₀ hg₀ hcov A z₁) =
      H1π A (idx2TraceCocycle N g₀ hg₀ hcov A z₂) := by
  rw [H1π_eq_iff] at h12 ⊢
  obtain ⟨b, hb⟩ := h12
  refine ⟨b + A.ρ g₀⁻¹ b, funext fun x ↦ ?_⟩
  change A.ρ x (b + A.ρ g₀⁻¹ b) - (b + A.ρ g₀⁻¹ b) =
    idx2TraceFun N g₀ hcov A z₁ x - idx2TraceFun N g₀ hcov A z₂ x
  have hcb := idx2TraceFun_coboundary N g₀ hg₀ hcov A (fun s ↦ z₁ s - z₂ s) b
    (fun s ↦ (congrFun hb s).symm) x
  rw [← hcb]
  dsimp only [idx2TraceFun]
  rw [map_sub]
  simp only [sub_eq_add_neg, neg_add, add_assoc, add_left_comm]

section Coinduced

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- A representative of the inverse Shapiro map built from an equivariant retraction. -/
private def idx2CoinducedCocycle (S : OpenSubgroup G) (g₀ : G)
    (hcov : ∀ x : G, x ∈ S.toSubgroup ∨ x * g₀⁻¹ ∈ S.toSubgroup)
    (A : Rep ℤ G) (z : cocycles₁ (openSubgroupRestricted S A)) :
    cocycles₁ (openCoinduced S (openSubgroupRestricted S A)) := by
  let r := idx2Retract S.toSubgroup g₀ hcov
  let f (x : G) : openCoinduced S (openSubgroupRestricted S A) :=
    ⟨fun t ↦ z (r (t * x)) - z (r t), by
      intro s t
      change z (r ((s : G) * t * x)) - z (r ((s : G) * t)) =
        A.ρ (s : G) (z (r (t * x)) - z (r t))
      dsimp only [r]
      rw [mul_assoc, idx2Retract_left_mul S.toSubgroup g₀ hcov s (t * x),
        idx2Retract_left_mul S.toSubgroup g₀ hcov s t]
      rw [(mem_cocycles₁_iff z).mp z.prop s _, (mem_cocycles₁_iff z).mp z.prop s _]
      change A.ρ (s : G) (z (r (t * x))) + z s -
        (A.ρ (s : G) (z (r t)) + z s) = _
      rw [map_sub]
      abel⟩
  refine ⟨f, ?_⟩
  rw [mem_cocycles₁_iff]
  intro x y
  apply Subtype.ext
  funext t
  change z (r (t * (x * y))) - z (r t) =
      (z (r ((t * x) * y)) - z (r (t * x))) + (z (r (t * x)) - z (r t))
  rw [mul_assoc]
  abel

omit [IsTopologicalGroup G] in
private theorem idx2CoinducedCocycle_eval (S : OpenSubgroup G) (g₀ : G)
    (hcov : ∀ x : G, x ∈ S.toSubgroup ∨ x * g₀⁻¹ ∈ S.toSubgroup)
    (A : Rep ℤ G) (z : cocycles₁ (openSubgroupRestricted S A)) (x t : G) :
    (idx2CoinducedCocycle S g₀ hcov A z x).val t =
      z (idx2Retract S.toSubgroup g₀ hcov (t*x)) - z (idx2Retract S.toSubgroup g₀ hcov t) := rfl

private theorem idx2CoinducedCocycle_lc [CompactSpace G] (S : OpenSubgroup G) (g₀ : G)
    (hcov : ∀ x : G, x ∈ S.toSubgroup ∨ x * g₀⁻¹ ∈ S.toSubgroup)
    (A : Rep ℤ G) (z : cocycles₁ (openSubgroupRestricted S A))
    (hz : IsLocallyConstant (z : S → A)) :
    IsLocallyConstant (idx2CoinducedCocycle S g₀ hcov A z :
      G → openCoinduced S (openSubgroupRestricted S A)) := by
  let : Finite (G ⧸ S.toSubgroup) := S.toSubgroup.quotient_finite_of_isOpen S.isOpen
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have he (q : G ⧸ S.toSubgroup) : IsLocallyConstant (fun x : G =>
      z (idx2Retract S.toSubgroup g₀ hcov (rightCosetSection S q * x))) :=
    hz.comp_continuous ((continuous_idx2Retract S.toSubgroup S.isOpen g₀ hcov).comp
      (continuous_const.mul continuous_id))
  have hq : ∀ᶠ x in 𝓝 g, ∀ q : G ⧸ S.toSubgroup,
      z (idx2Retract S.toSubgroup g₀ hcov (rightCosetSection S q*x)) =
        z (idx2Retract S.toSubgroup g₀ hcov (rightCosetSection S q*g)) :=
    Filter.eventually_all.mpr fun q ↦ (he q).eventually_eq g
  filter_upwards [hq] with x hx
  apply openCoinduced_eval_injective S (openSubgroupRestricted S A)
  funext q
  change (idx2CoinducedCocycle S g₀ hcov A z x).val (rightCosetSection S q) =
    (idx2CoinducedCocycle S g₀ hcov A z g).val (rightCosetSection S q)
  rw [idx2CoinducedCocycle_eval, idx2CoinducedCocycle_eval,hx q]

private theorem idx2Coinduced_trace [CompactSpace G] (S : OpenSubgroup G) (g₀ : G)
    (hg₀ : g₀ ∉ S.toSubgroup)
    (hcov : ∀ x : G, x ∈ S.toSubgroup ∨ x * g₀⁻¹ ∈ S.toSubgroup)
    (A : Rep ℤ G) (z : cocycles₁ (openSubgroupRestricted S A)) (x : G) :
    (openCoinducedTrace S A).hom (idx2CoinducedCocycle S g₀ hcov A z x) =
      idx2TraceFun S.toSubgroup g₀ hcov A z x := by
  letI := Fintype.ofFinite (G ⧸ S.toSubgroup)
  let q₁ := rightCosetProjection S 1
  let q₂ := rightCosetProjection S g₀
  have hne : q₂ ≠ q₁ := by
    intro h
    apply hg₀
    simpa [q₁,q₂] using (rightCosetProjection_eq_iff S g₀ 1).mp h
  have hu : (Finset.univ : Finset (G ⧸ S.toSubgroup)) = {q₁,q₂} := by
    ext q
    obtain ⟨t,rfl⟩ := rightCosetProjection_surjective S q
    rcases hcov t with ht | ht
    · have hq : rightCosetProjection S t = q₁ :=
        (rightCosetProjection_eq_iff S t 1).mpr (by simpa using ht)
      simp [hq]
    · have hq : rightCosetProjection S t = q₂ :=
        (rightCosetProjection_eq_iff S t g₀).mpr ht
      simp [hq]
  let w := idx2CoinducedCocycle S g₀ hcov A z x
  change (∑ q : G ⧸ S.toSubgroup,
      openCoinducedTraceTerm S A w (rightCosetSection S q)) = _
  rw [hu, Finset.sum_insert (by simpa using hne.symm), Finset.sum_singleton]
  change openCoinducedTraceTerm S A w (rightCosetSection S (rightCosetProjection S 1)) +
    openCoinducedTraceTerm S A w (rightCosetSection S (rightCosetProjection S g₀)) = _
  rw [← openCoinducedTraceTerm_decompose S A w 1,
    ← openCoinducedTraceTerm_decompose S A w g₀]
  have hr₁ : idx2Retract S.toSubgroup g₀ hcov 1 = 1 :=
    idx2Retract_of_mem _ _ _ S.toSubgroup.one_mem
  have hr₂ : idx2Retract S.toSubgroup g₀ hcov g₀ = 1 := by
    rw [idx2Retract_of_not_mem _ _ _ hg₀]
    apply Subtype.ext
    simp
  dsimp only [openCoinducedTraceTerm, w]
  rw [idx2CoinducedCocycle_eval, idx2CoinducedCocycle_eval, hr₁, hr₂, cocycles₁_map_one]
  simp only [inv_one, map_one, Module.End.one_apply, one_mul, sub_zero]
  rfl

/-- On native cohomology, the index-two cocycle formula represents the
canonical corestriction, using the inverse Shapiro image and the trace. -/
private theorem idx2_corestriction_cocycle_of_lc [CompactSpace G] [LocallyCompactSpace G]
    (S : OpenSubgroup G) [S.toSubgroup.Normal] (g₀ : G) (hg₀ : g₀ ∉ S.toSubgroup)
    (hcov : ∀ x : G, x ∈ S.toSubgroup ∨ x * g₀⁻¹ ∈ S.toSubgroup)
    (A : Rep ℤ G) (hA : ∀ a : A, IsLocallyConstant (fun g : G ↦ A.ρ g a))
    (y : nativeH1 (openSubgroupRestricted S A))
    (z : cocycles₁ (openSubgroupRestricted S A)) (hzlc : IsLocallyConstant (z : S → A))
    (hz : H1π (openSubgroupRestricted S A) z =
      (discreteH1Comparison _ (restricted_orbit_locallyConstant A S.toSubgroup hA) y).val) :
    (discreteH1Comparison A hA (continuousCorestriction S A 1 y)).val =
      H1π A (idx2TraceCocycle S.toSubgroup g₀ hg₀ hcov A z) := by
  let B := openSubgroupRestricted S A
  let C := openCoinduced S B
  let hB := restricted_orbit_locallyConstant A S.toSubgroup hA
  let hC := openCoinduced_orbit_locallyConstant S B hB
  let w := idx2CoinducedCocycle S g₀ hcov A z
  let yw : nativeH1 C := (discreteH1Comparison C hC).symm
    ⟨H1π C w, w, idx2CoinducedCocycle_lc S g₀ hcov A z hzlc, rfl⟩
  have hyw : (discreteH1Comparison C hC yw).val = H1π C w := by
    simp only [yw, LinearEquiv.apply_symm_apply]
  have hr₁ : idx2Retract S.toSubgroup g₀ hcov 1 = 1 :=
    idx2Retract_of_mem _ _ _ S.toSubgroup.one_mem
  have hSh : continuousShapiroEquiv S B 1 yw = y := by
    apply (discreteH1Comparison B hB).injective
    apply Subtype.ext
    change (discreteH1Comparison B hB
      (_root_.ContinuousCohomology.map (openSubgroupInclusion S)
        (discreteTopHom (openCoinducedEvaluation S B)) 1 yw)).val = _
    rw [discreteH1Comparison_map (openSubgroupInclusion S) (openCoinducedEvaluation S B) hC hB yw, ← hz]
    change groupCohomology.map (openSubgroupInclusion S : S →* G)
      (openCoinducedEvaluation S B) 1 ((discreteH1Comparison C hC yw).val) = H1π B z
    rw [hyw, H1π_comp_map_apply]
    congr 1
    ext t
    change (w (t : G)).val 1 = z t
    dsimp only [w]
    rw [idx2CoinducedCocycle_eval, one_mul,hr₁,idx2Retract_of_mem _ _ _ t.prop,
      cocycles₁_map_one,sub_zero]
    rfl
  have hi : (continuousShapiroEquiv S B 1).symm y = yw :=
    (continuousShapiroEquiv S B 1).symm_apply_eq.mpr hSh.symm
  change (discreteH1Comparison A hA
    ((continuousCoinducedTraceMap S A 1) ((continuousShapiroEquiv S B 1).symm y))).val = _
  rw [hi]
  change (discreteH1Comparison A hA (nativeCoeffMap (openCoinducedTrace S A) yw)).val = _
  rw [discreteH1Comparison_natural (openCoinducedTrace S A) hC hA yw]
  change groupCohomology.map (MonoidHom.id G) (openCoinducedTrace S A) 1
    (discreteH1Comparison C hC yw).val = _
  rw [hyw,H1π_comp_map_apply]
  congr 1
  ext x
  exact idx2Coinduced_trace S g₀ hg₀ hcov A z x



end Coinduced

/-- Degree-one corestriction, with the inclusion specified as an open subgroup. -/
abbrev nativeCorestrictionH1 [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [LocallyCompactSpace G]
    (N : Subgroup G) (hN_open : IsOpen (N : Set G)) (A : Rep ℤ G) :
    nativeH1 (Rep.res N.subtype A) →+ nativeH1 A :=
  (continuousCorestriction (⟨N, hN_open⟩ : OpenSubgroup G) A 1).toAddMonoidHom

theorem nativeCorestrictionH1_idx2_cocycle [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [LocallyCompactSpace G]
    (N : Subgroup G) [N.Normal] (hN_open : IsOpen (N : Set G))
    (g₀ : G) (hg₀ : g₀ ∉ N) (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N)
    (A : Rep ℤ G) (hA : ∀ a : A, IsLocallyConstant (fun g : G ↦ A.ρ g a))
    (y : nativeH1 (Rep.res N.subtype A))
    (z : cocycles₁ (Rep.res N.subtype A))
    (hz : H1π (Rep.res N.subtype A) z =
      (discreteH1Comparison _ (restricted_orbit_locallyConstant A N hA) y).val) :
    (discreteH1Comparison A hA (nativeCorestrictionH1 N hN_open A y)).val =
      H1π A (idx2TraceCocycle N g₀ hg₀ hcov A z) := by
  let hAN := restricted_orbit_locallyConstant A N hA
  obtain ⟨z', hzlc, hz'⟩ := (mem_continuousClasses_iff _ _).mp
    (discreteH1Comparison _ hAN y).prop
  calc
    _ = H1π A (idx2TraceCocycle N g₀ hg₀ hcov A z') :=
      idx2_corestriction_cocycle_of_lc (⟨N, hN_open⟩ : OpenSubgroup G)
        g₀ hg₀ hcov A hA y z' hzlc hz'
    _ = _ := idx2TraceCocycle_class_eq N g₀ hg₀ hcov A (hz'.trans hz.symm)

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
