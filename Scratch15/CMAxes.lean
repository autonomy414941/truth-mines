module

public import Scratch15.CMHalf

/-! Actual orthonormal axes with prescribed character Gram matrices. -/

public section
noncomputable section
set_option autoImplicit false
open Submodule
open scoped RealInnerProductSpace

namespace Projection.CM

variable {H V : Type*} [AddCommGroup H] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (A : Action H V) (p : Phase H)

theorem Action.orbit {x : V} (hx : x ∈ A.plane p) (g u : H) :
    p.s u • A.T g x - p.s g • A.T u x -
    (p.s u * p.c g - p.s g * p.c u) • x = 0 := by
  let d := p.s u • A.T g x - p.s g • A.T u x - (p.s u * p.c g - p.s g * p.c u) • x
  have aux (h : H) : ⟪d, A.T h x⟫ = 0 := by
    dsimp [d]
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, A.shift, A.shift, real_inner_comm (A.T h x) x,
      A.diagonal p hx, A.diagonal p hx, A.diagonal p hx, p.c_sub, p.c_sub]
    ring
  apply (inner_self_eq_zero (𝕜 := ℝ) (x := d)).mp
  have hz := aux 0
  rw [A.zero] at hz
  conv_lhs => arg 3; unfold d
  rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, aux, aux, hz]
  ring

theorem Action.two {x y : V} (hx : x ∈ A.plane p) {u : H} (hu : p.s u ≠ 0)
    (hy : ⟪x,y⟫ = 0) (hy' : ⟪A.T u x,y⟫ = 0) (a b : H) :
    ⟪A.T a x,A.T b y⟫ = 0 := by
  have h := congrArg (fun z => ⟪z,y⟫) (A.orbit p hx (a-b) u)
  simp only [inner_sub_left, real_inner_smul_left, hy, hy', inner_zero_left, mul_zero,
    sub_zero] at h
  rw [A.shift]
  exact (mul_eq_zero.mp h).resolve_left hu

variable [FiniteDimensional ℝ V]

theorem new_unit (S D : Submodule ℝ V) (h : Module.finrank ℝ D < Module.finrank ℝ S) :
    ∃ x ∈ S, x ∈ Dᗮ ∧ ‖x‖ = 1 := by
  have hi : S ⊓ Dᗮ ≠ ⊥ := by
    intro he
    have h1 := D.finrank_add_finrank_orthogonal
    have h2 := finrank_sup_add_finrank_inf_eq S Dᗮ
    have h3 := finrank_le (S ⊔ Dᗮ)
    have h4 : Module.finrank ℝ (S ⊓ Dᗮ : Submodule ℝ V) = 0 := finrank_eq_zero.mpr he
    omega
  obtain ⟨w, hw, hw'⟩ := exists_mem_ne_zero_of_ne_bot hi
  exact ⟨‖w‖⁻¹ • w, S.smul_mem _ hw.1, Dᗮ.smul_mem _ hw.2, norm_smul_inv_norm (𝕜 := ℝ) hw'⟩

theorem character_axes {S : Submodule ℝ V} (hs : S ≤ A.plane p) {u : H}
    (hu : p.s u ≠ 0) (b : ℕ) (hb : 2*b ≤ Module.finrank ℝ S) :
    ∃ v : Fin b → V, (∀ i, v i ∈ S) ∧
      ∀ (i j : Fin b) (g h : H),
        ⟪A.T g (v i), A.T h (v j)⟫ = if i = j then p.c (g-h) else 0 := by
  induction b with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ b ih =>
    obtain ⟨w, hw, hg⟩ := ih (by omega)
    let D := span ℝ (Set.range w)
    let Z := D ⊔ D.map (A.T u)
    have hz : Module.finrank ℝ Z < Module.finrank ℝ S := by
      have h1 : Module.finrank ℝ D ≤ Fintype.card (Fin b) := finrank_range_le_card w
      rw [Fintype.card_fin] at h1
      have h2 := finrank_map_le (A.T u) D
      have h3 := finrank_sup_add_finrank_inf_eq D (D.map (A.T u))
      unfold Z
      omega
    obtain ⟨x,hx,hz',hn⟩ := new_unit S Z hz
    have ort (i : Fin b) (g h : H) : ⟪A.T g (w i), A.T h x⟫ = 0 := by
      have hi : w i ∈ D := subset_span (Set.mem_range_self i)
      have hc := (mem_orthogonal Z x).mp hz'
      exact A.two p (hs (hw i)) hu (hc _ (mem_sup_left hi))
        (hc _ (mem_sup_right (mem_map.mpr ⟨_,hi,rfl⟩))) g h
    refine ⟨Fin.cons x w, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hx
      | succ i => simpa using hw i
    · intro i j g h
      cases i using Fin.cases <;> cases j using Fin.cases
      · simp [A.shift, A.diagonal p (hs hx), hn]
      · rename_i j
        simpa [Ne.symm (Fin.succ_ne_zero j)] using (real_inner_comm _ _).trans (ort j h g)
      · simpa using ort _ g h
      · simpa using hg _ _ g h

end Projection.CM
