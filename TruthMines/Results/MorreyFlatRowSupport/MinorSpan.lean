module

public import TruthMines.Results.MorreyFlatRowSupport.Epigraph
public import TruthMines.Results.MorreyFlatRowSupport.RowTransport
import Mathlib.Tactic.FunProp

/-! Every minor direction is a *positive* sum of legal atoms inside any
open row cylinder: shrinking first rows replaces arbitrary linear scaling,
and varying the second row in a short vertical segment produces a pure
determinant coordinate of either sign. -/
@[expose] public noncomputable section
namespace TruthMines.Results.MorreyFlatRowSupport
open Filter Topology

abbrev RowIndex (P K : Set Row) := {A : Mat₂ // A ∈ rowCylinder P K}
def minorVector {P K : Set Row} (b : Row) (A : RowIndex P K) : Row × ℝ :=
  (A.val 0-b,area (A.val 0-b) (A.val 1))

private def Generated {I V : Type*} [AddCommGroup V] [Module ℝ V]
    (v : I → V) (x : V) : Prop := ∃ a : I →₀ ℝ, (∀ i,0 ≤ a i) ∧ evalAtoms v a = x

private theorem generated_add {I V : Type*} [AddCommGroup V] [Module ℝ V]
    {v : I → V} {x y : V} (hx : Generated v x) (hy : Generated v y) :
    Generated v (x+y) := by
  obtain ⟨a,ha,he⟩ := hx
  obtain ⟨b,hb,hf⟩ := hy
  exact ⟨a+b,fun i => add_nonneg (ha i) (hb i), by simp [he,hf]⟩

private theorem small_step {U : Set Row} (ho : IsOpen U) {x : Row} (hx : x ∈ U)
    (v : Row) : ∃ t : ℝ, 0 < t ∧ x + t • v ∈ U := by
  have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
  have he : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ U :=
    hc.continuousAt (ho.mem_nhds (by simpa using hx))
  exact ((self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>] 0).and
    (he.filter_mono nhdsWithin_le_nhds)).exists

private theorem lift_row {P K : Set Row} (ho : IsOpen P) {b : Row} (hb : b ∈ P)
    {q : Row} (hq : q ∈ K) (v : Row) :
    Generated (minorVector (P:=P) (K:=K) b) (v,area v q) := by
  classical
  obtain ⟨t,ht,hmem⟩ := small_step ho hb v
  let x : RowIndex P K := ⟨rows (b+t • v) q,by exact ⟨hmem,hq⟩⟩
  refine ⟨Finsupp.single x t⁻¹,?_,?_⟩
  · intro y
    by_cases hxy : x = y
    · subst y; simpa using (inv_nonneg.mpr ht.le)
    · simp [Finsupp.single_eq_of_ne' hxy]
  · rw [evalAtoms_single]
    apply Prod.ext
    · change t⁻¹ • ((b+t • v)-b) = v
      rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ (ne_of_gt ht),one_smul]
    · change t⁻¹ * area ((b+t • v)-b) q = area v q
      simp [area,smul_eq_mul]
      field_simp
      ring

theorem minorVector_covers {P K : Set Row} (hP : IsOpen P) {b : Row} (hb : b ∈ P)
    (hK : IsOpen K) (hne : K.Nonempty) (y : Row × ℝ) :
    ∃ a : RowIndex P K →₀ ℝ, (∀ i,0 ≤ a i) ∧ evalAtoms (minorVector b) a = y := by
  obtain ⟨q,hq⟩ := hne
  obtain ⟨s,hs,hsq⟩ := small_step hK hq ![0,1]
  let u : Row := ![(y.2-area y.1 q)/s,0]
  have h₁ := lift_row hP hb hq y.1
  have h₂ := lift_row hP hb hsq u
  have h₃ := lift_row hP hb hq (-u)
  have h := generated_add h₁ (generated_add h₂ h₃)
  have eq : (y.1,area y.1 q) +
      ((u,area u (q+s • ![0,1])) + (-u,area (-u) q)) = y := by
    apply Prod.ext
    · simp
    · simp [area,u]
      field_simp
      ring
  exact eq ▸ h

end TruthMines.Results.MorreyFlatRowSupport
end
