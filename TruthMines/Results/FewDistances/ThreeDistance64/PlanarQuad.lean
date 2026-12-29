module

public import TruthMines.Results.FewDistances.ThreeDistance64.PlanarExterior
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! # Coplanar source quadruples are excluded by the exterior size cap -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open TruthMines.FewDistances.LargeRatio.SWSixGeometry
  (equilateral_four_has_bisecting_diagonals)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Four coplanar equilateral marks have bisecting diagonals, also at
a non-unit scale and in an ambient space of higher dimension. -/
theorem balanced_diagonals_of_affine_dependent_equilateral_four
    (A : Fin 4 → E) {r : ℝ} (hr : 0 < r) (hdep : ¬AffineIndependent ℝ A)
    (heq : ∀ i j, i≠j → ‖A i-A j‖=r) :
    ∃ i j k l : Fin 4, i≠j ∧ k≠l ∧ i≠k ∧ i≠l ∧ j≠k ∧ j≠l ∧
      A i+A j=A k+A l := by
  let L := vectorSpan ℝ (Set.range A)
  have hL : Module.finrank ℝ L ≤ 2 :=
    (finrank_vectorSpan_le_iff_not_affineIndependent ℝ A (n := 2) (by norm_num)).2 hdep
  have hm (i : Fin 4) : A i-A 0 ∈ L := by
    change (A i -ᵥ A 0 : E) ∈ vectorSpan ℝ (Set.range A)
    rw [vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_range_self (0 : Fin 4))]
    exact Submodule.subset_span ⟨A i,Set.mem_range_self i,rfl⟩
  let B (i : Fin 4) : L :=
    ⟨(r⁻¹ : ℝ) • (A i-A 0),L.smul_mem (r⁻¹ : ℝ) (hm i)⟩
  have hB (i j : Fin 4) (hij : i≠j) : ‖B i-B j‖=1 := by
    change ‖(r⁻¹ : ℝ) • (A i-A 0)-(r⁻¹ : ℝ) • (A j-A 0)‖=1
    rw [← smul_sub,show (A i-A 0)-(A j-A 0)=A i-A j by abel,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le), heq i j hij,
      inv_mul_cancel₀ hr.ne']
  obtain ⟨i,j,k,l,hij,hkl,hik,hil,hjk,hjl,he⟩ :=
    equilateral_four_has_bisecting_diagonals hL B hB
  have he' := congrArg (fun z : L => r • (z:E)) he
  change r • ((r⁻¹ : ℝ) • (A i-A 0)+(r⁻¹ : ℝ) • (A j-A 0)) =
    r • ((r⁻¹ : ℝ) • (A k-A 0)+(r⁻¹ : ℝ) • (A l-A 0)) at he'
  simp only [smul_add,smul_smul,mul_inv_cancel₀ hr.ne',one_smul] at he'
  refine ⟨i,j,k,l,hij,hkl,hik,hil,hjk,hjl,?_⟩
  calc
    _ = (A i-A 0)+(A j-A 0)+(A 0+A 0) := by abel
    _ = (A k-A 0)+(A l-A 0)+(A 0+A 0) := congrArg (fun z => z+(A 0+A 0)) he'
    _ = _ := by abel

/-- The two side directions of an equilateral triangle span a genuine
two-dimensional plane. -/
theorem finrank_span_of_equilateral_triangle {a b c : E} {r : ℝ} (hr : 0 < r)
    (hab : ‖b-a‖=r) (hac : ‖c-a‖=r) (hbc : ‖c-b‖=r) :
    Module.finrank ℝ (Submodule.span ℝ ({b-a,c-a} : Set E)) = 2 := by
  have hba : b-a ≠ 0 := norm_pos_iff.mp (hab.symm ▸ hr)
  have hca : c≠a := sub_ne_zero.mp (norm_pos_iff.mp (hac.symm ▸ hr))
  have hcb : c≠b := sub_ne_zero.mp (norm_pos_iff.mp (hbc.symm ▸ hr))
  have hli : LinearIndependent ℝ ![b-a,c-a] := (LinearIndependent.pair_iff' hba).2 (by
    intro t he
    apply (not_collinear_of_ultrametric (sub_ne_zero.mp hba) hca hcb
      (by simp [hab,hac,hbc]) (by simp [hab,hac,hbc]) (by simp [hab,hac,hbc]) t)
    rw [he]
    abel)
  have he : Set.range ![b-a,c-a] = ({b-a,c-a} : Set E) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      rintro (rfl | rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  rw [← he, finrank_span_eq_card hli]
  norm_num

/-- A coplanar equilateral source quadruple confines its equal-radius
exterior to a plane whenever the radius gap makes the support signs agree. -/
theorem affine_dependent_quad_exterior_card_le_levels_add_three
    (hdim : Module.finrank ℝ E ≤ 3) {S : Set E} (T : Finset E) (D : Finset ℝ)
    (A : Fin 4 → E) {r R : ℝ} (hr : 0 < r)
    (hgap : r/2 < R) (ha : ∀ i,A i ∈ S) (hdep : ¬AffineIndependent ℝ A)
    (heq : ∀ i j, i≠j → ‖A i-A j‖=r)
    (hTS : ∀ x ∈ T, x ∈ S)
    (hd : ∀ p ∈ S, ∀ q ∈ S, ‖p-q‖ ≤ R)
    (hxt : ∀ x ∈ T, ∀ i, ‖x-A i‖=R)
    (hTdiam : ∀ x ∈ T, ∀ y ∈ T, ‖x-y‖ < 2*R-r)
    (hD : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ‖x-y‖ ∈ D) (hU : UltrametricMarks T) :
    T.card ≤ D.card+3 := by
  obtain ⟨i,j,k,l,hij,hkl,hik,hil,hjk,hjl,hB⟩ :=
    balanced_diagonals_of_affine_dependent_equilateral_four A hr hdep heq
  let a := A i
  let u := A k-A i
  let v := A l-A i
  let m := (1/2 : ℝ) • (A i+A j)
  have haku : a+u = A k := by dsimp [a,u]; abel
  have halv : a+v = A l := by dsimp [a,v]; abel
  have haj : a+u+v = A j := by
    change A i+(A k-A i)+(A l-A i)=A j
    have he := congrArg (fun z : E => z-A i) hB.symm
    calc
      _ = (A k+A l)-A i := by abel
      _ = (A i+A j)-A i := he
      _ = _ := by abel
  have hL : Module.finrank ℝ (Submodule.span ℝ ({u,v} : Set E))=2 :=
    finrank_span_of_equilateral_triangle hr (heq k i hik.symm) (heq l i hil.symm) (heq l k hkl.symm)
  have hrad (p q : E) (hpq : ‖p-q‖=r) :
      ‖p-(1/2 : ℝ) • (p+q)‖ ≤ r/2 := by
    rw [show p-(1/2 : ℝ) • (p+q) = (1/2 : ℝ) • (p-q) by module,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num),hpq]
    linarith
  have hm' : m = (1/2 : ℝ) • (A k+A l) := congrArg (fun z : E => (1/2 : ℝ) • z) hB
  refine parallelogram_exterior_card_le_levels_add_three hdim T D (m := m)
    (a := a) (u := u) (v := v) (R := R) (ρ := r/2) (by linarith only [hgap]) hL
    (ha i) (haku.symm ▸ ha k) (halv.symm ▸ ha l) (haj.symm ▸ ha j) hTS hd ?_ ?_
    (hrad _ _ (heq i j hij)) ?_ ?_ ?_ hD hU
  · intro x hx
    exact ⟨hxt x hx i,by rw [haku]; exact hxt x hx k,by rw [halv]; exact hxt x hx l,
      by rw [haj]; exact hxt x hx j⟩
  · intro x hx y hy
    linarith only [hTdiam x hx y hy]
  · rw [haku,hm']
    exact hrad _ _ (heq k l hkl)
  · rw [halv,hm',add_comm (A k)]
    exact hrad _ _ (heq l k hkl.symm)
  · rw [haj,show m=(1/2 : ℝ) • (A j+A i) by dsimp [m]; rw [add_comm]]
    exact hrad _ _ (heq j i hij.symm)

end TruthMines.FewDistances.ThreeDistance64
