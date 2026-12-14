module

public import TruthMines.EFunctions.ScalarEquation
public import Mathlib.RingTheory.Algebraic.Integral

/-! # Rational coordinate series of functions defined over number fields -/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open Module Finset PowerSeries

variable {K : Type} [Field K]

def DFinite (f : PowerSeries K) : Prop :=
  ∃ (n : ℕ) (p : Polynomial K) (q : Fin n → Polynomial K), p ≠ 0 ∧
    p • derivative^[n] f = ∑ i, q i • derivative^[i.val] f

variable [CharZero K]

def project (φ : Dual ℚ K) (f : PowerSeries K) : Series := mk fun i => φ (coeff i f)

@[simp]
lemma coeff_project (φ : Dual ℚ K) (f : PowerSeries K) (i : ℕ) :
    coeff i (project φ f) = φ (coeff i f) := coeff_mk _ _

def projectSeries (φ : Dual ℚ K) : PowerSeries K →ₗ[ℚ] Series where
  toFun := project φ
  map_add' f g := by ext; simp
  map_smul' q f := by ext; simp

def projectFunctional (f : PowerSeries K) : Dual ℚ K →ₗ[ℚ] Series where
  toFun φ := project φ f
  map_add' φ ψ := by ext; simp
  map_smul' q φ := by ext; simp

lemma derivative_project (φ : Dual ℚ K) (f : PowerSeries K) :
    derivative (project φ f) = project φ (derivative f) := by
  ext n
  rw [coeff_derivative,coeff_project,coeff_project,coeff_derivative]
  simpa [nsmul_eq_mul,mul_comm] using (map_nsmul φ (n+1) (coeff (n+1) f)).symm

lemma project_rational (φ : Dual ℚ K) (f : PowerSeries K) (p : Poly) :
    project φ (p.map (algebraMap ℚ K) • f) = p • project φ f := by
  change project φ ((↑(p.map (algebraMap ℚ K)) : PowerSeries K) * f) =
    (p : Series) * project φ f
  ext n
  rw [coeff_project,coeff_mul,coeff_mul,map_sum]
  apply sum_congr rfl
  intro i _
  rw [Polynomial.coeff_coe,Polynomial.coeff_map,Polynomial.coeff_coe,coeff_project,
    ← Algebra.smul_def,map_smul,smul_eq_mul]

variable {W : Submodule Poly Series} {f : PowerSeries K}

lemma project_mul_mem (h : ∀ φ : Dual ℚ K, project φ f ∈ W)
    (φ : Dual ℚ K) (p : Polynomial K) : project φ (p • f) ∈ W := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_smul]
    exact (show projectSeries φ (p • f + q • f) ∈ W by
      rw [map_add]; exact W.add_mem hp hq)
  | monomial n a =>
    let ψ := φ.comp (LinearMap.mul ℚ K a)
    have he : project φ (PowerSeries.C a * f) = project ψ f := by
      ext k
      rw [coeff_project,coeff_C_mul,coeff_project]
      rfl
    have hc : project φ ((Polynomial.C a) • f) = project ψ f := by
      change project φ ((↑(Polynomial.C a) : PowerSeries K) * f) = _
      rwa [Polynomial.coe_C]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_comm, mul_smul,
      ← Polynomial.map_X (algebraMap ℚ K), ← Polynomial.map_pow,project_rational,hc]
    exact W.smul_mem _ (h ψ)

lemma all_project_mem [FiniteDimensional ℚ K]
    (h : ∀ j, project (Module.finBasis ℚ (Dual ℚ K) j) f ∈ W) :
    ∀ φ : Dual ℚ K, project φ f ∈ W := by
  intro φ
  let B := Module.finBasis ℚ (Dual ℚ K)
  change projectFunctional f φ ∈ W
  rw [← B.sum_repr φ, map_sum]
  apply W.sum_mem
  intro i _
  rw [map_smul]
  exact (W.restrictScalars ℚ).smul_mem _ (h i)

theorem DFinite.project_holonomic [FiniteDimensional ℚ K] (h : DFinite f)
    (φ : Dual ℚ K) : Holonomic (project φ f) := by
  obtain ⟨n,p,q,hp,he⟩ := h
  obtain ⟨g,hg,u,hu⟩ := Polynomial.exists_dvd_map_of_isAlgebraic (R := ℚ) hp
  let B := Module.finBasis ℚ (Dual ℚ K)
  let F (i : Fin n) := derivative^[i.val] f
  let S (i : Fin n × Fin (finrank ℚ (Dual ℚ K))) := project (B i.2) (F i.1)
  let W := Submodule.span Poly (Set.range S)
  have hw : Module.Finite Poly W := Module.Finite.span_of_finite _ (Set.finite_range S)
  have hm (i : Fin n) : ∀ ψ, project ψ (F i) ∈ W :=
    all_project_mem (fun j => Submodule.subset_span (Set.mem_range_self (f := S) (i,j)))
  have ht (ψ : Dual ℚ K) : project ψ (derivative^[n] f) ∈ rationalSpan W := by
    refine ⟨g,hg,?_⟩
    rw [← project_rational,hu,mul_comm, mul_smul,he,Finset.smul_sum]
    change projectSeries ψ _ ∈ W
    rw [map_sum]
    apply W.sum_mem
    intro i _
    rw [← mul_smul]
    exact project_mul_mem (hm i) ψ _
  apply holonomic_of_stable (W := W)
  · intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨i,j⟩,rfl⟩ := hy
      change derivative (project (B j) (derivative^[i.val] f)) ∈ _
      rw [derivative_project,← Function.iterate_succ_apply' (derivative (R := K))]
      by_cases hi : i.val.succ = n
      · rw [hi]; exact ht _
      exact le_rationalSpan (hm ⟨_,show i.val.succ < n by omega⟩ _)
    | zero => simp
    | add x y _ _ ih ih' => rw [map_add]; exact Submodule.add_mem _ ih ih'
    | smul p x hx ih =>
      rw [deriv_smul]
      exact Submodule.add_mem _ (le_rationalSpan (Submodule.smul_mem _ _ hx))
        (Submodule.smul_mem _ _ ih)
  · by_cases hn : n = 0
    · subst n
      have hz : p • f = 0 := by simpa using he
      change (p : PowerSeries K) * f = 0 at hz
      rw [(mul_eq_zero.mp hz).resolve_left (mt Polynomial.coe_eq_zero_iff.mp hp)]
      change projectSeries φ 0 ∈ W
      rw [map_zero]; exact W.zero_mem
    · exact hm ⟨0,by omega⟩ φ

end TruthMines.EFunctions
