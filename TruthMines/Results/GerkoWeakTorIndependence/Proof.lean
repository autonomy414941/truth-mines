module

public import TruthMines.Results.GerkoWeakTorIndependence.NativeGrid
public import TruthMines.Results.GerkoWeakTorIndependence.PairTor
public import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public noncomputable section

namespace TruthMines.Results.GerkoWeakTorIndependence

open TruthMines.Core.RingTheory.PeriodicResolution

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

theorem V_zero_nonzero : ¬ IsZero (V.homology 0) := by
  intro h
  have he : V.ExactAt 0 := (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 h
  rw [HomologicalComplex.exactAt_iff' _ 1 0 0 (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at he
  change ∀ v : V.X 0, V.d 0 0 v=0 → ∃ w : V.X 1, V.d (0+1) 0 w=v at he
  let v : V.X 0 := fromCoords 0 (fun _ => 1)
  obtain ⟨w,hw⟩ := he v (by
    rw [V.shape 0 0 (by simp)]
    rfl)
  apply grid_zero_class_nonzero
  refine ⟨coords 1 w,?_⟩
  rw [← native_grid_diff 0 w,hw]
  exact coords_from _ _

theorem weak_triple : weaklyTorIndependent R A B C :=
  ⟨P,Q,V_zero_nonzero,
    fun n => (HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (V_exact n)⟩

theorem finiteC : Module.Finite R C := by
  let f : R →ₗ[R] S :=
    { toFun := projection
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_surjective f (fun a => ⟨(a,0),rfl⟩)

theorem free_not_annihilated (M : ModuleCat R) [Nontrivial M]
    (r : R) (hr : r≠0) (ha : ∀ a : M, r • a=0) : ¬ Module.Free R M := by
  intro h
  let := h
  exact hr (eq_of_smul_eq_smul fun a : M => by rw [ha,zero_smul])

theorem principal_not_top (r : R) (hr : r*r=0) (hn : r≠0) :
    Ideal.span ({r} : Set R)≠⊤ := by
  intro ht
  have h1 : (1:R) ∈ Ideal.span ({r} : Set R) := by rw [ht]; simp
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton'.1 h1
  apply hn
  calc
    r = r*1 := by simp
    _ = r*(a*r) := by rw [ha]
    _ = a*(r*r) := by ring
    _ = 0 := by rw [hr,mul_zero]

theorem nonfreeQuot (r : R) (h : r*r=0) (hn : r≠0) :
    ¬ Module.Free R (quotientObj r) := by
  have : Nontrivial (R ⧸ Ideal.span ({r} : Set R)) :=
    Ideal.Quotient.nontrivial_iff.2 (principal_not_top r h hn)
  apply free_not_annihilated (quotientObj r) r hn
  intro a
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
  change Ideal.Quotient.mk (Ideal.span ({r}:Set R)) (r*b)=0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton'.2 ⟨b,mul_comm _ _⟩

theorem nonfreeC : ¬ Module.Free R C :=
  free_not_annihilated C z z_ne (fun a => by
    change (0:S)*a=0
    simp)

theorem counterexample_proof : Claim.counterexample := by
  refine ⟨R,inferInstance,inferInstance,inferInstance,max_cube,A,B,C,
    inferInstance,inferInstance,finiteC,nonfreeQuot x x_sq x_ne,
    nonfreeQuot y y_sq y_ne,nonfreeC,weak_triple,pair_tor_nonzero⟩

end TruthMines.Results.GerkoWeakTorIndependence
