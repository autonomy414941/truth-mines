module

public import TruthMines.Results.FewDistances.ThreeDistance64.EligiblePairs
public import TruthMines.Results.FewDistances.ThreeDistance64.AffineLineCap
public import Mathlib.LinearAlgebra.AffineSpace.Basis

/-! # Five fixed foreign representatives allow at most six marks -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem affine_value_eq_of_basis_values (B : AffineBasis (Fin 4) ℝ E)
    (f g : E →ₗ[ℝ] ℝ) (b c : ℝ)
    (h : ∀ i,f (B i)+b=g (B i)+c) (x : E) :
    f x+b=g x+c := by
  have hEval (F : E →ₗ[ℝ] ℝ) (a : ℝ) :
      F x+a = ∑ i,B.coord i x*(F (B i)+a) := by
    have H : ∑ i,B.coord i x*F (B i)=F x := by
      simpa only [map_sum,map_smul,smul_eq_mul] using
        congrArg (fun z : E => F z) (B.linear_combination_coord_eq_self x)
    symm
    calc
      _ = (∑ i,B.coord i x*F (B i))+(∑ i,B.coord i x)*a := by
        simp only [mul_add,Finset.sum_add_distrib,Finset.sum_mul]
      _ = _ := by rw [H,B.sum_coord_apply_eq_one,one_mul]
  calc
    _ = ∑ i,B.coord i x*(f (B i)+b) := hEval f b
    _ = ∑ i,B.coord i x*(g (B i)+c) := Finset.sum_congr rfl (fun i _ => by rw [h i])
    _ = _ := (hEval g c).symm

theorem finrank_kernel_le_two_of_nonzero_witness (hdim : Module.finrank ℝ E=3)
    (f : E →ₗ[ℝ] ℝ) (z : E) (hz : f z ≠ 0) : Module.finrank ℝ f.ker ≤ 2 := by
  have hs : Function.Surjective f := by
    intro t
    refine ⟨(t/f z) • z,?_⟩
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hz]
  have hR : Module.finrank ℝ f.range=1 := by rw [LinearMap.range_eq_top.mpr hs]; simp
  have h := f.finrank_range_add_finrank_ker
  rw [hR,hdim] at h
  omega

/-- With the five foreign marks in general affine position, one fixed
relation leaves at most three eligible pairs. Each pair has at most two
assigned marks, without any shared six-point split across assignments. -/
theorem fixed_foreign_cap_of_independent_quads
    {S : Set E} (C : Finset E) (A : Fin 5 → E) (hdim : Module.finrank ℝ E=3)
    {r : ℝ} (hr : 0 < r) (hAs : ∀ i,A i∈S) (hCs : ∀ x∈C,x∈S)
    (hS : ∀ x∈S,∀ y∈S,‖x-y‖≤r)
    (hA : ∀ i j,i≠j → ‖A i-A j‖=r)
    (hcross : ∀ x∈C,∀ i,‖x-A i‖=r)
    (hC : ∀ x∈C,∀ y∈C,‖x-y‖<r) (hU : UltrametricMarks C)
    (hind : ∀ j : Fin 5, AffineIndependent ℝ (fun i : Fin 4 => A (j.succAbove i))) :
    C.card≤6 := by
  classical
  obtain ⟨w,hm,hv,hn⟩ := fixed_five_nonvanishing_affine_relation A hdim hind
  let P := eligibleFixedPairs w
  have hcP : P.card≤3 := eligibleFixedPairs_card_le_three w hm hn
  let piece (p : Fin 5 × Fin 5) : Finset E :=
    C.filter (fun x => ∃ f : E →ₗ[ℝ] ℝ, ∃ b : ℝ, f x+b=1 ∧
      ∀ i,f (A i)+b=if i=p.1 ∨ i=p.2 then 1 else 0)
  have hcover : C ⊆ P.biUnion piece := by
    intro x hx
    obtain ⟨p,hp,f,b,hFx,hF⟩ := exists_eligible_pair_for_sixth A x hdim hr hA (hcross x hx) w hm hv hn
    exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨hx,f,b,hFx,hF⟩⟩
  have hPiece (p : Fin 5 × Fin 5) (hp : p∈P) : (piece p).card≤2 := by
    by_cases hne : (piece p).Nonempty
    · obtain ⟨x₀,hx₀⟩ := hne
      obtain ⟨f,b,_,hF⟩ := (Finset.mem_filter.mp hx₀).2
      have hwP : 0<w p.1 ∧ w p.2<0 ∧ w p.1+w p.2=0 := (Finset.mem_filter.mp hp).2
      have hpNe : p.1≠p.2 := by
        intro e
        have hp' := hwP.1
        rw [e] at hp'
        linarith [hwP.2.1]
      have hFa : f (A p.1)+b=1 := by simpa using hF p.1
      have hFb : f (A p.2)+b=1 := by simpa using hF p.2
      have hother : ∀ i j : Fin 5,∃ k : Fin 5,k≠i ∧ k≠j := by decide
      obtain ⟨k,hk₁,hk₂⟩ := hother p.1 p.2
      have hFk : f (A k)+b=0 := by simpa [hk₁,hk₂] using hF k
      have hFz : f (A p.1-A k)≠0 := by rw [map_sub]; linarith
      let L := f.ker
      have hL : Module.finrank ℝ L≤2 := finrank_kernel_le_two_of_nonzero_witness hdim f _ hFz
      let Fours (i : Fin 4) := A (p.2.succAbove i)
      have hind' : AffineIndependent ℝ Fours := hind p.2
      let B : AffineBasis (Fin 4) ℝ E :=
        ⟨Fours,hind',hind'.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [hdim])⟩
      have hPsub : piece p ⊆ C := Finset.filter_subset _ _
      have hlevel (y : E) (hy : y∈piece p) : f y+b=1 := by
        obtain ⟨g,c,hGy,hG⟩ := (Finset.mem_filter.mp hy).2
        have he (i : Fin 4) : f (B i)+b=g (B i)+c := by
          change f (A (p.2.succAbove i))+b=g (A (p.2.succAbove i))+c
          rw [hF,hG]
        exact (affine_value_eq_of_basis_values B f g b c he y).trans hGy
      have hQ : A p.2-A p.1 ∈ L := by
        change f (A p.2-A p.1)=0
        rw [map_sub]
        linarith
      have hLine (y : E) (hy : y∈piece p) : y-A p.1 ∈ L := by
        change f (y-A p.1)=0
        rw [map_sub]
        linarith [hlevel y hy]
      have hAneq : A p.1≠A p.2 := by
        intro he
        have hd := hA p.1 p.2 hpNe
        rw [he,sub_self,norm_zero] at hd
        linarith
      exact affine_two_anchor_ultrametric_card_le_two L hL (piece p) (hAs p.1) (hAs p.2) hAneq
        (fun y hy => hCs y (hPsub hy)) hS (fun x hx y hy => hC x (hPsub hx) y (hPsub hy))
        (fun y hy => ⟨hcross y (hPsub hy) p.1,hcross y (hPsub hy) p.2⟩)
        hQ hLine (hU.restrict hPsub)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
  have hB : (P.biUnion piece).card≤P.card*2 := Finset.card_biUnion_le_card_mul _ _ _ hPiece
  have hC' := Finset.card_le_card hcover
  omega

end TruthMines.FewDistances.ThreeDistance64
