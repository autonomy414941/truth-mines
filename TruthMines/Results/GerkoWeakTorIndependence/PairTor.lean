module

public import TruthMines.Results.GerkoWeakTorIndependence.Resolution

@[expose] public noncomputable section

namespace TruthMines.Results.GerkoWeakTorIndependence

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open HomologicalComplex
open scoped TensorProduct

abbrev TB := (tensoringLeft (ModuleCat R)).obj B
abbrev K := (TB.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
abbrev RB := (ρ_ B)

def zB : B := Ideal.Quotient.mk (Ideal.span ({y} : Set R)) z

theorem x_act_zB : x • zB = 0 := by
  change Ideal.Quotient.mk (Ideal.span ({y} : Set R)) (x*z)=0
  rw [z_ann_relation,Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton'.2 ⟨z,mul_comm _ _⟩

theorem zB_not_range_x (b : B) : x • b ≠ zB := by
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective b
  intro h
  change Ideal.Quotient.mk (Ideal.span ({y} : Set R)) (x*r) =
    Ideal.Quotient.mk (Ideal.span ({y} : Set R)) z at h
  have hm : x*r-z ∈ Ideal.span ({y} : Set R) :=
    Ideal.Quotient.eq.1 h
  obtain ⟨t,ht⟩ := Ideal.mem_span_singleton'.1 hm
  rw [mul_comm t y,mkR_surj t,mkR_surj r,y_mul,x_mul] at ht
  have hh := congrArg (fun q : R => q.snd.fst) ht
  change (0:F)=0-1 at hh
  norm_num at hh

theorem pair_d_unitor (n : ℕ) :
    K.d (n+1) n ≫ RB.hom = RB.hom ≫ mulActionHom B x := by
  change TB.map ((perComplex x x_sq).d (n+1) n) ≫ RB.hom = _
  rw [perComplex_d]
  ext1
  apply TensorProduct.ext'
  intro b r
  change RB.hom (b ⊗ₜ[R] (x * (show R from r))) = x • RB.hom (b ⊗ₜ[R] r)
  calc
    _ = (x*(show R from r)) • b := ModuleCat.MonoidalCategory.rightUnitor_hom_apply b _
    _ = x • ((show R from r) • b) := mul_smul _ _ _
    _ = _ := congrArg (fun a : B => x • a)
      (ModuleCat.MonoidalCategory.rightUnitor_hom_apply b (show R from r)).symm

set_option backward.isDefEq.respectTransparency false in
theorem pair_not_exact (n : ℕ) : ¬ K.ExactAt (n+1) := by
  intro he
  rw [HomologicalComplex.exactAt_iff' _ (n+1+1) (n+1) n (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff] at he
  change ∀ v : (B ⊗ unitR), K.d (n+1) n v = 0 →
    ∃ w : (B ⊗ unitR), K.d (n+2) (n+1) w=v at he
  let v : B ⊗ unitR := RB.inv zB
  have hv : RB.hom v=zB := Iso.inv_hom_id_apply RB zB
  have hz : K.d (n+1) n v=0 := by
    apply (ModuleCat.mono_iff_injective RB.hom).1 inferInstance
    have e := congrArg (fun (f : K.X (n+1) ⟶ B) => f v) (pair_d_unitor n)
    change RB.hom (K.d (n+1) n v) = x • RB.hom v at e
    calc
      _ = x • RB.hom v := e
      _ = x • zB := congrArg (fun a : B => x • a) hv
      _ = 0 := x_act_zB
      _ = RB.hom 0 := (map_zero RB.hom.hom).symm
  obtain ⟨w,hw⟩ := he v hz
  have e := congrArg (fun (f : K.X (n+2) ⟶ B) => f w) (pair_d_unitor (n+1))
  change RB.hom (K.d (n+2) (n+1) w) = x • RB.hom w at e
  exact zB_not_range_x (RB.hom w) (e.symm.trans ((congrArg
    (fun a : B ⊗ unitR => RB.hom a) hw).trans hv))

theorem pair_tor_nonzero (n : ℕ) :
    ¬ IsZero (((CategoryTheory.Tor (ModuleCat R) (n+1)).obj B).obj A) := by
  intro h
  apply pair_not_exact n
  apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
  exact h.of_iso (P.isoLeftDerivedObj TB (n+1)).symm

end TruthMines.Results.GerkoWeakTorIndependence
