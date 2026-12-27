module

public import TruthMines.Results.GerkoWeakTorIndependence.GridCycles
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.Bifunctor
public import Mathlib.Algebra.Homology.ComplexShapeSigns

@[expose] public noncomputable section

namespace TruthMines.Results.GerkoWeakTorIndependence

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open HomologicalComplex
open scoped TensorProduct BigOperators

abbrev PC := perComplex x x_sq
abbrev QC := perComplex y y_sq
abbrev W := HomologicalComplex.tensorObj PC QC
abbrev TC := (tensoringRight (ModuleCat R)).obj C
abbrev V := (TC.mapHomologicalComplex (ComplexShape.down ℕ)).obj W
abbrev Lr := (λ_ unitR)
abbrev Lc := (λ_ C)

def injR (n : ℕ) (p : Fin (n+1)) : unitR ⟶ W.X n :=
  Lr.inv ≫ HomologicalComplex.ιTensorObj PC QC
    p.val (n-p.val) n (by omega)

def projR (n : ℕ) (p : Fin (n+1)) : W.X n ⟶ unitR :=
  HomologicalComplex.mapBifunctorDesc (K₁ := PC) (K₂ := QC)
    (F := curriedTensor (ModuleCat R)) (c := ComplexShape.down ℕ)
    (fun i _ _ => if i=p.val then Lr.hom else 0)

@[reassoc (attr := simp)] theorem summand_proj (n : ℕ) (p : Fin (n+1)) (i j : ℕ)
    (h : i+j=n) :
    HomologicalComplex.ιTensorObj PC QC i j n h ≫ projR n p =
      if i=p.val then Lr.hom else 0 := by
  exact HomologicalComplex.ι_mapBifunctorDesc _ i j h

@[simp] theorem inj_proj (n : ℕ) (p q : Fin (n+1)) :
    injR n p ≫ projR n q = if p=q then 𝟙 unitR else 0 := by
  unfold injR
  let I := HomologicalComplex.ιTensorObj PC QC p.val (n-p.val) n (by omega)
  change (Lr.inv ≫ I) ≫ projR n q = _
  calc
    _ = Lr.inv ≫ (I ≫ projR n q) := Category.assoc _ _ _
    _ = Lr.inv ≫ (if p.val=q.val then Lr.hom else 0) := congrArg
      (fun f => Lr.inv ≫ f) (summand_proj n q p.val (n-p.val) (by omega))
    _ = _ := by
      by_cases h : p=q
      · subst q
        simp
      · have h' : p.val≠q.val := fun e => h (Fin.ext e)
        simp [h,h']

theorem injR_hom_ext (n : ℕ) {M : ModuleCat R} {f g : W.X n ⟶ M}
    (h : ∀ p, injR n p ≫ f = injR n p ≫ g) : f=g := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j hij
  change i+j=n at hij
  let p : Fin (n+1) := ⟨i,by omega⟩
  have hj : n-i=j := by omega
  subst j
  apply (cancel_epi Lr.inv).1
  change Lr.inv ≫ (HomologicalComplex.ιTensorObj PC QC i (n-i) n hij ≫ f) =
    Lr.inv ≫ (HomologicalComplex.ιTensorObj PC QC i (n-i) n hij ≫ g)
  calc
    _ = injR n p ≫ f := (Category.assoc _ _ _).symm
    _ = injR n p ≫ g := h p
    _ = _ := Category.assoc _ _ _

theorem sum_proj_inj (n : ℕ) :
    ∑ p : Fin (n+1), projR n p ≫ injR n p = 𝟙 (W.X n) := by
  apply injR_hom_ext
  intro p
  rw [Preadditive.comp_sum]
  simp only [← Category.assoc,inj_proj]
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [Ne.symm hq]
  · simp

def injC (n : ℕ) (p : Fin (n+1)) : C ⟶ V.X n :=
  Lc.inv ≫ TC.map (injR n p)

def projC (n : ℕ) (p : Fin (n+1)) : V.X n ⟶ C :=
  TC.map (projR n p) ≫ Lc.hom

@[simp] theorem injC_projC (n : ℕ) (p q : Fin (n+1)) :
    injC n p ≫ projC n q = if p=q then 𝟙 C else 0 := by
  change (Lc.inv ≫ TC.map (injR n p)) ≫ (TC.map (projR n q) ≫ Lc.hom) = _
  rw [Category.assoc, ← Functor.map_comp_assoc,inj_proj]
  split
  · change Lc.inv ≫ TC.map (𝟙 unitR) ≫ Lc.hom = 𝟙 C
    calc
      _ = Lc.inv ≫ (𝟙 (TC.obj unitR)) ≫ Lc.hom := congrArg
        (fun f : TC.obj unitR ⟶ TC.obj unitR => Lc.inv ≫ f ≫ Lc.hom) (TC.map_id unitR)
      _ = Lc.inv ≫ Lc.hom := congrArg (fun f => Lc.inv ≫ f) (Category.id_comp Lc.hom)
      _ = 𝟙 C := Lc.inv_hom_id
  · simp

theorem sum_projC_injC (n : ℕ) :
    ∑ p : Fin (n+1), projC n p ≫ injC n p = 𝟙 (V.X n) := by
  calc
    _ = ∑ p : Fin (n+1), TC.map (projR n p ≫ injR n p) := by
      apply Finset.sum_congr rfl
      intro p _
      change (TC.map (projR n p) ≫ Lc.hom) ≫ (Lc.inv ≫ TC.map (injR n p)) = _
      rw [Category.assoc,Iso.hom_inv_id_assoc,← Functor.map_comp]
    _ = 𝟙 (V.X n) := by
      rw [← Functor.map_sum,sum_proj_inj]
      exact TC.map_id _

def coords (n : ℕ) (v : V.X n) : Fin (n+1) → S :=
  fun p => projC n p v

def fromCoords (n : ℕ) (v : Fin (n+1) → S) : V.X n :=
  ∑ p, injC n p (v p)

theorem from_coords (n : ℕ) (v : V.X n) : fromCoords n (coords n v)=v := by
  have h := congrArg (fun (f : V.X n ⟶ V.X n) => f v) (sum_projC_injC n)
  simpa [fromCoords,coords] using h

@[simp] theorem coords_from (n : ℕ) (v : Fin (n+1) → S) :
    coords n (fromCoords n v)=v := by
  funext p
  simp only [coords,fromCoords,map_sum]
  have h (q : Fin (n+1)) : projC n p (injC n q (v q)) =
      if q=p then v q else 0 := by
    by_cases hq : q=p
    · subst q
      have hh := congrArg (fun (f : C ⟶ C) => f (v p)) (injC_projC n p p)
      rw [ite_eq_left rfl] at hh ⊢
      change projC n p (injC n p (v p)) = v p at hh
      exact hh
    · have hh := congrArg (fun (f : C ⟶ C) => f (v q)) (injC_projC n q p)
      rw [ite_eq_right hq] at hh ⊢
      change projC n p (injC n q (v q)) = 0 at hh
      exact hh
  simp only [h,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem coords_injective (n : ℕ) : Function.Injective (coords n) := by
  intro a b e
  rw [← from_coords n a,← from_coords n b,e]

theorem two_zero_R : (2:R)=0 := by
  ext <;> decide

theorem neg_mod_eq (M : ModuleCat R) (a : M) : -a=a := by
  apply neg_eq_iff_add_eq_zero.2
  change a+a=0
  rw [← two_smul R a,two_zero_R,zero_smul]

theorem neg_hom_eq {M N : ModuleCat R} (f : M ⟶ N) : -f=f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change -(f a)=f a
  exact neg_mod_eq N _

theorem sign_smul_eq {M N : ModuleCat R} (e : ℤˣ) (f : M ⟶ N) :
    e • f = f := by
  rcases Int.units_eq_one_or e with h | h
  · rw [h,one_smul]
  · rw [h]
    change (-1 : ℤ) • f = f
    simpa only [neg_one_zsmul] using neg_hom_eq f

theorem tensor_mul_left (r : R) :
    ((curriedTensor (ModuleCat R)).map (mulActionHom unitR r)).app unitR ≫ Lr.hom =
      Lr.hom ≫ mulActionHom unitR r := by
  ext1
  apply TensorProduct.ext'
  intro a b
  change Lr.hom ((r*(show R from a)) ⊗ₜ[R] b) = r * Lr.hom (a ⊗ₜ[R] b)
  calc
    _ = (r*(show R from a)) * b := ModuleCat.MonoidalCategory.leftUnitor_hom_apply _ _
    _ = r * (a*b) := mul_assoc _ _ _
    _ = _ := congrArg (fun z : R => r*z)
      (ModuleCat.MonoidalCategory.leftUnitor_hom_apply (show R from a) b).symm

theorem tensor_mul_right (r : R) :
    ((curriedTensor (ModuleCat R)).obj unitR).map (mulActionHom unitR r) ≫ Lr.hom =
      Lr.hom ≫ mulActionHom unitR r := by
  ext1
  apply TensorProduct.ext'
  intro a b
  change Lr.hom (a ⊗ₜ[R] (r*(show R from b))) = r * Lr.hom (a ⊗ₜ[R] b)
  calc
    _ = a*(r*b) := ModuleCat.MonoidalCategory.leftUnitor_hom_apply _ _
    _ = r*(a*b) := mul_left_comm _ _ _
    _ = _ := congrArg (fun z : R => r*z)
      (ModuleCat.MonoidalCategory.leftUnitor_hom_apply (show R from a) b).symm

theorem tensor_right_act (r : R) :
    TC.map (mulActionHom unitR r) ≫ Lc.hom =
      Lc.hom ≫ mulActionHom C r := by
  ext1
  apply TensorProduct.ext'
  intro a b
  change Lc.hom ((r*(show R from a)) ⊗ₜ[R] b) = r • Lc.hom (a ⊗ₜ[R] b)
  calc
    _ = (r*(show R from a)) • b := ModuleCat.MonoidalCategory.leftUnitor_hom_apply _ _
    _ = r • ((show R from a) • b) := mul_smul _ _ _
    _ = _ := congrArg (fun z : C => r • z)
      (ModuleCat.MonoidalCategory.leftUnitor_hom_apply (show R from a) b).symm

/-- The differential in each coordinate of the native tensor totalization.
The sign reduction here uses the actual characteristic two of R. -/
theorem d_projR (n : ℕ) (p : Fin (n+1)) :
    W.d (n+1) n ≫ projR n p =
      projR (n+1) p.succ ≫ mulActionHom unitR x +
      projR (n+1) p.castSucc ≫ mulActionHom unitR y := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j hij
  change i+j=n+1 at hij
  simp only [mapBifunctor.d_eq,Preadditive.add_comp,Preadditive.comp_add,
    ← Category.assoc,mapBifunctor.ι_D₁,mapBifunctor.ι_D₂]
  -- Horizontal contribution comes from i=p+1, vertical from i=p.
  have h₁ :
      mapBifunctor.d₁ PC QC (curriedTensor (ModuleCat R)) (.down ℕ) i j n ≫
          projR n p =
        HomologicalComplex.ιTensorObj PC QC i j (n+1) hij ≫
          projR (n+1) p.succ ≫ mulActionHom unitR x := by
    cases i with
    | zero =>
      rw [mapBifunctor.d₁_eq_zero _ _ _ _ _ _ _ (by simp)]
      have hh : 0 ≠ p.succ.val := by simp
      simp only [summand_proj_assoc,hh,ite_false]
      change (0 : (unitR ⊗ unitR : ModuleCat R) ⟶ W.X n) ≫ projR n p =
        (0 : (unitR ⊗ unitR : ModuleCat R) ⟶ unitR) ≫ mulActionHom unitR x
      exact zero_comp.trans zero_comp.symm
    | succ i =>
      rw [mapBifunctor.d₁_eq _ _ _ _ (by rfl) j n (by change i+j=n; omega)]
      rw [sign_smul_eq]
      change (((curriedTensor (ModuleCat R)).map
        ((perComplex x x_sq).d (i+1) i)).app unitR ≫
        HomologicalComplex.ιTensorObj PC QC i j n (by omega)) ≫
          projR n p = _
      rw [perComplex_d]
      let M : (unitR ⊗ unitR : ModuleCat R) ⟶ (unitR ⊗ unitR : ModuleCat R) :=
        ((curriedTensor (ModuleCat R)).map (mulActionHom unitR x)).app unitR
      let I : (unitR ⊗ unitR : ModuleCat R) ⟶ W.X n :=
        HomologicalComplex.ιTensorObj PC QC i j n (by omega)
      change (M ≫ I) ≫ projR n p = _
      calc
        _ = M ≫ (I ≫ projR n p) := Category.assoc _ _ _
        _ = M ≫ (if i=p.val then Lr.hom else 0) := congrArg
          (fun f => M ≫ f) (summand_proj n p i j (by omega))
        _ = _ := by
          rw [summand_proj_assoc]
          by_cases h : i=p.val
          · have hh : i+1=p.succ.val := by simp [h]
            rw [ite_eq_left h,ite_eq_left hh]
            exact tensor_mul_left x
          · have hh : i+1≠p.succ.val := by simp [Fin.val_succ,h]
            rw [ite_eq_right h,ite_eq_right hh,comp_zero]
            exact zero_comp.symm
  have h₂ :
      mapBifunctor.d₂ PC QC (curriedTensor (ModuleCat R)) (.down ℕ) i j n ≫
          projR n p =
        HomologicalComplex.ιTensorObj PC QC i j (n+1) hij ≫
          projR (n+1) p.castSucc ≫ mulActionHom unitR y := by
    cases j with
    | zero =>
      have hh : i≠p.val := by omega
      rw [mapBifunctor.d₂_eq_zero _ _ _ _ _ _ _ (by simp)]
      simp only [summand_proj_assoc,Fin.val_castSucc,hh,ite_false]
      change (0 : (unitR ⊗ unitR : ModuleCat R) ⟶ W.X n) ≫ projR n p =
        (0 : (unitR ⊗ unitR : ModuleCat R) ⟶ unitR) ≫ mulActionHom unitR y
      exact zero_comp.trans zero_comp.symm
    | succ j =>
      rw [mapBifunctor.d₂_eq _ _ _ _ i (by rfl) n (by change i+j=n; omega)]
      rw [sign_smul_eq]
      change (((curriedTensor (ModuleCat R)).obj unitR).map
        ((perComplex y y_sq).d (j+1) j) ≫
        HomologicalComplex.ιTensorObj PC QC i j n (by omega)) ≫
          projR n p = _
      rw [perComplex_d]
      let M : (unitR ⊗ unitR : ModuleCat R) ⟶ (unitR ⊗ unitR : ModuleCat R) :=
        ((curriedTensor (ModuleCat R)).obj unitR).map (mulActionHom unitR y)
      let I : (unitR ⊗ unitR : ModuleCat R) ⟶ W.X n :=
        HomologicalComplex.ιTensorObj PC QC i j n (by omega)
      change (M ≫ I) ≫ projR n p = _
      calc
        _ = M ≫ (I ≫ projR n p) := Category.assoc _ _ _
        _ = M ≫ (if i=p.val then Lr.hom else 0) := congrArg
          (fun f => M ≫ f) (summand_proj n p i j (by omega))
        _ = _ := by
          rw [summand_proj_assoc]
          by_cases h : i=p.val
          · simp only [Fin.val_castSucc,h,ite_true]
            exact tensor_mul_right y
          · simp only [Fin.val_castSucc,h,ite_false,comp_zero]
            exact zero_comp.symm
  simpa only [Category.assoc,Preadditive.add_comp,Preadditive.comp_add] using congrArg₂ (·+·) h₁ h₂

theorem d_projC (n : ℕ) (p : Fin (n+1)) :
    V.d (n+1) n ≫ projC n p =
      projC (n+1) p.succ ≫ mulActionHom C x +
      projC (n+1) p.castSucc ≫ mulActionHom C y := by
  change TC.map (W.d (n+1) n) ≫ TC.map (projR n p) ≫ Lc.hom = _
  rw [← Functor.map_comp_assoc,d_projR,Functor.map_add,Preadditive.add_comp]
  simp only [Functor.map_comp,Category.assoc,tensor_right_act,projC]

theorem native_grid_diff (n : ℕ) (v : V.X (n+1)) :
    coords n (V.d (n+1) n v) = gridDiff (coords (n+1) v) := by
  funext p
  have h := congrArg (fun (f : V.X (n+1) ⟶ C) => f v) (d_projC n p)
  change projC n p (V.d (n+1) n v) =
    x • projC (n+1) p.succ v + y • projC (n+1) p.castSucc v at h
  exact h

theorem V_exact (n : ℕ) : V.ExactAt (n+1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n+1+1) (n+1) n (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
  change ∀ v : V.X (n+1), V.d (n+1) n v=0 →
    ∃ w : V.X (n+2), V.d (n+2) (n+1) w=v
  intro v hv
  have hz : gridDiff (coords (n+1) v)=0 := by
    rw [← native_grid_diff n v,hv]
    funext p
    change projC n p 0=0
    exact map_zero (projC n p).hom
  obtain ⟨w,hw⟩ := grid_exact n (coords (n+1) v) hz
  refine ⟨fromCoords (n+2) w,coords_injective (n+1) ?_⟩
  rw [native_grid_diff,coords_from,hw]

end TruthMines.Results.GerkoWeakTorIndependence
