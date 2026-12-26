module

public import TruthMines.Results.RankedTwoGroupSmith.Split
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-! Scalar group-ring Laplacians under aggregate binary pivots. -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.RankedTwoGroupSmith

open scoped Classical BigOperators Matrix
open AddMonoidAlgebra Matrix

variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G]

def coordinateSplit (g : ℕ) : Group (g+1) ≃ₗ[(ZMod 2)] (ZMod 2) × Group g where
  toFun x := (x 0, Fin.tail x)
  invFun p := Fin.cons p.1 p.2
  left_inv x := Fin.cons_self_tail x
  right_inv p := by apply Prod.ext <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coordinateSplit_fst (g : ℕ) (x : Group (g+1)) :
    (coordinateSplit g x).1 = x 0 := rfl

@[simp] theorem coordinateSplit_snd (g : ℕ) (x : Group (g+1)) :
    (coordinateSplit g x).2 = Fin.tail x := rfl

@[simp] theorem coordinateSplit_symm (g : ℕ) (p : (ZMod 2) × Group g) :
    (coordinateSplit g).symm p = Fin.cons p.1 p.2 := rfl

theorem sum_coordinate_split {S : Type*} [AddCommMonoid S] (g : ℕ)
    (f : Group (g+1) → S) :
    ∑ x, f x = ∑ y : Group g, (f (Fin.cons 0 y) + f (Fin.cons 1 y)) := by
  have hF : (Finset.univ : Finset (ZMod 2)) = {0,1} := by decide
  calc
    _ = ∑ p : (ZMod 2) × Group g, f ((coordinateSplit g).symm p) :=
      Fintype.sum_equiv (coordinateSplit g).toEquiv _ _ (by simp)
    _ = _ := by
      rw [Fintype.sum_prod_type_right]
      simp [hF]

def ringLaplacian (n : ℕ) (w : G → ℕ) : RingAt n G :=
  ∑ v, (AddMonoidAlgebra.single 0 (w v : Coeff n) - AddMonoidAlgebra.single v (w v : Coeff n))

def ringLaplacianMatrix (n : ℕ) (w : G → ℕ) :
    Matrix Unit Unit (RingAt n G) := fun _ _ => ringLaplacian n w

theorem ringLaplacian_scale (n c : ℕ) (w : G → ℕ) :
    ringLaplacian n (fun v => c*w v) = (c : RingAt n G) * ringLaplacian n w := by
  simp only [ringLaplacian, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [AddMonoidAlgebra.natCast_def, mul_sub, single_mul_single, single_mul_single]
  simp [Nat.cast_mul]

theorem ringLaplacianMatrix_scale (n c : ℕ) (w : G → ℕ) :
    ringLaplacianMatrix n (fun v => c*w v) =
      (c : RingAt n G) • ringLaplacianMatrix n w := by
  ext i j : 1
  exact ringLaplacian_scale n c w

@[simp] theorem ringLaplacian_residual (n : ℕ) (w : G → ℕ) :
    residualAugmentation n G (ringLaplacian n w) = 0 := by
  simp [ringLaplacian, map_sum]

theorem aggregateWeights_scale (g c : ℕ) (w : Group (g+1) → ℕ) :
    aggregateWeights (fun v => c*w v) = fun y => c*aggregateWeights w y := by
  funext y
  by_cases hy : y=0 <;> simp [aggregateWeights,hy,mul_add]

theorem projected_ringLaplacian (n g : ℕ) (w : Group (g+1) → ℕ) :
    projectedRing (coordinateSplit g) (ringLaplacian n w) =
      ringLaplacian n (aggregateWeights w) := by
  simp only [ringLaplacian, map_sum, map_sub, projectedRing_single]
  rw [sum_coordinate_split g]
  apply Finset.sum_congr rfl
  intro y _
  simp only [map_zero, Prod.snd_zero, coordinateSplit_snd, Fin.tail_cons]
  by_cases hy : y=0
  · simp [aggregateWeights,hy]
  · simp [aggregateWeights,hy,Nat.cast_add,AddMonoidAlgebra.single_add]
    abel

theorem outerFirst_ringLaplacian (n g : ℕ) (w : Group (g+1) → ℕ) :
    outerFirst ((ringLaplacianMatrix n w).map (groupRingSplit (coordinateSplit g))) =
      ringLaplacianMatrix n (aggregateWeights w) := by
  ext i j : 1
  exact projected_ringLaplacian n g w

private def secondResidual (n g : ℕ) : RingAt n (Group (g+1)) →+ (ZMod 2) where
  toFun x := residualAugmentation n (Group g)
    (outerCoordinates (groupRingSplit (coordinateSplit g) x)).2
  map_zero' := by simp
  map_add' x y := by simp

private theorem secondResidual_single (n g : ℕ) (x : Group (g+1)) (c : ℕ) :
    secondResidual n g (AddMonoidAlgebra.single x (c : Coeff n)) =
      if x 0 = 1 then (c : (ZMod 2)) else 0 := by
  change residualAugmentation n (Group g)
    (outerCoordinates (groupRingSplit (coordinateSplit g) (AddMonoidAlgebra.single x (c : Coeff n)))).2 = _
  rw [groupRingSplit_single]
  by_cases h : x 0 = 1
  · simp [outerCoordinates,h,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
  · simp [outerCoordinates,h,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]

private theorem secondResidual_ringLaplacian (n g : ℕ) (w : Group (g+1) → ℕ) :
    secondResidual n g (ringLaplacian n w) =
      -(↑(∑ y : Group g, w (Fin.cons 1 y)) : (ZMod 2)) := by
  simp only [ringLaplacian,map_sum,map_sub,secondResidual_single,Pi.zero_apply,
    show (0 : (ZMod 2)) ≠ 1 by decide, if_false, zero_sub]
  rw [sum_coordinate_split g]
  simp [Fin.cons_zero, Finset.sum_neg_distrib, Nat.cast_sum]

theorem kernelCard_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : R ≃+* S)
    (A : Matrix ι ι R) : kernelCard (A.map e) = kernelCard A := by
  unfold kernelCard
  symm
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (Equiv.piCongrRight fun _ => e.toEquiv)
  intro x
  change A *ᵥ x = 0 ↔ A.map e *ᵥ (e ∘ x) = 0
  have hm : A.map e *ᵥ (e ∘ x) = e ∘ (A *ᵥ x) := by
    funext i
    exact (RingHom.map_mulVec e.toRingHom A x i).symm
  rw [hm]
  constructor
  · intro h
    funext i
    simp [h, Function.comp_def]
  · intro h
    funext i
    apply e.injective
    simpa [Function.comp_def] using congrFun h i

private theorem outerSecond_unit (n g : ℕ) (b : Group (g+1) → ℕ)
    (hb : Odd (∑ y : Group g, b (Fin.cons 1 y))) :
    IsUnit (outerSecond ((ringLaplacianMatrix n b).map
      (groupRingSplit (coordinateSplit g)))) := by
  apply unit_matrix_of_residual_det
  rw [Matrix.det_unique]
  change secondResidual n g (ringLaplacian n b) ≠ 0
  rw [secondResidual_ringLaplacian]
  obtain ⟨u,hu⟩ := hb
  rw [hu]
  simp [Nat.cast_add,Nat.cast_mul,show (2 : (ZMod 2))=0 by decide]

theorem card_Group (g : ℕ) : Fintype.card (Group g) = 2^g := by simp [Group]

/-- The exact pivot identity allows collisions of leading valuations:
the only requirements are the odd second coordinate and an even
aggregate first coordinate with zero augmentation. -/
theorem aggregate_pivot (n g k a : ℕ) (b : Group (g+1) → ℕ)
    (d : Group g → ℕ) (hb : Odd (∑ y : Group g, b (Fin.cons 1 y)))
    (hd : ∀ y, aggregateWeights b y = 2*d y) :
    kernelCard ((2 : RingAt n (Group (g+1)))^k •
      ringLaplacianMatrix n (fun v => 2^a*b v)) =
      2^(2^g * min (n+1) (k+a)) *
      kernelCard ((2 : RingAt n (Group g))^(k+1) •
        ringLaplacianMatrix n (aggregateWeights (fun v => 2^a*b v))) := by
  let B := (ringLaplacianMatrix n b).map (groupRingSplit (coordinateSplit g))
  let U := outerFirst B
  let V := outerSecond B
  let U₁ := ringLaplacianMatrix n d
  have hf : U = ringLaplacianMatrix n (aggregateWeights b) :=
    outerFirst_ringLaplacian n g b
  have hU : U = (2 : RingAt n (Group g)) • U₁ := by
    rw [hf, show aggregateWeights b = (fun y => 2*d y) from funext hd,
      ringLaplacianMatrix_scale]
    simp [U₁]
  have hV : IsUnit V := outerSecond_unit n g b hb
  have hU₁ : U₁.map (residualAugmentation n (Group g)) = 0 := by
    ext i j : 1
    exact ringLaplacian_residual n d
  have hq : IsUnit (1 - V⁻¹ * U₁) := by
    apply unit_matrix_of_residual_det
    have hm : (1 - V⁻¹ * U₁).map (residualAugmentation n (Group g)) = 1 := by
      simp [Matrix.map_sub,Matrix.map_mul,hU₁]
    rw [hm,Matrix.det_one]
    exact one_ne_zero
  have hscale : ringLaplacianMatrix n (fun v => 2^a*b v) =
      (2 : RingAt n (Group (g+1)))^a • ringLaplacianMatrix n b := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using ringLaplacianMatrix_scale n (2^a) b
  have hm : ((2 : RingAt n (Group (g+1)))^k •
      ringLaplacianMatrix n (fun v => 2^a*b v)).map (groupRingSplit (coordinateSplit g)) =
      (2 : Outer (RingAt n (Group g)))^(k+a) • B := by
    rw [hscale,smul_smul,← pow_add]
    ext i j : 1
    simp [B,Matrix.smul_apply,smul_eq_mul,map_mul,map_pow,map_ofNat]
  rw [← kernelCard_ringEquiv (groupRingSplit (coordinateSplit g)), hm,
    outerBlock_kernelCard, outerBlock_scaled]
  change kernelCard ((2 : RingAt n (Group g))^(k+a) •
    fromBlocks U 0 V (U-(2 : RingAt n (Group g)) • V)) = _
  rw [kernelCard_binary_pivot _ _ _ _ hU hV hq,kernelCard_scalar_identity,
    card_Group,Fintype.card_unit,mul_one]
  congr 1
  have hs : ringLaplacianMatrix n (aggregateWeights (fun v => 2^a*b v)) =
      (2 : RingAt n (Group g))^a • U := by
    rw [aggregateWeights_scale,hf]
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using
      ringLaplacianMatrix_scale n (2^a) (aggregateWeights b)
  have hpow : (2 : RingAt n (Group g)) * 2^(k+a) = 2^(k+a+1) :=
    (pow_succ' _ _).symm
  rw [hpow,hs,smul_smul,← pow_add]
  have he : k+a+1 = k+1+a := by omega
  rw [he]

theorem aggregate_kernel_profile (g : ℕ) :
    ∀ (n k : ℕ) (w : Group g → ℕ) (a : Fin g → ℕ),
      PivotChain g w a →
      kernelCard ((2 : RingAt n (Group g))^k • ringLaplacianMatrix n w) =
        2^aggregateProfile g n k a := by
  induction g with
  | zero =>
    intro n k w a _
    have hL : ringLaplacianMatrix n w = 0 := by
      ext i j : 1
      change ringLaplacian n w = 0
      unfold ringLaplacian
      apply Finset.sum_eq_zero
      intro v _
      rw [show v=0 from Subsingleton.elim _ _]
      simp
    rw [hL,smul_zero,kernelCard_zero,card_Group]
    simp [aggregateProfile]
  | succ g ih =>
    intro n k w a h
    obtain ⟨b,d,hw,hb,hd,ht⟩ := h
    have hwe : w = (fun v => 2^a 0*b v) := funext hw
    rw [hwe,aggregate_pivot n g k (a 0) b d hb hd,← hwe,
      ih n (k+1) (aggregateWeights w) (Fin.tail a) ht,← pow_add]
    congr 1
    unfold aggregateProfile
    rw [Fin.sum_univ_succ]
    have hz : g+1-(0:ℕ)-1 = g := by omega
    simp only [Fin.val_zero,hz,add_zero]
    have htail : (∑ i : Fin g, 2^(g+1-i.succ.val-1) *
        min (n+1) (k+a i.succ+i.succ.val)) =
        ∑ i : Fin g, 2^(g-i.val-1)*min (n+1) (k+1+Fin.tail a i+i.val) := by
      apply Finset.sum_congr rfl
      intro i _
      have he : g+1-i.succ.val-1 = g-i.val-1 := by simp <;> omega
      have hk : k+a i.succ+i.succ.val = k+1+Fin.tail a i+i.val := by simp [Fin.tail] <;> omega
      rw [he,hk]
    rw [htail]
    omega

theorem ringLaplacian_transport (n g : ℕ) (w : Group g → ℕ)
    (e : Group g ≃ₗ[(ZMod 2)] Group g) :
    (ringLaplacianMatrix n w).map (AddMonoidAlgebra.mapDomainRingEquiv (Coeff n) e.toAddEquiv) =
      ringLaplacianMatrix n (w ∘ e.symm) := by
  ext i j : 1
  change AddMonoidAlgebra.mapDomainRingEquiv (Coeff n) e.toAddEquiv (ringLaplacian n w) = _
  simp only [ringLaplacian,map_sum,map_sub]
  apply Fintype.sum_equiv e.toEquiv
  intro v
  simp

end TruthMines.Results.RankedTwoGroupSmith
