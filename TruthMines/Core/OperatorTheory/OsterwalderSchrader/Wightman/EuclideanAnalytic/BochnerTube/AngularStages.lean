module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.FirstNative
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Algebra.Order.Group.Unbundled.Abs

/-! The genuine recursively convexified OS II angular domains and their reflected physical cuts. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Complex
open scoped Topology BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube

open LatticeOrderedAddCommGroup

private theorem solid_convexHull {n : ℕ} {A : Set (Fin n→ℝ)}
    (hA : IsSolid A) : IsSolid (convexHull ℝ A) := by
  intro x hx y h
  let c (i : Fin n) := y i/x i
  let L : (Fin n→ℝ) →ₗ[ℝ] (Fin n→ℝ) :=
    LinearMap.pi fun i => c i • LinearMap.proj i
  have hc (i : Fin n) : |c i|≤1 := by
    change |y i/x i|≤1
    by_cases h0 : x i=0
    · simp [h0]
    · rw [abs_div,div_le_one₀ (abs_pos.mpr h0)]
      exact h i
  have hL : L x=y := by
    funext i
    change y i/x i*x i=y i
    by_cases h0 : x i=0
    · have hy : y i=0 := by simpa only [Pi.abs_apply,h0,abs_zero,abs_nonpos_iff] using h i
      simp [hy]
    · exact div_mul_cancel₀ _ h0
  have hConv : Convex ℝ (L ⁻¹' convexHull ℝ A) :=
    (convex_convexHull ℝ A).linear_preimage L
  have hpre : A ⊆ L ⁻¹' convexHull ℝ A := by
    intro z hz
    apply subset_convexHull ℝ A
    apply hA hz
    intro i
    change |c i*z i|≤|z i|
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hc i)
  rw [←hL]
  exact convexHull_min hpre hConv hx

def TimeCut.leftCLM {𝕜 : Type*} [NontriviallyNormedField 𝕜] {k : ℕ} (j : TimeCut k) :
    (Fin k→𝕜) →L[𝕜] (Fin j.left→𝕜) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.cast j.arity (Fin.castAdd (j.right+1) i.rev))

def TimeCut.centerCLM {𝕜 : Type*} [NontriviallyNormedField 𝕜] {k : ℕ} (j : TimeCut k) :
    (Fin k→𝕜) →L[𝕜] 𝕜 := ContinuousLinearMap.proj (axisMiddle j)

def TimeCut.rightCLM {𝕜 : Type*} [NontriviallyNormedField 𝕜] {k : ℕ} (j : TimeCut k) :
    (Fin k→𝕜) →L[𝕜] (Fin j.right→𝕜) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.cast j.arity (Fin.natAdd j.left i.succ))

def doubleAngleCLM (m : ℕ) : (Fin m→ℝ) →L[ℝ] (Fin (m+(m+1))→ℝ) :=
  ContinuousLinearMap.pi (Fin.addCases
    (fun i : Fin m => -ContinuousLinearMap.proj i.rev)
    (Fin.cases 0 (fun i : Fin m => ContinuousLinearMap.proj i)))

theorem doubleAngleCLM_apply (m : ℕ) (x : Fin m→ℝ) :
    doubleAngleCLM m x = Fin.append (fun i => -x i.rev) (Fin.cons 0 x) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [doubleAngleCLM]
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp [doubleAngleCLM]
    · simp [doubleAngleCLM]

def stateBase (A : (k : ℕ) → Set (Fin k→ℝ)) (m : ℕ) : Set (Fin m→ℝ) :=
  doubleAngleCLM m ⁻¹' A (m+(m+1))

def cutBase (A : (k : ℕ) → Set (Fin k→ℝ)) {k : ℕ} (j : TimeCut k) : Set (Fin k→ℝ) :=
  ((-(j.leftCLM) : (Fin k→ℝ) →L[ℝ] (Fin j.left→ℝ)) ⁻¹' stateBase A j.left) ∩
  ((j.centerCLM) ⁻¹' Ioo (-(Real.pi/2)) (Real.pi/2)) ∩
  ((j.rightCLM) ⁻¹' stateBase A j.right)

def angleStage : (N k : ℕ) → Set (Fin k→ℝ)
  | 0,k => firstAngleBase k
  | N+1,k => if k=0 then univ else convexHull ℝ (⋃ j : TimeCut k, cutBase (angleStage N) j)

structure AngleProps {k : ℕ} (A : Set (Fin k→ℝ)) : Prop where
  open' : IsOpen A
  convex' : Convex ℝ A
  solid : IsSolid A
  zero : (0 : Fin k→ℝ) ∈ A
  right : ∀ x∈A, ∀ i, |x i| < Real.pi/2

private theorem first_props (k : ℕ) : AngleProps (firstAngleBase k) := by
  refine ⟨firstAngleBase_open k,
    ?_,(fun _ hx _ hy => firstAngleBase_solid k _ hx _ hy),?_,?_⟩
  · intro x hx y hy a b ha hb hab
    change ∑ i, |x i| < Real.pi/2 at hx
    change ∑ i, |y i| < Real.pi/2 at hy
    change ∑ i, |a*x i+b*y i| < Real.pi/2
    calc
      _ ≤ ∑ i, (a*|x i|+b*|y i|) := Finset.sum_le_sum fun i _ => by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
      _ = a*(∑ i, |x i|)+b*(∑ i, |y i|) := by rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
      _ < _ := by
        by_cases h0 : a=0
        · have : b=1 := by linarith
          simpa [h0,this] using hy
        · calc
            _ < a*(Real.pi/2)+b*(Real.pi/2) := add_lt_add_of_lt_of_le
              (mul_lt_mul_of_pos_left hx (lt_of_le_of_ne ha (Ne.symm h0)))
              (mul_le_mul_of_nonneg_left hy.le hb)
            _ = _ := by rw [←add_mul,hab,one_mul]
  · simp [firstAngleBase]; positivity
  · intro x hx i
    exact (Finset.single_le_sum (f := fun j => |x j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans_lt hx

theorem state_props {A : (k : ℕ) → Set (Fin k→ℝ)} (hA : ∀ k,AngleProps (A k)) (m : ℕ) :
    AngleProps (stateBase A m) := by
  let p := hA (m+(m+1))
  refine ⟨p.open'.preimage (doubleAngleCLM m).continuous,
    p.convex'.linear_preimage (doubleAngleCLM m).toLinearMap,?_,?_,?_⟩
  · intro x hx y h
    change doubleAngleCLM m x ∈ A (m+(m+1)) at hx
    apply p.solid hx
    intro i
    simp only [Pi.abs_apply]
    rw [doubleAngleCLM_apply,doubleAngleCLM_apply]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Pi.abs_apply,Fin.append_left,abs_neg] using h j.rev
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · simpa only [Pi.abs_apply,Fin.append_right,Fin.cons_succ] using h j
  · change doubleAngleCLM m 0∈A (m+(m+1)); rw [map_zero]; exact p.zero
  · intro x hx i
    have h := p.right _ hx (Fin.natAdd m i.succ)
    simpa only [doubleAngleCLM_apply,Fin.append_right,Fin.cons_succ] using h

theorem cut_props {A : (k : ℕ) → Set (Fin k→ℝ)} (hA : ∀ k, AngleProps (A k))
    {k : ℕ} (j : TimeCut k) : AngleProps (cutBase A j) := by
  let p := state_props hA j.left
  let q := state_props hA j.right
  let L := (-(j.leftCLM) : (Fin k→ℝ) →L[ℝ] (Fin j.left→ℝ))
  let M := (j.centerCLM : (Fin k→ℝ) →L[ℝ] ℝ)
  let R := (j.rightCLM : (Fin k→ℝ) →L[ℝ] (Fin j.right→ℝ))
  refine ⟨((p.open'.preimage L.continuous).inter (isOpen_Ioo.preimage M.continuous)).inter
      (q.open'.preimage R.continuous),
    ((p.convex'.linear_preimage L.toLinearMap).inter ((convex_Ioo _ _).linear_preimage M.toLinearMap)).inter
      (q.convex'.linear_preimage R.toLinearMap),?_,?_,?_⟩
  · intro x hx y h
    refine ⟨⟨p.solid hx.1.1 fun i => ?_,?_⟩,q.solid hx.2 fun i => ?_⟩
    · change |-y _|≤|-x _|; simpa only [Pi.abs_apply,abs_neg] using h _
    · exact abs_lt.mp ((h (axisMiddle j)).trans_lt (abs_lt.mpr hx.1.2))
    · exact h _
  · change (L 0∈stateBase A j.left ∧ M 0∈Ioo _ _) ∧ R 0∈stateBase A j.right
    rw [map_zero,map_zero,map_zero]
    exact ⟨⟨p.zero,by constructor <;> linarith [Real.pi_pos]⟩,q.zero⟩
  · intro x hx i
    have e : Fin.cast j.arity (Fin.cast j.arity.symm i)=i := by simp
    rw [←e]
    refine Fin.addCases (fun l : Fin j.left => ?_) (fun r : Fin (j.right+1) => ?_) (Fin.cast j.arity.symm i)
    · have h := p.right _ hx.1.1 l.rev
      change |-x (Fin.cast j.arity (Fin.castAdd (j.right+1) l.rev.rev))| < Real.pi/2 at h
      simpa only [abs_neg,Fin.rev_rev] using h
    · refine Fin.cases ?_ (fun r => ?_) r
      · exact abs_lt.mpr hx.1.2
      · exact q.right _ hx.2 r

theorem stage_props (N k : ℕ) : AngleProps (angleStage N k) := by
  induction N generalizing k with
  | zero => exact first_props k
  | succ N ih =>
    by_cases hk : k=0
    · subst k
      simp only [angleStage]
      exact ⟨isOpen_univ,convex_univ,fun _ _ _ _ => mem_univ _,mem_univ _,fun _ _ i => i.elim0⟩
    · simp only [angleStage,ite_eq_right hk]
      let S := ⋃ j : TimeCut k, cutBase (angleStage N) j
      have hS : IsSolid S := by
        intro x hx y h
        obtain ⟨j,hj⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨j,(cut_props ih j).solid hj h⟩
      have hSo : IsOpen S := isOpen_iUnion fun j => (cut_props ih j).open'
      refine ⟨hSo.convexHull,convex_convexHull ℝ S,solid_convexHull hS,?_,?_⟩
      · let j := TimeCut.ofIndex ⟨0,Nat.pos_of_ne_zero hk⟩
        exact subset_convexHull ℝ S (mem_iUnion.mpr ⟨j,(cut_props ih j).zero⟩)
      · let B : Set (Fin k→ℝ) := ⋂ i : Fin k, (ContinuousLinearMap.proj i : (Fin k→ℝ) →L[ℝ] ℝ) ⁻¹' Ioo (-(Real.pi/2)) (Real.pi/2)
        have hB : Convex ℝ B := convex_iInter fun i => (convex_Ioo _ _).linear_preimage (ContinuousLinearMap.proj i).toLinearMap
        have hSB : S⊆B := by
          intro x hx
          obtain ⟨j,hj⟩ := mem_iUnion.mp hx
          exact mem_iInter.mpr fun i => abs_lt.mp ((cut_props ih j).right _ hj i)
        intro x hx i
        exact abs_lt.mpr (mem_iInter.mp (convexHull_min hSB hB hx) i)

open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.ComplexJets

theorem stateBase_first (m : ℕ) : stateBase firstAngleBase m = firstPacketAngles m := by
  ext x
  change (∑ i, |doubleAngleCLM m x i|) < Real.pi/2 ↔ (∑ i, |x i|) < Real.pi/4
  rw [doubleAngleCLM_apply,Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,abs_neg,abs_zero,zero_add]
  rw [show (∑ i : Fin m, |x i.rev|) = ∑ i : Fin m, |x i| from Equiv.sum_comp Fin.revPerm (fun i : Fin m => |x i|)]
  constructor <;> intro h <;> linarith

private theorem arg_star_of_re_pos {z : ℂ} (hz : 0<z.re) : (star z).arg = -z.arg := by
  have h := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hz)
  have hne : z.arg ≠ Real.pi := by
    intro he
    rw [he,abs_of_nonneg Real.pi_pos.le] at h
    linarith [Real.pi_pos]
  change ((starRingEnd ℂ) z).arg = _
  rw [Complex.arg_conj]
  simp [hne]

theorem stateAngle_eq {A : (k : ℕ) → Set (Fin k→ℝ)} {m : ℕ} {a : ℝ} (ha : 0<a) :
    packetStateAngleDomain (A (m+(m+1))) a = rightArgumentDomain (stateBase A m) := by
  ext z
  change (z ∈ positiveProductTube m ∧
    insertPhysicalPacketCut (m:=m) (n:=m) (a:ℂ) (Fin.append (fun i => star (z i)) z)
      ∈ rightArgumentDomain (A (m+(m+1)))) ↔ _
  rw [insertPhysicalPacketCut_reflected]
  have hArgs (hz : z∈positiveProductTube m) :
      (fun i => (independentCutTime z (a:ℂ) z i).arg) = doubleAngleCLM m (fun i => (z i).arg) := by
    rw [doubleAngleCLM_apply]
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [independentCutTime,Fin.append_left]
      exact arg_star_of_re_pos (hz j.rev)
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp only [independentCutTime,Fin.append_right,Fin.cons_zero]
        exact Complex.arg_ofReal_of_nonneg ha.le
      · simp only [independentCutTime,Fin.append_right,Fin.cons_succ]
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    change doubleAngleCLM m (fun i => (z i).arg) ∈ A (m+(m+1))
    rw [←hArgs h.1]; exact h.2.2
  · intro h
    refine ⟨h.1,⟨?_,?_⟩⟩
    · intro i
      change 0<(independentCutTime z (a:ℂ) z i).re
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [independentCutTime,Fin.append_left]
        change 0 < ((starRingEnd ℂ) (z j.rev)).re
        rw [Complex.conj_re]
        exact h.1 j.rev
      · refine Fin.cases ?_ (fun j => ?_) j
        · simpa only [independentCutTime,Fin.append_right,Fin.cons_zero,Complex.ofReal_re] using ha
        · simp only [independentCutTime,Fin.append_right,Fin.cons_succ]
          exact h.1 j
    · rw [hArgs h.1]; exact h.2

theorem cutAngle_iff {A : (k : ℕ) → Set (Fin k→ℝ)} {k : ℕ} (j : TimeCut k)
    {z : Fin k→ℂ} :
    z∈rightArgumentDomain (cutBase A j) ↔
      (star (j.leftCLM z) ∈ rightArgumentDomain (stateBase A j.left) ∧
        j.rightCLM z ∈ rightArgumentDomain (stateBase A j.right)) ∧
      0 < (j.centerCLM z).re := by
  have hArgs (hz : ∀ i, 0 < (z i).re) :
      (fun i => ((star (j.leftCLM z)) i).arg) =
        -(j.leftCLM (fun i => (z i).arg)) := by
    funext i
    exact arg_star_of_re_pos (hz _)
  constructor
  · intro hz
    refine ⟨⟨⟨fun i => ?_,?_⟩,⟨fun i => hz.1 _,hz.2.2⟩⟩,hz.1 _⟩
    · change 0 < ((starRingEnd ℂ) (z _)).re
      rw [Complex.conj_re]; exact hz.1 _
    · rw [hArgs hz.1]; exact hz.2.1.1
  · rintro ⟨⟨hl,hr⟩,hc⟩
    have hp (i : Fin k) : 0 < (z i).re := by
      have h : Fin.cast j.arity (Fin.cast j.arity.symm i)=i := by simp
      rw [←h]
      refine Fin.addCases (fun l : Fin j.left => ?_) (fun r : Fin (j.right+1) => ?_) (Fin.cast j.arity.symm i)
      · have h := hl.1 l.rev
        change 0<((starRingEnd ℂ) (z (Fin.cast j.arity (Fin.castAdd (j.right+1) l.rev.rev)))).re at h
        simpa only [Complex.conj_re,Fin.rev_rev] using h
      · refine Fin.cases ?_ (fun r => ?_) r
        · exact hc
        · exact hr.1 r
    refine ⟨hp,⟨⟨?_,?_⟩,hr.2⟩⟩
    · change (-j.leftCLM) (fun i => (z i).arg) ∈ stateBase A j.left
      change -(j.leftCLM (fun i => (z i).arg)) ∈ _
      rw [←hArgs hp]; exact hl.2
    · exact abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hc))

theorem rightArgumentDomain_shift {k : ℕ} {A : Set (Fin k→ℝ)}
    (hs : IsSolid A) {e : ℝ} (he : 0≤e) {z : Fin k→ℂ} (hz : z∈rightArgumentDomain A) :
    addCommonRealGap e z∈rightArgumentDomain A := by
  have hP (i : Fin k) : 0<(addCommonRealGap e z i).re := by
    change 0<(z i+(e:ℂ)).re
    rw [Complex.add_re,Complex.ofReal_re]
    exact add_pos_of_pos_of_nonneg (hz.1 i) he
  refine ⟨hP,hs hz.2 ?_⟩
  intro i
  simp only [Pi.abs_apply]
  rw [←arctan_slope (hP i),←arctan_slope (hz.1 i),abs_arctan_eq,abs_arctan_eq]
  apply Real.arctan_mono
  simp only [addCommonRealGap,Complex.add_re,Complex.ofReal_re,Complex.add_im,Complex.ofReal_im,add_zero,abs_div,
    abs_of_pos (show 0<(z i).re+e from add_pos_of_pos_of_nonneg (hz.1 i) he),
    abs_of_pos (show 0<(z i).re from hz.1 i)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (hz.1 i) (le_add_of_nonneg_right he)




end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube
