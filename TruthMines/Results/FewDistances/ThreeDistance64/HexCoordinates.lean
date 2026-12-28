module

public import TruthMines.Results.FewDistances.ThreeDistance64.UniversalDirection
public import TruthMines.Results.FewDistances.ThreeDistance64.HexPhase
public import TruthMines.Results.FewDistances.ThreeDistance64.AxialChart

/-! # Hexagonal and physical coordinates agree in a source patch -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

private theorem max_abs_eq_pair_l1 (b c : ℝ) : max |b| |c|=(|b-c|+|b+c|)/2 := by
  rcases le_total c b with h | h <;> rcases le_total (-c) b with h' | h'
  · have hb : 0≤b := by linarith only [h,h']
    have hc : |c|≤b := abs_le.mpr ⟨by linarith only [h'],h⟩
    rw [abs_of_nonneg hb,max_eq_left hc,abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (by linarith only [h'] : 0≤b+c)]
    ring
  · have hc : c≤0 := by linarith only [h,h']
    have hb : |b|≤ -c := abs_le.mpr ⟨by linarith only [h],h'⟩
    rw [abs_of_nonpos hc,max_eq_right hb,abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonpos (by linarith only [h'] : b+c≤0)]
    ring
  · have hc : 0≤c := by linarith only [h,h']
    have hb : |b|≤c := abs_le.mpr ⟨h',h⟩
    rw [abs_of_nonneg hc,max_eq_right hb,abs_of_nonpos (sub_nonpos.mpr h),
      abs_of_nonneg (by linarith only [h'] : 0≤b+c)]
    ring
  · have hb : b≤0 := by linarith only [h,h']
    have hc : |c|≤ -b := abs_le.mpr ⟨by linarith only [h],by linarith only [h']⟩
    rw [abs_of_nonpos hb,max_eq_left hc,abs_of_nonpos (sub_nonpos.mpr h),
      abs_of_nonpos (by linarith only [h'] : b+c≤0)]
    ring

/-- The unit hex chart uses twice the base-edge coefficient and the
median coefficient. Its real gauge equals the largest base weight. -/
theorem planarHexGauge_eq_triangleGauge (t : Fin 3 → ℝ) (ht : ∑ i,t i=0) :
    planarHexGauge (t 1-t 2,t 0)=triangleGauge t := by
  have hT := ht
  rw [Fin.sum_univ_three] at hT
  have h0 : |t 0|=|t 1+t 2| := by
    rw [show t 0=-(t 1+t 2) by linarith only [hT],abs_neg]
  change max |t 0| ((|t 1-t 2|+|t 0|)/2)=max |t 0| (max |t 1| |t 2|)
  exact congrArg (max |t 0|) (by rw [h0,max_abs_eq_pair_l1])

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : Fin 3 → E} {U D : E} {α β r : ℝ} {lam : Fin 3 → ℝ}

theorem AxialChart.reconstruct_along_base_axes (C : AxialChart P U D) (x : E) :
    x=((C.horizontal 1 x-C.horizontal 2 x)/2) • (P 1-P 2)+
      C.horizontal 0 x • (P 0-(1/2 : ℝ) • (P 1+P 2))+C.height x • (U-D) := by
  have hsum := C.horizontal_sum x
  rw [Fin.sum_univ_three] at hsum
  let k := (C.horizontal 1 x-C.horizontal 2 x)/2
  have h1 : C.horizontal 1 x=k-C.horizontal 0 x/2 := by unfold k; linarith only [hsum]
  have h2 : C.horizontal 2 x= -k-C.horizontal 0 x/2 := by unfold k; linarith only [hsum]
  conv_lhs => rw [C.reconstruct x,Fin.sum_univ_three]
  change C.height x • (U-D)+(C.horizontal 0 x • P 0+C.horizontal 1 x • P 1+
    C.horizontal 2 x • P 2)=k • (P 1-P 2)+C.horizontal 0 x •
    (P 0-(1/2 : ℝ) • (P 1+P 2))+C.height x • (U-D)
  rw [h1,h2]
  module

/-- The coefficient tilt corresponding to a signed base-edge motion. -/
noncomputable def baseEdgeTilt (i j : Fin 3) (δ : ℝ) (k : Fin 3) : ℝ :=
  (if k=i then δ else 0)-(if k=j then δ else 0)

theorem baseEdgeTilt_sum (i j : Fin 3) (δ : ℝ) : ∑ k,baseEdgeTilt i j δ k=0 := by
  simp [baseEdgeTilt,Finset.sum_sub_distrib]

/-- Both signs of a base-edge tilt are admissible up to the lesser
participating weight divided by the larger apex height. -/
theorem BipyramidBalance.admissible_base_edge_tilt
    (B : BipyramidBalance P U D lam α β) {i j : Fin 3} (hij : i≠j) (δ : ℝ)
    (hδ : |δ|≤min (lam i) (lam j)/max α β) :
    (∀ k,0≤lam k-α*baseEdgeTilt i j δ k) ∧
      ∀ k,0≤lam k+β*baseEdgeTilt i j δ k := by
  have hm : 0<max α β := B.up_pos.trans_le (le_max_left _ _)
  have hA : α*|δ|≤min (lam i) (lam j) := by
    have it := (le_div_iff₀ hm).mp hδ
    have had := mul_le_mul_of_nonneg_right (le_max_left α β) (abs_nonneg δ)
    linarith only [it,had]
  have hB : β*|δ|≤min (lam i) (lam j) := by
    have it := (le_div_iff₀ hm).mp hδ
    have had := mul_le_mul_of_nonneg_right (le_max_right α β) (abs_nonneg δ)
    linarith only [it,had]
  have hδa := abs_le.mp (le_refl |δ|)
  constructor <;> intro k <;> by_cases hk : k=i
  all_goals
    first
    | subst k
      simp only [baseEdgeTilt,if_true,hij,ite_false,sub_zero]
      first
      | have H := mul_le_mul_of_nonneg_left hδa.2 B.up_pos.le
        linarith only [H,hA,min_le_left (lam i) (lam j)]
      | have H := mul_le_mul_of_nonneg_left hδa.1 B.down_pos.le
        linarith only [H,hB,min_le_left (lam i) (lam j)]
    | by_cases hk' : k=j
      · subst k
        simp only [baseEdgeTilt,hij.symm,ite_false,if_true,zero_sub]
        first
        | have H := mul_le_mul_of_nonneg_left hδa.1 B.up_pos.le
          linarith only [H,hA,min_le_right (lam i) (lam j)]
        | have H := mul_le_mul_of_nonneg_left hδa.2 B.down_pos.le
          linarith only [H,hB,min_le_right (lam i) (lam j)]
      · simpa only [baseEdgeTilt,hk,hk',ite_false,sub_self,mul_zero,sub_zero,add_zero]
          using (B.base_pos k).le

end TruthMines.FewDistances.ThreeDistance64
