import TruthMines.FewDistances.FiniteRatio.Certificate
import TruthMines.FewDistances.LargeRatio.SixGeometry

namespace TruthMines.FewDistances.FiniteRatio

variable {α : Type*}

namespace SWSixFiniteGeom

theorem norm_tetrahedral_difference_le_positive_mass
    {ι E : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ι → E) (w : ι → ℝ)
    (W : ∑ i, w i = 0) (diam : ∀ i j, ‖v i-v j‖ ≤ 1) :
    ‖∑ i, w i • v i‖ ≤ ∑ i, max (w i) 0 := by
  classical
  obtain ⟨f,fn,fe⟩ := exists_dual_vector'' ℝ (∑ i, w i • v i)
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ (fun i => f (v i)) Finset.univ_nonempty
  let t (i : ι) := f (v i) - f (v j)
  have ht (i : ι) : 0 ≤ t i ∧ t i ≤ 1 := by
    refine ⟨sub_nonneg.mpr (hj i (Finset.mem_univ _)),?_⟩
    have H := (f.le_opNorm (v i-v j)).trans
      (calc
        ‖f‖ * ‖v i-v j‖ ≤ 1 * ‖v i-v j‖ := mul_le_mul_of_nonneg_right fn (norm_nonneg _)
        _ ≤ 1 := by simpa using diam i j)
    have h2 := (le_abs_self (f (v i-v j))).trans (by simpa [Real.norm_eq_abs] using H)
    simpa [t,map_sub] using h2
  have step : (∑ i,w i * t i) = f (∑ i,w i • v i) := by
    simp_rw [t, mul_sub, Finset.sum_sub_distrib, ←Finset.sum_mul, W, zero_mul, sub_zero,
      map_sum, map_smul, smul_eq_mul]
  change f (∑ i,w i • v i) = ‖∑ i,w i • v i‖ at fe
  rw [←fe,←step]
  exact Finset.sum_le_sum fun i _ => by
    rcases le_total 0 (w i) with h|h
    · rw [max_eq_left h]
      nlinarith [(ht i).2]
    · rw [max_eq_right h]
      exact mul_nonpos_of_nonpos_of_nonneg h (ht i).1

theorem three_distinct_line_distances_impossible
    (x y z d : ℝ) (pos : 0<d)
    (xy : |x-y|=d) (xz : |x-z|=d) (yz : |y-z|=d) : False := by
  rcases le_total x y with h|h <;> rcases le_total x z with k|k <;>
    rcases le_total y z with l|l <;>
    simp only [abs_of_nonneg, abs_of_nonpos,
      sub_nonneg.mpr, sub_nonpos.mpr, h, k, l] at xy xz yz <;> linarith


end SWSixFiniteGeom

namespace SWSixBinary

def bars (i : Fin 7) : Fin 4 → Bool :=
  ![![true,false,false,false], ![false,true,false,false],
    ![false,false,true,false], ![false,false,false,true],
    ![true,true,false,false], ![true,false,true,false], ![true,false,false,true]] i

def inSide (s : Finset (Fin 6)) (flip : Bool) (i : Fin 6) : Bool :=
  decide (i ∈ s) ^^ flip

def cutWitness (s : Finset (Fin 6)) (i : Fin 7) (flip : Bool) : Prop :=
  (∀ j : Fin 4, inSide s flip (Fin.castLE (by decide) j) = bars i j) ∧
    if i.val < 4 then inSide s flip 4 = true ∧ inSide s flip 5 = true
    else inSide s flip 4 ≠ inSide s flip 5

instance (s : Finset (Fin 6)) (i : Fin 7) (flip : Bool) :
    Decidable (cutWitness s i flip) := by unfold cutWitness; infer_instance

theorem support_cut_binary :
    ∀ s : Finset (Fin 6), s.card = 3 → ∃ i : Fin 7, ∃ flip : Bool, cutWitness s i flip := by
  decide

end SWSixBinary
namespace SWSixAffine

theorem reconstruct_linear_form
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : AffineBasis (Fin 4) ℝ E) (x : E)
    (h : E →ₗ[ℝ] ℝ) (c : ℝ) :
    ∑ i, B.coord i x * (h (B i)+c) = h x+c := by
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib,← Finset.sum_mul, B.sum_coord_apply_eq_one, one_mul]
  congr 1
  have q := congrArg h (B.linear_combination_coord_eq_self x)
  simpa only [map_sum,map_smul,smul_eq_mul] using q

theorem coordinate_difference_rep
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : AffineBasis (Fin 4) ℝ E) (x y : E) :
    ∑ i, (B.coord i x-B.coord i y) • B i = x-y := by
  simp_rw [sub_smul]
  rw [Finset.sum_sub_distrib, B.linear_combination_coord_eq_self,
    B.linear_combination_coord_eq_self]

end SWSixAffine

namespace SWSixFiniteGeom

theorem line_equidistant_card_le_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Finset E) (u : E) (r : ℝ) (pos : 0<r)
    (short : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → ‖a-b‖=r)
    (line : ∀ a ∈ P, ∀ b ∈ P, ∃ t : ℝ, a-b=t • u) :
    P.card≤2 := by
  by_contra! wrong
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := Finset.two_lt_card.mp wrong
  obtain ⟨t,ht⟩ := line a ha c hc
  obtain ⟨s,hs⟩ := line b hb c hc
  have abR := short a ha b hb ab
  have acR := short a ha c hc ac
  have bcR := short b hb c hc bc
  rw [show a-b = (a-c)-(b-c) by abel,ht,hs,←sub_smul,norm_smul,Real.norm_eq_abs] at abR
  rw [ht,norm_smul,Real.norm_eq_abs] at acR
  rw [hs,norm_smul,Real.norm_eq_abs] at bcR
  apply three_distinct_line_distances_impossible (t*‖u‖) (s*‖u‖) 0 r pos
  · simpa only [←sub_mul,abs_mul,abs_of_nonneg (norm_nonneg u)] using abR
  · simpa only [sub_zero,abs_mul,abs_of_nonneg (norm_nonneg u)] using acR
  · simpa only [sub_zero,abs_mul,abs_of_nonneg (norm_nonneg u)] using bcR

theorem carrier_card_with_more_specific_points
    {E : Type*} [DecidableEq E] (P : Finset E) (m : E → ℕ) (k : ℕ)
    (extra : ℕ → Bool)
    (line : (P.filter (fun x => k &&& m x = k)).card ≤ 2) :
    (P.filter (fun x => m x=k)).card ≤ 2 -
      (((P.image m).filter fun j => j ≠ k ∧ k &&& j=k ∧ extra j=true).card) := by
  let A := P.filter (fun x => m x=k)
  let B := P.filter (fun x => m x≠k ∧ k &&& m x=k ∧ extra (m x)=true)
  have Hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x ha hb
    exact (Finset.mem_filter.mp hb).2.1 (Finset.mem_filter.mp ha).2
  have Hs : A ∪ B ⊆ P.filter (fun x => k &&& m x=k) := by
    intro x h
    simp only [A,B,Finset.mem_union,Finset.mem_filter] at h ⊢
    rcases h with ⟨hp,hk⟩|⟨hp,_,hk,_⟩
    · exact ⟨hp,by simp [hk]⟩
    · exact ⟨hp,hk⟩
  have lc := (Finset.card_le_card Hs).trans line
  rw [Finset.card_union_of_disjoint Hd] at lc
  have img : B.image m = (P.image m).filter (fun j => j ≠ k ∧ k &&& j=k ∧ extra j=true) := by
    ext j
    simp only [B,Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨x,⟨hx,hh⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,hh⟩
    · rintro ⟨⟨x,hx,rfl⟩,hh⟩
      exact ⟨x,⟨hx,hh⟩,rfl⟩
  have ic := Finset.card_image_le (s:=B) (f:=m)
  rw [img] at ic
  change A.card ≤ _
  omega

end SWSixFiniteGeom

open scoped BigOperators

namespace SWSixFiniteFM
theorem coeff_eq_bars : ∀ i : Fin 7, ∀ k : Fin 4,
    coeff i k = if SWSixBinary.bars i k then 1 else 0 := by decide

theorem normalized_slab_type {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : AffineBasis (Fin 4) ℝ E) (P : Fin 6 → E)
    (fixed : ∀ j : Fin 4, P (Fin.castLE (by decide) j)=B j)
    (S : Finset (Fin 6)) (sc : S.card=3)
    (g : E →ₗ[ℝ] ℝ) (c : ℝ) (gB : ∀ x, |g x|≤‖x‖)
    (gform : ∀ j, g (P j)+c=if j∈S then 1 else 0) :
    ∃ i : Fin 7, (∀ x y, |form i (fun k=>B.coord k x)-form i (fun k=>B.coord k y)|≤‖x-y‖) ∧
      (if i.val < 4 then form i (fun k=>B.coord k (P 4))=1 ∧
                          form i (fun k=>B.coord k (P 5))=1
       else (form i (fun k=>B.coord k (P 4))=0 ∧ form i (fun k=>B.coord k (P 5))=1) ∨
            (form i (fun k=>B.coord k (P 4))=1 ∧ form i (fun k=>B.coord k (P 5))=0)) := by
  obtain ⟨i,b,h⟩ := SWSixBinary.support_cut_binary S sc
  let G : E →ₗ[ℝ] ℝ := if b then -g else g
  let C : ℝ := if b then 1-c else c
  have hp (j : Fin 6) : G (P j)+C=if SWSixBinary.inSide S b j then 1 else 0 := by
    have v := gform j
    cases b <;> by_cases hj : j∈S <;> simp [G,C,SWSixBinary.inSide,hj,LinearMap.neg_apply] at v ⊢ <;> linarith
  have hb (k : Fin 4) : G (B k)+C = (coeff i k : ℝ) := by
    rw [← fixed k,hp,h.1 k,coeff_eq_bars]
    split <;> norm_num
  have recover (x : E) : form i (fun k=>B.coord k x)=G x+C := by
    unfold form
    simp_rw [←hb,mul_comm (G _ + C)]
    exact SWSixAffine.reconstruct_linear_form B x G C
  refine ⟨i,?_,?_⟩
  · intro x y
    rw [recover x,recover y,show G x+C-(G y+C)=G (x-y) by rw [map_sub]; ring]
    cases b
    · exact gB (x-y)
    · change |-g (x-y)| ≤ _
      simpa only [abs_neg] using gB (x-y)
  · rw [recover,recover,hp,hp]
    have hb := h.2
    by_cases hlt : i.val<4
    · simp only [hlt,ite_true] at hb ⊢
      simp [hb.1,hb.2]
    · simp only [hlt,ite_false] at hb ⊢
      cases q : SWSixBinary.inSide S b 4 <;> cases r : SWSixBinary.inSide S b 5 <;> simp_all

end SWSixFiniteFM

open scoped BigOperators
namespace SWSixFiniteFM
set_option maxHeartbeats 1800000 in

theorem direction_param (i j : Fin 7) (ij : i ≠ j) (x : Fin 4 → ℝ)
    (h0 : ∑ k, x k = 0)
    (ha : ∑ k, (coeff i k : ℝ) * x k = 0)
    (hb : ∑ k, (coeff j k : ℝ) * x k = 0) :
    ∃ t : ℝ, ∀ k, x k = t * (direction i j k : ℝ) := by
  fin_cases i <;> fin_cases j
  · exact (ij rfl).elim
  · norm_num [coeff, Fin.sum_univ_four] at h0 ha hb
    refine ⟨x 2, ?_⟩
    intro k
    fin_cases k <;> norm_num [direction, minorRow, cross3, coeff] <;> linarith
  · norm_num [coeff, Fin.sum_univ_four] at h0 ha hb
    refine ⟨-x 1, ?_⟩
    intro k
    fin_cases k <;> norm_num [direction, minorRow, cross3, coeff] <;> linarith
  · norm_num [coeff, Fin.sum_univ_four] at h0 ha hb
    refine ⟨x 1, ?_⟩
    intro k
    fin_cases k <;> norm_num [direction, minorRow, cross3, coeff] <;> linarith
  · norm_num [coeff, Fin.sum_univ_four] at h0 ha hb
    refine ⟨x 2, ?_⟩
    intro k
    fin_cases k <;> norm_num [direction, minorRow, cross3, coeff] <;> linarith
  · norm_num [coeff, Fin.sum_univ_four] at h0 ha hb
    refine ⟨-x 1, ?_⟩
    intro k
    fin_cases k <;> norm_num [direction, minorRow, cross3, coeff] <;> linarith
  · norm_num [coeff, Fin.sum_univ_four] at h0 ha hb
    refine ⟨x 1, ?_⟩
    intro k
    fin_cases k <;> norm_num [direction, minorRow, cross3, coeff] <;> linarith
  · norm_num [coeff, Fin.sum_univ_four] at h0 ha hb
    refine ⟨-x 2, ?_⟩
    intro k
    fin_cases k <;> norm_num [direction, minorRow, cross3, coeff] <;> linarith
  · exact (ij rfl).elim
  · norm_num [coeff, Fin.sum_univ_four] at h0 ha hb
    refine ⟨x 0, ?_⟩
    intro k
    fin_cases k <;> norm_num [direction, minorRow, cross3, coeff] <;> linarith
  · norm_num [coeff, Fin.sum_univ_four] at h0 ha hb
    refine ⟨-x 0, ?_⟩
    intro k
    fin_cases k <;> norm_num [direction, minorRow, cross3, coeff] <;> linarith
  · norm_num [coeff, Fin.sum_univ_four] at h0 ha hb
    refine ⟨-x 2, ?_⟩
    intro k
    fin_cases k <;> norm_num [direction, minorRow, cross3, coeff] <;> linarith
  · norm_num [coeff, Fin.sum_univ_four] at h0 ha hb
    refine ⟨x 0, ?_⟩
    intro k
    fin_cases k <;> norm_num [direction, minorRow, cross3, coeff] <;> linarith
  · norm_num [coeff, Fin.sum_univ_four] at h0 ha hb
    refine ⟨-x 0, ?_⟩
    intro k
    fin_cases k <;> norm_num [direction, minorRow, cross3, coeff] <;> linarith
  · norm_num [coeff, Fin.sum_univ_four] at h0 ha hb
    refine ⟨x 1, ?_⟩
    intro k
    fin_cases k <;> norm_num [direction, minorRow, cross3, coeff] <;> linarith
  · norm_num [coeff, Fin.sum_univ_four] at h0 ha hb
    refine ⟨-x 0, ?_⟩
    intro k
    fin_cases k <;> norm_num [direction, minorRow, cross3, coeff] <;> linarith
  · exact (ij rfl).elim
  · norm_num [coeff, Fin.sum_univ_four] at h0 ha hb
    refine ⟨x 0, ?_⟩
    intro k
    fin_cases k <;> norm_num [direction, minorRow, cross3, coeff] <;> linarith
  · norm_num [coeff, Fin.sum_univ_four] at h0 ha hb
    refine ⟨-x 0, ?_⟩
    intro k
    fin_cases k <;> norm_num [direction, minorRow, cross3, coeff] <;> linarith
  · norm_num [coeff, Fin.sum_univ_four] at h0 ha hb
    refine ⟨x 1, ?_⟩
    intro k
    fin_cases k <;> norm_num [direction, minorRow, cross3, coeff] <;> linarith
  · norm_num [coeff, Fin.sum_univ_four] at h0 ha hb
    refine ⟨x 0, ?_⟩
    intro k
    fin_cases k <;> norm_num [direction, minorRow, cross3, coeff] <;> linarith
  · norm_num [coeff, Fin.sum_univ_four] at h0 ha hb
    refine ⟨-x 1, ?_⟩
    intro k
    fin_cases k <;> norm_num [direction, minorRow, cross3, coeff] <;> linarith
  · norm_num [coeff, Fin.sum_univ_four] at h0 ha hb
    refine ⟨x 0, ?_⟩
    intro k
    fin_cases k <;> norm_num [direction, minorRow, cross3, coeff] <;> linarith
  · norm_num [coeff, Fin.sum_univ_four] at h0 ha hb
    refine ⟨-x 0, ?_⟩
    intro k
    fin_cases k <;> norm_num [direction, minorRow, cross3, coeff] <;> linarith
  · exact (ij rfl).elim
  · norm_num [coeff, Fin.sum_univ_four] at h0 ha hb
    refine ⟨x 0, ?_⟩
    intro k
    fin_cases k <;> norm_num [direction, minorRow, cross3, coeff] <;> linarith
  · norm_num [coeff, Fin.sum_univ_four] at h0 ha hb
    refine ⟨-x 0, ?_⟩
    intro k
    fin_cases k <;> norm_num [direction, minorRow, cross3, coeff] <;> linarith
  · norm_num [coeff, Fin.sum_univ_four] at h0 ha hb
    refine ⟨-x 1, ?_⟩
    intro k
    fin_cases k <;> norm_num [direction, minorRow, cross3, coeff] <;> linarith
  · norm_num [coeff, Fin.sum_univ_four] at h0 ha hb
    refine ⟨-x 2, ?_⟩
    intro k
    fin_cases k <;> norm_num [direction, minorRow, cross3, coeff] <;> linarith
  · norm_num [coeff, Fin.sum_univ_four] at h0 ha hb
    refine ⟨x 2, ?_⟩
    intro k
    fin_cases k <;> norm_num [direction, minorRow, cross3, coeff] <;> linarith
  · norm_num [coeff, Fin.sum_univ_four] at h0 ha hb
    refine ⟨x 0, ?_⟩
    intro k
    fin_cases k <;> norm_num [direction, minorRow, cross3, coeff] <;> linarith
  · norm_num [coeff, Fin.sum_univ_four] at h0 ha hb
    refine ⟨-x 0, ?_⟩
    intro k
    fin_cases k <;> norm_num [direction, minorRow, cross3, coeff] <;> linarith
  · exact (ij rfl).elim
  · norm_num [coeff, Fin.sum_univ_four] at h0 ha hb
    refine ⟨x 0, ?_⟩
    intro k
    fin_cases k <;> norm_num [direction, minorRow, cross3, coeff] <;> linarith
  · norm_num [coeff, Fin.sum_univ_four] at h0 ha hb
    refine ⟨-x 0, ?_⟩
    intro k
    fin_cases k <;> norm_num [direction, minorRow, cross3, coeff] <;> linarith
  · norm_num [coeff, Fin.sum_univ_four] at h0 ha hb
    refine ⟨x 1, ?_⟩
    intro k
    fin_cases k <;> norm_num [direction, minorRow, cross3, coeff] <;> linarith
  · norm_num [coeff, Fin.sum_univ_four] at h0 ha hb
    refine ⟨-x 0, ?_⟩
    intro k
    fin_cases k <;> norm_num [direction, minorRow, cross3, coeff] <;> linarith
  · norm_num [coeff, Fin.sum_univ_four] at h0 ha hb
    refine ⟨-x 1, ?_⟩
    intro k
    fin_cases k <;> norm_num [direction, minorRow, cross3, coeff] <;> linarith
  · norm_num [coeff, Fin.sum_univ_four] at h0 ha hb
    refine ⟨x 0, ?_⟩
    intro k
    fin_cases k <;> norm_num [direction, minorRow, cross3, coeff] <;> linarith
  · norm_num [coeff, Fin.sum_univ_four] at h0 ha hb
    refine ⟨-x 0, ?_⟩
    intro k
    fin_cases k <;> norm_num [direction, minorRow, cross3, coeff] <;> linarith
  · exact (ij rfl).elim
  · norm_num [coeff, Fin.sum_univ_four] at h0 ha hb
    refine ⟨x 0, ?_⟩
    intro k
    fin_cases k <;> norm_num [direction, minorRow, cross3, coeff] <;> linarith
  · norm_num [coeff, Fin.sum_univ_four] at h0 ha hb
    refine ⟨-x 1, ?_⟩
    intro k
    fin_cases k <;> norm_num [direction, minorRow, cross3, coeff] <;> linarith
  · norm_num [coeff, Fin.sum_univ_four] at h0 ha hb
    refine ⟨x 0, ?_⟩
    intro k
    fin_cases k <;> norm_num [direction, minorRow, cross3, coeff] <;> linarith
  · norm_num [coeff, Fin.sum_univ_four] at h0 ha hb
    refine ⟨-x 0, ?_⟩
    intro k
    fin_cases k <;> norm_num [direction, minorRow, cross3, coeff] <;> linarith
  · norm_num [coeff, Fin.sum_univ_four] at h0 ha hb
    refine ⟨x 1, ?_⟩
    intro k
    fin_cases k <;> norm_num [direction, minorRow, cross3, coeff] <;> linarith
  · norm_num [coeff, Fin.sum_univ_four] at h0 ha hb
    refine ⟨x 0, ?_⟩
    intro k
    fin_cases k <;> norm_num [direction, minorRow, cross3, coeff] <;> linarith
  · norm_num [coeff, Fin.sum_univ_four] at h0 ha hb
    refine ⟨-x 0, ?_⟩
    intro k
    fin_cases k <;> norm_num [direction, minorRow, cross3, coeff] <;> linarith
  · exact (ij rfl).elim
end SWSixFiniteFM
namespace SWSixFiniteFM

theorem labels_nodup (m : ℕ) : (labels m).Nodup :=
  (List.nodup_finRange _).filter _

theorem carrier_direction (m : ℕ) (many : 2 ≤ (labels m).length)
    (x y : Fin 4 → ℝ) (mass : ∑ i, (x i-y i)=0)
    (same : ∀ j ∈ labels m, form j x=form j y) :
    ∃ t : ℝ, ∀ i : Fin 4, x i-y i=t * (dir m i : ℝ) := by
  have eq (j : Fin 7) (hj : j ∈ labels m) :
      ∑ k,(coeff j k : ℝ)*(x k-y k)=0 := by
    simp only [mul_sub,Finset.sum_sub_distrib]
    change form j x - form j y = 0
    rw [same j hj,sub_self]
  rcases E : labels m with _ | ⟨i,l⟩
  · simp [E] at many
  rcases l with _|⟨j,l⟩
  · simp [E] at many
  have hij : i ≠ j := by
    have N := labels_nodup m
    rw [E] at N
    exact fun e => (List.nodup_cons.mp N).1 (by simp [e])
  have T := direction_param i j hij (fun k=>x k-y k) mass
    (eq i (by rw [E]; simp)) (eq j (by rw [E]; simp))
  simpa [dir,E] using T

theorem point_carrier_injective (m : ℕ) (many : 2 ≤ (labels m).length)
    (point : pointCarrier m = true)
    (x y : Fin 4 → ℝ) (mass : ∑ i, (x i-y i)=0)
    (same : ∀ j ∈ labels m, form j x=form j y) : x=y := by
  obtain ⟨j,hj,hN⟩ := List.any_eq_true.mp point
  have hn : dotZ (coeff j) (dir m) ≠ 0 := by simpa using hN
  obtain ⟨t, ht⟩ := carrier_direction m many x y mass same
  have e : (∑ k,(coeff j k : ℝ)*(x k-y k)) = t*(dotZ (coeff j) (dir m) : ℝ) := by
    simp_rw [ht, mul_left_comm, ←Finset.mul_sum,dotZ,Int.cast_sum,Int.cast_mul]
  have z : t * (dotZ (coeff j) (dir m) : ℝ) = 0 := by
    rw [←e]
    simp only [mul_sub,Finset.sum_sub_distrib]
    change form j x - form j y = 0
    rw [same j hj,sub_self]
  have t0 : t = 0 := (mul_eq_zero.mp z).resolve_right (by exact_mod_cast hn)
  funext k
  exact sub_eq_zero.mp (by simpa [t0] using ht k)

end SWSixFiniteFM

namespace SWSixFiniteFM
open scoped BigOperators

theorem direction_zeroSum : ∀ i j : Fin 7, ∑ k, direction i j k=0 := by decide

theorem dir_zeroSum (m : ℕ) : ∑ k, dir m k=0 := by
  rcases E : labels m with _|⟨i,l⟩
  · simp [dir,E]
  rcases l with _|⟨j,l⟩
  · simp [dir,E]
  · simp [dir,E,direction_zeroSum]

theorem coordinates_mass {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : AffineBasis (Fin 4) ℝ E) (x y : E) :
    ∑ k, (B.coord k x - B.coord k y)=0 := by
  rw [Finset.sum_sub_distrib,B.sum_coord_apply_eq_one,B.sum_coord_apply_eq_one,sub_self]

noncomputable def ray {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : AffineBasis (Fin 4) ℝ E) (m : ℕ) : E :=
  ∑ k, (dir m k : ℝ) • B k

theorem ray_norm_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : AffineBasis (Fin 4) ℝ E) (m : ℕ) (diam : ∀ k l, ‖B k-B l‖ ≤ 1) :
    ‖ray B m‖ ≤ ((∑ k, max 0 (dir m k) : ℤ) : ℝ) := by
  have hm : ∑ i, (dir m i : ℝ)=0 := by exact_mod_cast dir_zeroSum m
  have h := SWSixFiniteGeom.norm_tetrahedral_difference_le_positive_mass B (fun k=>(dir m k:ℝ)) hm diam
  simp only [ray, Int.cast_sum, Int.cast_max, Int.cast_zero]
  simp_rw [max_comm (0:ℝ)]
  exact h

theorem form_ray (m : ℕ) (i : Fin 7) (t : ℝ) (x y : Fin 4 → ℝ)
    (h : ∀ k, x k-y k=t * (dir m k : ℝ)) :
    form i x - form i y = t*(dotZ (coeff i) (dir m) : ℝ) := by
  calc
    _ = ∑ k,(coeff i k : ℝ)*(x k-y k) := by simp [form,mul_sub,Finset.sum_sub_distrib]
    _ = _ := by simp_rw [h,mul_left_comm, ←Finset.mul_sum,dotZ,Int.cast_sum,Int.cast_mul]

theorem on_carrier_ray {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : AffineBasis (Fin 4) ℝ E) (m : ℕ) (many : 2 ≤ (labels m).length)
    (x y : E)
    (same : ∀ j ∈ labels m, form j (fun k=>B.coord k x)=form j (fun k=>B.coord k y)) :
    ∃ t : ℝ, (∀ k, B.coord k x-B.coord k y=t*(dir m k:ℝ)) ∧ x-y=t • ray B m := by
  obtain ⟨t,ht⟩ := carrier_direction m many _ _ (coordinates_mass B x y) same
  refine ⟨t,ht,?_⟩
  rw [← SWSixAffine.coordinate_difference_rep B x y]
  simp_rw [ht,mul_smul,←Finset.smul_sum,ray]

theorem carrier_probed_at_most_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : AffineBasis (Fin 4) ℝ E) (m : ℕ) (many : 2 ≤ (labels m).length)
    (x y z : E) (r : ℝ) (i : Fin 7) (diam : ∀ k l, ‖B k-B l‖≤1)
    (same : ∀ j ∈ labels m, form j (fun k=>B.coord k x)=form j (fun k=>B.coord k y))
    (capacity : (∑ k,max 0 (dir m k)) = |dotZ (coeff i) (dir m)|)
    (lip : ∀ a b, |form i (fun k=>B.coord k a)-form i (fun k=>B.coord k b)|≤‖a-b‖)
    (xy : ‖x-y‖=r) (xz : ‖x-z‖≤r) (yz : ‖y-z‖≤r)
    (side : let f := fun a=>form i (fun k=>B.coord k a)
            (f z < f x ∧ f z < f y) ∨ (f x < f z ∧ f y < f z)) : False := by
  let f := fun a=>form i (fun k=>B.coord k a)
  have ax := abs_le.mp ((lip x z).trans xz)
  have ay := abs_le.mp ((lip y z).trans yz)
  change (f z < f x ∧ f z < f y) ∨ (f x < f z ∧ f y < f z) at side
  have near : |f x-f y|<r := by
    rw [abs_lt]
    rcases side with h|h <;> constructor <;> linarith [h.1,h.2,ax.1,ax.2,ay.1,ay.2]
  obtain ⟨t,ht,rayEq⟩ := on_carrier_ray B m many x y same
  have fe : f x-f y=t*(dotZ (coeff i) (dir m):ℝ) := form_ray _ _ _ _ _ ht
  have nb := ray_norm_bound B m diam
  rw [capacity,Int.cast_abs] at nb
  have cmp : ‖x-y‖≤|f x-f y| := by
    rw [rayEq,norm_smul,Real.norm_eq_abs,fe,abs_mul]
    exact mul_le_mul_of_nonneg_left nb (abs_nonneg _)
  linarith

end SWSixFiniteFM

namespace SWSixFiniteFM
open scoped BigOperators

theorem bit_of_mask_subset {m a k : ℕ} (sub : m &&& a=m)
    (hm : m.testBit k=true) : a.testBit k=true := by
  have h := congrArg (fun t : ℕ => t.testBit k) sub
  simpa [hm] using h

theorem mem_labels {m : ℕ} {i : Fin 7} : i ∈ labels m ↔ m.testBit i.val=true := by
  simp [labels]

theorem level_cases (o : ℕ) (s : Bool) (i : Fin 7) :
    level o s i = 0 ∨ level o s i = 1 := by
  unfold level
  split_ifs <;> simp

theorem actual_fiber_capacity
    {E : Type*} [DecidableEq E] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Finset E) (B : AffineBasis (Fin 4) ℝ E) (diam : ∀ k l, ‖B k-B l‖ ≤ 1)
    (a o : ℕ) (s : Bool) (r : ℝ) (pos : 0<r)
    (mask : E → ℕ) (fam : List ℕ) (nodup : fam.Nodup)
    (famDesc : ∀ m, m ∈ fam ↔ m ∈ P.image mask)
    (short : ∀ x ∈ P, ∀ y ∈ P, x≠y → ‖x-y‖=r)
    (maskSub : ∀ x ∈ P, mask x &&& a=mask x)
    (view : ∀ x ∈ P, ∀ i : Fin 7, a.testBit i.val=true →
         if (mask x).testBit i.val then form i (fun k=>B.coord k x)=level o s i
         else 0<form i (fun k=>B.coord k x) ∧ form i (fun k=>B.coord k x)<1)
    (lip : ∀ i : Fin 7, a.testBit i.val=true → ∀ x y,
       |form i (fun k=>B.coord k x)-form i (fun k=>B.coord k y)|≤‖x-y‖)
    (m : ℕ) (mf : m ∈ fam) (many : 2 ≤ (labels m).length) :
    (P.filter fun x => mask x=m).card ≤ cap fam m := by
  classical
  let L := P.filter fun x => m &&& mask x=m
  let X := P.filter fun x => mask x=m
  have XS : X ⊆ L := by
    intro x hx
    obtain ⟨hp,hx⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hp,by simp [hx]⟩
  have Lv (x y : E) (hx : x ∈ L) (hy : y ∈ L) :
      ∀ j ∈ labels m, form j (fun k=>B.coord k x)=form j (fun k=>B.coord k y) := by
    obtain ⟨hxp,hmx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyp,hmy⟩ := Finset.mem_filter.mp hy
    intro j hj
    have b0 := mem_labels.mp hj
    have bx := bit_of_mask_subset hmx b0
    have byy := bit_of_mask_subset hmy b0
    have ba := bit_of_mask_subset (maskSub x hxp) bx
    have vx : form j (fun k=>B.coord k x)=level o s j := by simpa [bx] using view x hxp j ba
    have vy : form j (fun k=>B.coord k y)=level o s j := by simpa [byy] using view y hyp j ba
    exact vx.trans vy.symm
  unfold cap
  split
  next point =>
    apply Finset.card_le_one.mpr
    intro x hx y hy
    apply B.ext_elem
    have e := point_carrier_injective m many point _ _ (coordinates_mass B x y) (Lv x y (XS hx) (XS hy))
    exact fun i => congrFun e i
  next lineOnly =>
    have LC : L.card ≤ 2 :=
      SWSixFiniteGeom.line_equidistant_card_le_two L (ray B m) r pos
        (fun x hx y hy => short x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1)
        (fun x hx y hy => by
          obtain ⟨t,_,e⟩ := on_carrier_ray B m many x y (Lv x y hx hy)
          exact ⟨t,e⟩)
    apply le_min
    · split
      next H =>
        apply Finset.card_le_one.mpr
        intro x hx y hy
        by_contra hd
        obtain ⟨i,hi,hiN⟩ := List.any_eq_true.mp H
        have hm : m.testBit i.val = true → (fam.foldl (· ||| ·) 0).testBit i.val=true := by
          intro hh
          exact (SWSixBitSet.fold_testBit fam id 0 i.val).mpr (Or.inr ⟨m,mf,hh⟩)
        have hu := mem_labels.mp hi
        simp only [Nat.testBit_xor] at hu
        have mb : m.testBit i.val=false := by
          cases e : m.testBit i.val
          · rfl
          · have w := hm e
            simp [w,e] at hu
        have ub : (fam.foldl (· ||| ·) 0).testBit i.val=true := by simpa [mb] using hu
        obtain ⟨j,hjf,jb⟩ := (SWSixBitSet.fold_testBit fam id 0 i.val).mp ub |>.resolve_left (by simp)
        obtain ⟨z,hz,hzm⟩ := Finset.mem_image.mp ((famDesc _).mp hjf)
        have zb : (mask z).testBit i.val=true := by simpa [hzm] using jb
        have ba := bit_of_mask_subset (maskSub z hz) zb
        let f (w : E) := form i (fun k=>B.coord k w)
        have eqZ : f z=level o s i := by simpa [f,zb] using view z hz i ba
        obtain ⟨hxp,hxm⟩ := Finset.mem_filter.mp hx
        obtain ⟨hyp,hym⟩ := Finset.mem_filter.mp hy
        have xI : 0<f x ∧ f x<1 := by simpa [f,hxm,mb] using view x hxp i ba
        have yI : 0<f y ∧ f y<1 := by simpa [f,hym,mb] using view y hyp i ba
        have side : (f z<f x ∧ f z<f y) ∨ (f x<f z ∧ f y<f z) := by
          rcases level_cases o s i with e|e <;> simp [eqZ,e,xI.1,xI.2,yI.1,yI.2]
        exact carrier_probed_at_most_one B m many x y z r i diam (Lv x y (XS hx) (XS hy))
          (beq_iff_eq.mp hiN).symm (lip i ba) (short x hxp y hyp hd)
          (by by_cases q : x=z <;> simp [q,pos.le,short x hxp z hz])
          (by by_cases q : y=z <;> simp [q,pos.le,short y hyp z hz]) side
      next H => exact (Finset.card_le_card XS).trans LC
    · have e : fam.toFinset=P.image mask := by ext k; simpa [famDesc]
      have h := SWSixFiniteGeom.carrier_card_with_more_specific_points P mask m pointCarrier LC
      have elen : (fam.filter fun n => n != m && (m &&& n == m) && pointCarrier n).length =
          ((P.image mask).filter fun j => j≠m ∧ m &&& j=m ∧ pointCarrier j=true).card := by
        symm
        calc
          _ = ((fam.filter fun n => n != m && (m &&& n == m) && pointCarrier n).toFinset).card := by
            congr 1
            ext k
            simp [←e,Bool.and_eq_true,and_assoc]
          _ = _ := List.toFinset_card_of_nodup (nodup.filter _)
      rw [elen]
      exact h

end SWSixFiniteFM

namespace SWSixFiniteFM

def encode (p : Fin 7 → Bool) : ℕ :=
  ((List.finRange 7).filter p).foldl (fun n i => n ||| (1 <<< i.val)) 0

theorem encode_bit (p : Fin 7 → Bool) (i : Fin 7) :
    (encode p).testBit i.val=p i := by
  unfold encode
  have h := SWSixBitSet.fold_testBit ((List.finRange 7).filter p) (fun j => 1 <<< j.val) 0 i.val
  simp only [Nat.zero_testBit,Bool.false_eq_true,false_or,SWSixBitSet.bit_single,
    beq_iff_eq,List.mem_filter,List.mem_finRange,true_and] at h
  have h' : ((List.foldl (fun n j => n ||| 1 <<< j.val) 0
      (List.filter p (List.finRange 7))).testBit i.val=true) ↔ p i=true := by
    rw [h]
    constructor
    · rintro ⟨j,jm,eq⟩
      rwa [Fin.ext eq] at jm
    · intro q
      exact ⟨i,q,rfl⟩
  exact Bool.eq_iff_iff.mpr h'

theorem encode_outside (p : Fin 7 → Bool) (k : ℕ) (h : 7≤k) :
    (encode p).testBit k=false := by
  cases H : (encode p).testBit k
  · rfl
  · obtain ⟨j,-,e⟩ := (SWSixBitSet.fold_testBit ((List.finRange 7).filter p) (fun j => 1 <<< j.val) 0 k).mp H |>.resolve_left (by simp)
    have n : j.val=k := by
      rw [SWSixBitSet.bit_single] at e
      exact beq_iff_eq.mp e
    omega

theorem encode_lt (p : Fin 7 → Bool) : encode p < 128 := by
  have h : encode p >>> 7 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro n
    rw [Nat.testBit_shiftRight, Nat.zero_testBit]
    exact encode_outside p _ (by omega)
  rw [Nat.shiftRight_eq_div_pow] at h
  omega

theorem encode_and_subset (p q : Fin 7→Bool) (s : ∀ i, p i=true → q i=true) :
    encode p &&& encode q=encode p := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  by_cases hk : k<7
  · have e (f : Fin 7→Bool) := encode_bit f ⟨k,hk⟩
    rw [e p,e q]
    cases c : p ⟨k,hk⟩
    · rfl
    · rw [s _ c]
      rfl
  · rw [encode_outside p _ (by omega)]
    rfl

theorem fold_intersection_empty (fam : List ℕ)
    (h : ∀ i : Fin 7, ∃ m ∈ fam, m.testBit i.val=false) :
    fam.foldl (· &&& ·) 127 = 0 := by
  have aux (l : List ℕ) (a k : ℕ) :
      (l.foldl (· &&& ·) a).testBit k=true ↔ a.testBit k=true ∧ ∀ m∈l,m.testBit k=true := by
    induction l generalizing a with
    | nil => simp
    | cons b l ih =>
      simp only [List.foldl_cons,ih,Nat.testBit_and,Bool.and_eq_true,List.forall_mem_cons, and_assoc]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.zero_testBit]
  cases e : (fam.foldl (· &&& ·) 127).testBit k
  · rfl
  · have eq := (aux fam 127 k).mp e
    by_cases hk : k<7
    · obtain ⟨m,hm,hf⟩ := h ⟨k,hk⟩
      change m.testBit k=false at hf
      have z := eq.2 m hm
      rw [hf] at z
      contradiction
    · have f : (127:ℕ).testBit k=false := by
        rw [Nat.testBit,Nat.shiftRight_eq_div_pow]
        have le : 2^7 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
        have lt : 127<2^k := Nat.lt_of_lt_of_le (by norm_num) le
        rw [Nat.div_eq_of_lt lt]
        rfl
      simp [f] at eq

end SWSixFiniteFM

namespace SWSixFiniteFM
open scoped BigOperators

noncomputable def familyOf {E : Type*} (P : Finset E) (mask : E → ℕ) : List ℕ :=
  (List.range 128).filter fun t => t ∈ P.image mask

theorem familyOf_mem {E : Type*} (P : Finset E) (mask : E → ℕ)
    (h : ∀ x ∈ P, mask x<128) (m : ℕ) :
    m ∈ familyOf P mask ↔ m ∈ P.image mask := by
  simp only [familyOf,List.mem_filter,List.mem_range,decide_eq_true_eq,and_iff_right_iff_imp]
  intro z
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp z
  exact h x hx

theorem actual_family_mem_viable
    {E : Type*} [DecidableEq E] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Finset E) (B : AffineBasis (Fin 4) ℝ E) (diam : ∀ k l, ‖B k-B l‖ ≤ 1)
    (a o : ℕ) (s : Bool) (r : ℝ) (pos : 0<r)
    (mask : E → ℕ) (large : 5 ≤ P.card)
    (short : ∀ x ∈ P, ∀ y ∈ P, x≠y → ‖x-y‖=r)
    (maskSub : ∀ x ∈ P, mask x &&& a=mask x)
    (maskBound : ∀ x ∈ P, mask x<128)
    (many : ∀ x ∈ P, 2 ≤ (labels (mask x)).length)
    (noCommon : ∀ i : Fin 7, ∃ x ∈ P, (mask x).testBit i.val=false)
    (view : ∀ x ∈ P, ∀ i : Fin 7, a.testBit i.val=true →
         if (mask x).testBit i.val then form i (fun k=>B.coord k x)=level o s i
         else 0<form i (fun k=>B.coord k x) ∧ form i (fun k=>B.coord k x)<1)
    (lip : ∀ i : Fin 7, a.testBit i.val=true → ∀ x y,
       |form i (fun k=>B.coord k x)-form i (fun k=>B.coord k y)|≤‖x-y‖) :
    familyOf P mask ∈ viable a o s := by
  classical
  let F := familyOf P mask
  have D : ∀ m, m ∈ F ↔ m ∈ P.image mask := familyOf_mem _ _ maskBound
  have N : F.Nodup := (List.nodup_range).filter _
  have capSum := card_fiber_sum_bound mask P F.toFinset (cap F)
    (fun x hx => List.mem_toFinset.mpr ((D _).mpr (Finset.mem_image_of_mem _ hx)))
    (fun m hm =>
      have mf := List.mem_toFinset.mp hm
      have ⟨x,hx,xe⟩ := Finset.mem_image.mp ((D _).mp mf)
      actual_fiber_capacity P B diam a o s r pos mask F N D short maskSub view lip m mf
        (xe ▸ many x hx))
  rw [List.sum_toFinset _ N] at capSum
  have none : F.foldl (· &&& ·) 127 = 0 := by
    apply fold_intersection_empty
    intro i
    obtain ⟨x,hx,e⟩ := noCommon i
    exact ⟨mask x,(D _).mpr (Finset.mem_image_of_mem _ hx),e⟩
  have OK (x : E) (hx : x∈P) : maskOK a o s (mask x)=true :=
    maskOK_of_point a o s (mask x) (fun i=>B.coord i x) (maskSub x hx) (many x hx)
      (B.sum_coord_apply_eq_one x) (view x hx)
  have eq : F = ((List.range 128).filter (maskOK a o s)).filter
      (fun m => m ∈ P.image mask) := by
    unfold F familyOf
    rw [List.filter_filter]
    apply List.filter_congr
    intro m hm
    by_cases g : m ∈ P.image mask
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp g
      simp [g,OK x hx]
    · simp [g]
  change F ∈ viable a o s
  unfold viable
  apply List.mem_filter.mpr
  refine ⟨?_,by simp [none,large.trans capSum]⟩
  rw [eq]
  exact filter_mem_subsets _ _

end SWSixFiniteFM

namespace SWSixFiniteFM

theorem form_eq_coeff_at_vertex {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : AffineBasis (Fin 4) ℝ E) (i : Fin 7) (j : Fin 4) :
    form i (fun k=>B.coord k (B j))=coeff i j := by
  simp [form,AffineBasis.coord_apply, mul_ite]

theorem slab_has_two_anchor_vertices : ∀ i : Fin 7,
    ∃ j k : Fin 4, coeff i j=0 ∧ coeff i k=1 := by decide

theorem unequal_endpoints_in_class {E : Type*} [NormedAddCommGroup E]
    (P : Finset E) (r : ℝ) (small : r<1) (f : E→ℝ)
    (lip : ∀ x y, |f x-f y| ≤ ‖x-y‖)
    (short : ∀ x∈P,∀ y∈P, x≠y → ‖x-y‖=r)
    {x y : E} (hx : x∈P) (hy : y∈P) (cx : f x=0) (cy : f y=1) : False := by
  have ne : x≠y := by intro e; rw [e,cy] at cx; norm_num at cx
  have h := lip x y
  rw [cx,cy,short _ hx _ hy ne] at h
  norm_num at h
  linarith

theorem labels_two_of_cross_intersection (m : ℕ) {α : Type*} (P:Finset α) (masks : α→ℕ)
    (N : P.Nonempty)
    (avoid : ∀ i : Fin 7, ∃ y∈P,(masks y).testBit i.val=false)
    (cross : ∀ y∈P, ∃ i : Fin 7, m.testBit i.val=true ∧ (masks y).testBit i.val=true) :
    2 ≤ (labels m).length := by
  obtain ⟨y,hy⟩ := N
  obtain ⟨i,im,_⟩ := cross y hy
  obtain ⟨z,hz,iz⟩ := avoid i
  obtain ⟨j,jm,jz⟩ := cross z hz
  have ne : i≠j := by intro a; rw [← a,iz] at jz; contradiction
  rw [← List.toFinset_card_of_nodup (labels_nodup m)]
  exact Finset.one_lt_card.mpr ⟨i,by simpa [mem_labels],j,by simpa [mem_labels],ne⟩

theorem no_paired_slab_families
    {E : Type*} [DecidableEq E] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : AffineBasis (Fin 4) ℝ E) (diam : ∀ j k, ‖B j-B k‖≤1)
    (P Q : Finset E) (pL : 5≤P.card) (qL : 5≤Q.card)
    (r : ℝ) (pos : 0<r)
    (ps : ∀ x∈P, ∀ y∈P, x≠y → ‖x-y‖=r)
    (qs : ∀ x∈Q, ∀ y∈Q, x≠y → ‖x-y‖=r)
    (a o : ℕ) (ha : a<128) (ho : o<8) (orientation : o &&& (a >>> 4) = o)
    (p q : E→ℕ)
    (pSub : ∀ x∈P,p x &&& a = p x) (qSub : ∀ x∈Q,q x &&& a = q x)
    (pBd : ∀ x∈P,p x<128) (qBd : ∀ x∈Q,q x<128)
    (pNo : ∀ i : Fin 7,∃ x∈P,(p x).testBit i.val=false)
    (qNo : ∀ i : Fin 7,∃ x∈Q,(q x).testBit i.val=false)
    (pV : ∀ x∈P, ∀ i : Fin 7,a.testBit i.val=true →
      if (p x).testBit i.val then form i (fun j=>B.coord j x)=level o false i
      else 0<form i (fun j=>B.coord j x) ∧ form i (fun j=>B.coord j x)<1)
    (qV : ∀ x∈Q, ∀ i : Fin 7,a.testBit i.val=true →
      if (q x).testBit i.val then form i (fun j=>B.coord j x)=level o true i
      else 0<form i (fun j=>B.coord j x) ∧ form i (fun j=>B.coord j x)<1)
    (lip : ∀ i : Fin 7,a.testBit i.val=true → ∀ x y,
      |form i (fun j=>B.coord j x)-form i (fun j=>B.coord j y)|≤‖x-y‖)
    (cross : ∀ x∈P,∀ y∈Q,∃ i : Fin 7,(p x).testBit i.val=true ∧ (q y).testBit i.val=true) :
    False := by
  have np : P.Nonempty := Finset.card_pos.mp (by omega)
  have nq : Q.Nonempty := Finset.card_pos.mp (by omega)
  have pm (x) (hx : x∈P) : 2≤(labels (p x)).length :=
    labels_two_of_cross_intersection _ _ _ nq qNo (cross x hx)
  have qm (y) (hy : y∈Q) : 2≤(labels (q y)).length :=
    labels_two_of_cross_intersection _ _ _ np pNo (fun x hx => by
      obtain ⟨i,ip,iq⟩ := cross x hx y hy
      exact ⟨i,iq,ip⟩)
  have pv := actual_family_mem_viable P B diam a o false r pos p pL ps pSub pBd pm pNo pV lip
  have qv := actual_family_mem_viable Q B diam a o true r pos q qL qs qSub qBd qm qNo qV lip
  apply no_compatible_masks ha ho orientation pv qv
  intro m hm n hn zero
  obtain ⟨x,hx,hxm⟩ := Finset.mem_image.mp ((familyOf_mem _ _ pBd _).mp hm)
  obtain ⟨y,hy,hyn⟩ := Finset.mem_image.mp ((familyOf_mem _ _ qBd _).mp hn)
  obtain ⟨i,ip,iq⟩ := cross x hx y hy
  have z := congrArg (fun t : ℕ=>t.testBit i.val) zero
  simp [Nat.testBit_and,←hxm,←hyn,ip,iq] at z

end SWSixFiniteFM

namespace SWSixFiniteFM

def Endpoints (i : Fin 7) (x y : ℝ) : Prop :=
  if i.val<4 then x=1 ∧ y=1 else (x=0 ∧ y=1) ∨ (x=1 ∧ y=0)

theorem typed_slab_obstruction
    {E : Type*} [DecidableEq E] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : AffineBasis (Fin 4) ℝ E) (diam : ∀ j k, ‖B j-B k‖≤1)
    (C : Bool → Finset E) (large : ∀ s, 5≤(C s).card)
    (r : ℝ) (pos : 0<r) (small : r<1)
    (short : ∀ s,∀ x∈C s, ∀ y∈C s, x≠y → ‖x-y‖=r)
    (anchor : ∀ s,∀ x∈C s, ∀ i, ‖x-B i‖≤1)
    (moves : ∀ s, ∀ i : Fin 7, ∀ t : ℝ, ∃ x∈C s,
      form i (fun j=>B.coord j x)≠t)
    (cross : ∀ x∈C false, ∀ y∈C true, ∃ i : Fin 7,
      Endpoints i (form i (fun j=>B.coord j x)) (form i (fun j=>B.coord j y)) ∧
      (∀ a b : E, |form i (fun j=>B.coord j a)-form i (fun j=>B.coord j b)| ≤ ‖a-b‖)) :
    False := by
  classical
  let f (i : Fin 7) (x : E) := form i (fun j=>B.coord j x)
  let L (i : Fin 7) := ∀ x y : E, |f i x-f i y| ≤ ‖x-y‖
  let T (i : Fin 7) := L i ∧ ∃ x∈C false,∃ y∈C true, Endpoints i (f i x) (f i y)
  let e (i : Fin 7) := ∃ x∈C false,f i x=1
  let a := encode (fun i=>decide (T i))
  let o₀ := encode (fun i=>decide (e i)) >>> 4
  let o := o₀ &&& (a >>> 4)
  have ah : a<128 := encode_lt _
  have oh : o<8 := by
    have e0 := encode_lt (fun i=>decide (e i))
    have oo : o₀<8 := by dsimp [o₀]; rw [Nat.shiftRight_eq_div_pow]; norm_num; omega
    exact lt_of_le_of_lt Nat.and_le_left oo
  have orient : o &&& (a >>> 4)=o := by rw [show o=o₀ &&& (a >>> 4) from rfl, Nat.and_assoc, Nat.and_self]
  have tr (i : Fin 7) : a.testBit i.val=true ↔ T i := by
    change (encode _).testBit i.val=true ↔ _
    rw [encode_bit]
    simp
  have ori (i : Fin 7) (i4 : 4 ≤ i.val) (ti : T i) :
      o.testBit (i.val-4)=decide (e i) := by
    dsimp [o,o₀]
    rw [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
      show 4+(i.val-4)=i.val by omega,encode_bit,(tr i).mpr ti,Bool.and_true]
  have closed01 (i : Fin 7) (ti : T i) (s : Bool) (x : E) (hx : x∈C s) :
      0≤f i x ∧ f i x≤1 := by
    obtain ⟨u,v,uz,vo⟩ := slab_has_two_anchor_vertices i
    have eqU : f i (B u)=0 := by simp [f,form_eq_coeff_at_vertex,uz]
    have eqV : f i (B v)=1 := by simp [f,form_eq_coeff_at_vertex,vo]
    have h1 := (ti.1 x (B u)).trans (anchor s x hx u)
    have h2 := (ti.1 x (B v)).trans (anchor s x hx v)
    rw [eqU] at h1
    rw [eqV] at h2
    exact ⟨by linarith [(abs_le.mp h2).1],by linarith [(abs_le.mp h1).2]⟩
  have witness (i : Fin 7) (ti : T i) (s : Bool) : ∃ x∈C s, f i x=level o s i := by
    obtain ⟨x,hx,y,hy,h⟩ := ti.2
    by_cases i4 : i.val<4
    · simp only [Endpoints,i4,ite_true] at h
      cases s
      · exact ⟨x,hx,by simpa [level,i4] using h.1⟩
      · exact ⟨y,hy,by simpa [level,i4] using h.2⟩
    · simp only [Endpoints,i4,ite_false] at h
      have io := ori i (by omega) ti
      rcases h with h|h
      · have ne : ¬ e i := by
          rintro ⟨z,hz,hz1⟩
          exact unequal_endpoints_in_class _ r small (f i) ti.1 (short false) hx hz h.1 hz1
        rw [decide_eq_false ne] at io
        cases s
        · exact ⟨x,hx,by simpa [level,i4,io] using h.1⟩
        · exact ⟨y,hy,by simpa [level,i4,io] using h.2⟩
      · have ee : e i := ⟨x,hx,h.1⟩
        rw [decide_eq_true ee] at io
        cases s
        · exact ⟨x,hx,by simpa [level,i4,io] using h.1⟩
        · exact ⟨y,hy,by simpa [level,i4,io] using h.2⟩
  have noOpp (i : Fin 7) (ti : T i) (s : Bool) (x : E) (hx : x∈C s) :
      (f i x=0 ∨ f i x=1) → f i x=level o s i := by
    intro edge
    obtain ⟨z,hz,zc⟩ := witness i ti s
    rcases level_cases o s i with h|h <;> rw [h] at zc ⊢ <;> norm_num at zc ⊢
    · rcases edge with e0|e1
      · exact e0
      · exact (unequal_endpoints_in_class _ r small (f i) ti.1 (short s) hz hx zc e1).elim
    · rcases edge with e0|e1
      · exact (unequal_endpoints_in_class _ r small (f i) ti.1 (short s) hx hz e0 zc).elim
      · exact e1
  let m (s : Bool) (x : E) := encode (fun i=>decide (T i ∧ f i x=level o s i))
  have mbit (s : Bool) (x : E) (i : Fin 7) :
      (m s x).testBit i.val=true ↔ T i ∧ f i x=level o s i := by
    dsimp [m]
    rw [encode_bit]
    simp
  have ms (s : Bool) (x : E) : m s x &&& a=m s x := by
    apply encode_and_subset
    intro i h
    exact decide_eq_true (decide_eq_true_eq.mp h).1
  have mn (s : Bool) (i : Fin 7) : ∃ x∈C s,(m s x).testBit i.val=false := by
    obtain ⟨x,hx,h⟩ := moves s i (level o s i)
    refine ⟨x,hx,?_⟩
    cases eq : (m s x).testBit i.val
    · rfl
    · exact (h ((mbit s x i).mp eq).2).elim
  have mv (s : Bool) (x : E) (hx : x∈C s) (i : Fin 7) (hi : a.testBit i.val=true) :
    if (m s x).testBit i.val then f i x=level o s i else 0<f i x ∧ f i x<1 := by
    have ti := (tr i).mp hi
    split
    next hb => exact ((mbit s x i).mp hb).2
    next hb =>
      have h := closed01 i ti s x hx
      constructor <;> by_contra! h0
      · exact hb ((mbit s x i).mpr ⟨ti,noOpp i ti s x hx (Or.inl (le_antisymm h0 h.1))⟩)
      · exact hb ((mbit s x i).mpr ⟨ti,noOpp i ti s x hx (Or.inr (le_antisymm h.2 h0))⟩)
  have cp (x : E) (hx : x∈C false) (y : E) (hy : y∈C true) :
    ∃ i : Fin 7, (m false x).testBit i.val=true ∧ (m true y).testBit i.val=true := by
    obtain ⟨i,he,hl⟩ := cross x hx y hy
    have ti : T i := ⟨hl,x,hx,y,hy,he⟩
    have ed : (f i x=0 ∨ f i x=1) ∧ (f i y=0 ∨ f i y=1) := by
      unfold Endpoints at he
      split at he
      · exact ⟨Or.inr he.1,Or.inr he.2⟩
      · rcases he with h|h
        · exact ⟨Or.inl h.1,Or.inr h.2⟩
        · exact ⟨Or.inr h.1,Or.inl h.2⟩
    exact ⟨i,(mbit _ _ _).mpr ⟨ti,noOpp i ti false x hx ed.1⟩,
      (mbit _ _ _).mpr ⟨ti,noOpp i ti true y hy ed.2⟩⟩
  exact no_paired_slab_families B diam _ _ (large false) (large true) r pos
    (short false) (short true) a o ah oh orient (m false) (m true)
    (fun x _=>ms false x) (fun x _=>ms true x)
    (fun x _=>encode_lt _) (fun x _=>encode_lt _)
    (mn false) (mn true) (mv false) (mv true) (fun i hi=>(tr i).mp hi |>.1) cp

end SWSixFiniteFM

namespace SWSixFiniteFM
open scoped BigOperators

noncomputable def slabLin {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : AffineBasis (Fin 4) ℝ E) (i : Fin 7) : E →ₗ[ℝ] ℝ :=
  ∑ j, (coeff i j : ℝ) • (B.coord j).linear

theorem slabLin_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : AffineBasis (Fin 4) ℝ E) (i : Fin 7) (x y : E) :
    slabLin B i (x-y)=form i (fun j=>B.coord j x)-form i (fun j=>B.coord j y) := by
  unfold slabLin form
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,←Finset.sum_sub_distrib,mul_sub]
  apply Finset.sum_congr rfl
  intro j hj
  have h := (B.coord j).linear_apply_vsub x y
  change (B.coord j).linear (x-y) = B.coord j x-B.coord j y at h
  rw [h,mul_sub]

theorem short_class_moves_every_tetra_slab
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Finset E} (large : 5≤P.card) (B : AffineBasis (Fin 4) ℝ E)
    (dim : Module.finrank ℝ E=3) (r : ℝ) (pos : 0<r)
    (short : ∀ x∈P,∀ y∈P,x≠y → ‖x-y‖=r)
    (i : Fin 7) (t : ℝ) : ∃ x∈P, form i (fun j=>B.coord j x) ≠ t := by
  classical
  by_contra! all
  obtain ⟨j,k,j0,k1⟩ := slab_has_two_anchor_vertices i
  let g := slabLin B i
  have normed : g (B k-B j)=1 := by
    change slabLin B i (B k-B j)=1
    rw [slabLin_sub,form_eq_coeff_at_vertex,form_eq_coeff_at_vertex,j0,k1]
    norm_num
  have gr : Function.Surjective g := fun s=>⟨s • (B k-B j),by rw [map_smul,normed,smul_eq_mul,mul_one]⟩
  have rg : Module.finrank ℝ g.range=1 := by
    rw [LinearMap.range_eq_top.mpr gr,finrank_top,Module.finrank_self]
  have rk : Module.finrank ℝ g.ker≤2 := by
    have equal := g.finrank_range_add_finrank_ker
    omega
  obtain ⟨x0,hx0⟩ := (Finset.card_pos.mp (by omega : 0<P.card))
  let Y (x : ↥P) : g.ker := ⟨x.val-x0,by
    change slabLin B i (x.val-x0)=0
    rw [slabLin_sub,all x.val x.property,all x0 hx0,sub_self]⟩
  have hY (x y : ↥P) (ne : x≠y) : ‖Y x-Y y‖=r := by
    change ‖(x.val-x0)-(y.val-x0)‖=r
    rw [show (x.val-x0)-(y.val-x0)=x.val-y.val by abel]
    exact short _ x.property _ y.property (Subtype.val_injective.ne ne)
  have cap := TruthMines.FewDistances.LargeRatio.SWSixGeometry.planar_equilateral_card_le_four rk Y r pos hY
  simp at cap
  omega

end SWSixFiniteFM

namespace SWSixFiniteFM

def pairTransversal {E : Type*} (B : Fin 4→E) (x y : E) : Fin 6→E :=
  Fin.append B ![x,y]

def Reflective {E : Type*} [AddCommGroup E] (P : Fin 6→E) : Prop :=
  ∃ α β : Fin 3 → Fin 6, Function.Injective α ∧ Function.Injective β ∧
    (∀ i j, α i≠β j) ∧ ∃ c : E, ∀ i, P (α i)+P (β i)=c

theorem pairTransversal_unit
    {E : Type*} [NormedAddCommGroup E] (B : Fin 4→E) (x y : E)
    (U : ∀ i j, i≠j → ‖B i-B j‖=1)
    (X : ∀ i, ‖x-B i‖=1) (Y : ∀ i, ‖y-B i‖=1) (XY : ‖x-y‖=1) :
    ∀ i j, i≠j → ‖pairTransversal B x y i-pairTransversal B x y j‖=1 := by
  intro i
  refine Fin.addCases (m:=4) (n:=2) (fun a => ?_) (fun a => ?_) i
  · intro j
    refine Fin.addCases (m:=4) (n:=2) (fun b => ?_) (fun b => ?_) j
    · intro ne
      have d : a≠b := fun e=>ne (congrArg (Fin.castAdd 2) e)
      simpa [pairTransversal] using U a b d
    · intro ne
      rw [pairTransversal,Fin.append_left,Fin.append_right,norm_sub_rev]
      fin_cases b <;> simp [X,Y]
  · intro j
    refine Fin.addCases (m:=4) (n:=2) (fun b => ?_) (fun b => ?_) j
    · intro ne
      rw [pairTransversal,Fin.append_right,Fin.append_left]
      fin_cases a <;> simp [X,Y]
    · intro ne
      have d : a≠b := fun e=>ne (congrArg (Fin.natAdd 4) e)
      rw [pairTransversal,Fin.append_right,Fin.append_right]
      fin_cases a <;> fin_cases b <;> (first | contradiction | simpa [norm_sub_rev] using XY | simpa using XY)

theorem nonreflective_pairs_impossible
    {E : Type*} [DecidableEq E] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3)
    (B : AffineBasis (Fin 4) ℝ E)
    (BU : ∀ i j,i≠j→‖B i-B j‖=1)
    (C : Bool→Finset E) (large : ∀ s,5≤(C s).card)
    (r : ℝ) (pos : 0<r) (small : r<1)
    (short : ∀ s,∀ x∈C s,∀ y∈C s,x≠y→‖x-y‖=r)
    (anchor : ∀ s,∀ x∈C s,∀ i,‖x-B i‖=1)
    (cross : ∀ x∈C false,∀ y∈C true,‖x-y‖=1)
    (nr : ∀ x∈C false,∀ y∈C true, ¬ Reflective (pairTransversal B x y)) :
    False := by
  have Bdiam (i j : Fin 4) : ‖B i-B j‖≤1 := by
    by_cases h : i=j
    · simp [h]
    · exact (BU i j h).le
  apply typed_slab_obstruction B Bdiam C large r pos small short (fun s x hx i=>(anchor s x hx i).le)
  · intro s i t
    exact short_class_moves_every_tetra_slab (large s) B dim r pos (short s) i t
  · intro x hx y hy
    let Z := pairTransversal B x y
    have ZU := pairTransversal_unit B x y BU (anchor false x hx) (anchor true y hy) (cross x hx y hy)
    rcases TruthMines.FewDistances.LargeRatio.SWSixGeometry.six_equilateral_support_or_octa dim Z ZU with w|w
    · obtain ⟨S,sc,g,c,bound,form⟩ := w
      have zf (j : Fin 4) : Z (Fin.castLE (by decide) j)=B j := by
        change Fin.append B ![x,y] (Fin.castAdd 2 j) = _
        simp
      obtain ⟨i,lip,shape⟩ := normalized_slab_type B Z zf S sc g c form bound
      have z4 : Z 4=x := by rfl
      have z5 : Z 5=y := by rfl
      exact ⟨i,by simpa [Endpoints,z4,z5] using shape,lip⟩
    · exact (nr x hx y hy w).elim

end SWSixFiniteFM

end TruthMines.FewDistances.FiniteRatio
