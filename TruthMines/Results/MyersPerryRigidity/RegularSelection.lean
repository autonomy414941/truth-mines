module
public import TruthMines.Results.MyersPerryRigidity.RegularPrincipal
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Smooth stationary choice of a regular multiplier on a full compact time section. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


namespace Multiplier
open Filter
open scoped Topology Manifold
variable {m : Sym2Field5} {x : Vec5} {U K : Set Vec5} {γ : Vec5 → ℝ}

private def directions := Metric.sphere (0 : Vec5) 1

private theorem compact_directions : IsCompact directions := isCompact_sphere _ _

private def admissible (m : Sym2Field5) (K : Set Vec5) (x : Vec5) : Set ℝ :=
  {a | x ∈ K → ∃ b, ∀ X ∈ directions, 0 < regularForm m x a b X}

private theorem convex_admissible (m : Sym2Field5) (K : Set Vec5) (x : Vec5) :
    Convex ℝ (admissible m K x) := by
  intro a ha d hd u v hu hv huv hx
  obtain ⟨b,hb⟩ := ha hx
  obtain ⟨c,hc⟩ := hd hx
  refine ⟨u*b+v*c, fun X hX => ?_⟩
  have he : regularForm m x (u • a + v • d) (u*b+v*c) X =
      u*regularForm m x a b X + v*regularForm m x d c X := by
    simp only [smul_eq_mul,regularForm]
    linear_combination 4 * Separation.radialHess m x X * huv
  rw [he]
  rcases hu.eq_or_lt with h | h
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hu (hb X hX).le) (mul_pos (by linarith) (hc X hX))
  · exact add_pos_of_pos_of_nonneg (mul_pos h (hb X hX)) (mul_nonneg hv (hc X hX).le)

private theorem open_forms (h : Patch m U) (hr : ContDiffOn ℝ ∞ radius U)
    (hc : Continuous γ) (b c : ℝ) :
    IsOpen {p : Vec5 × Vec5 | p.1 ∈ U ∧ c < regularForm m p.1 (γ p.1) b p.2} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  exact inter_mem ((h.ho.preimage continuous_fst).mem_nhds hp.1)
    ((continuous_form h hr hc b hp.1).eventually (Ioi_mem_nhds hp.2))

private theorem local_constant (h : Patch m U) (hr : ContDiffOn ℝ ∞ radius U)
    (hk : IsCompact K) (hi : K ⊆ U) (hs : ∀ x ∈ K, strictLevel m x)
    (x : Vec5) : ∃ a : ℝ, ∀ᶠ y in 𝓝 x, a ∈ admissible m K y := by
  by_cases hx : x ∈ K
  · obtain ⟨a,b,c,_,hc,hb⟩ := Separation.regular (hs x hx)
    have hi' : {x} ×ˢ directions ⊆ {p : Vec5 × Vec5 | p.1 ∈ U ∧
        0 < regularForm m p.1 a b p.2} := by
      rintro ⟨y,X⟩ ⟨hy,hX⟩
      obtain rfl : y = x := hy
      refine ⟨hi hx,lt_of_lt_of_le ?_ (hb _ le_rfl X)⟩
      have hnorm : ‖X‖ = 1 := by simpa [directions] using hX
      simpa [hnorm] using hc
    obtain ⟨V,W,hV,_,hxV,hW,hw⟩ := generalized_tube_lemma isCompact_singleton
      compact_directions (open_forms h hr (continuous_const (y := a)) b 0) hi'
    refine ⟨a, ?_⟩
    filter_upwards [hV.mem_nhds (hxV (mem_singleton x))] with y hy
    exact fun _ => ⟨b,fun X hX => (hw (show (y,X) ∈ V ×ˢ W from ⟨hy,hW hX⟩)).2⟩
  · refine ⟨0, ?_⟩
    filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact fun h' => (hy h').elim

/-- Smooth selection on the time-zero section, then pull back by the
linear projection along the time lines. -/
private theorem smooth_parameter (h : Patch m U) (hr : ContDiffOn ℝ ∞ radius U)
    (hk : IsCompact K) (hi : K ⊆ U) (ht : ∀ x ∈ K, x 0 = 0)
    (hs : ∀ x ∈ K, strictLevel m x) :
    ∃ a : Vec5 → ℝ, ContDiff ℝ ∞ a ∧ (∀ x t, a (translate t x) = a x) ∧
      ∀ x ∈ K, a x ∈ admissible m K x := by
  obtain ⟨f,hf⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const
    (𝓘(ℝ, Vec5)) (n := ⊤) (convex_admissible m K) (local_constant h hr hk hi hs)
  have hd : ContDiff ℝ ∞ f := contMDiff_iff_contDiff.mp f.contMDiff
  let P := fun x : Vec5 => x - x 0 • basisVec5 0
  have hP : ContDiff ℝ ∞ P :=
    contDiff_id.sub ((proj5CLM 0).contDiff.smul contDiff_const)
  refine ⟨f ∘ P,hd.comp hP,fun x t => ?_,fun x hx => ?_⟩
  · have he : P (translate t x) = P x := by
      have hb : basisVec5 0 0 = 1 := by simp [basisVec5]
      simp only [P,translate,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,hb,mul_one,add_smul]
      abel
    exact congrArg f he
  · simpa [P,ht x hx] using hf x

private def feasible (m : Sym2Field5) (U : Set Vec5) (γ : Scalar) (b c : ℝ) :
    Set (Vec5 × Vec5) :=
  {p | p.1 ∈ U ∧ c < regularForm m p.1 (γ p.1) b p.2} ∩
    {p | p.1 ∈ U ∧ 0 < Regular.cubic m radius γ b p.1}

private theorem open_feasible (h : Patch m U) (hr : ContDiffOn ℝ ∞ radius U)
    (hc : ContDiff ℝ ∞ γ) (b c : ℝ) : IsOpen (feasible m U γ b c) := by
  refine (open_forms h hr hc.continuous b c).inter ?_
  have hF := cd_pair h hr hr
  have hA : ContDiffOn ℝ ∞ (Regular.cubic m radius γ b) U :=
    ((contDiffOn_const.mul (hF.pow 2)).sub
      ((contDiffOn_const.mul hc.contDiffOn).mul hF)).sub (contDiffOn_const.mul (cd_pair h hr hF))
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hd : ContinuousAt (fun q : Vec5 × Vec5 => Regular.cubic m radius γ b q.1) p :=
    (hA.continuousOn.continuousAt (h.ho.mem_nhds hp.1)).comp continuous_fst.continuousAt
  exact inter_mem ((h.ho.preimage continuous_fst).mem_nhds hp.1)
    (hd.eventually (Ioi_mem_nhds hp.2))

private theorem feasible_mono {a b c : ℝ} (hle : a ≤ b) :
    feasible m U γ a c ⊆ feasible m U γ b c := by
  intro p hp
  refine ⟨⟨hp.1.1,hp.1.2.trans_le (regularForm_mono _ _ _ hle _)⟩,
    hp.2.1,hp.2.2.trans_le ?_⟩
  unfold Regular.cubic
  gcongr

private theorem one_parameter (h : Patch m U) (hr : ContDiffOn ℝ ∞ radius U)
    (hk : IsCompact K) (hi : K ⊆ U) (hs : ∀ x ∈ K, strictLevel m x) (hc : ContDiff ℝ ∞ γ)
    (hg : ∀ x ∈ K, γ x ∈ admissible m K x) :
    ∃ b : ℝ, 0 < b ∧ K ×ˢ directions ⊆ feasible m U γ b 0 := by
  have hcover : K ×ˢ directions ⊆ ⋃ b, feasible m U γ b 0 := by
    rintro ⟨x,X⟩ ⟨hx,hX⟩
    obtain ⟨a,ha⟩ := hg x hx hx
    let F := pair m radius radius
    have hf : 0 < F x := lt_of_lt_of_eq (hs x hx).1 (normal_square h (hi hx))
    let D := 2*γ x*F x + 2*pair m radius F x
    let b := max a (D/(4*F x^2)+1)
    have hb : D/(4*F x^2) < b := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have ht := (div_lt_iff₀ (by positivity : 0 < 4*F x^2)).mp hb
    refine mem_iUnion.mpr ⟨b,⟨hi hx,(ha _ hX).trans_le
      (regularForm_mono _ _ _ (show a ≤ b from le_max_left _ _) _)⟩, hi hx, ?_⟩
    change 0 < 4*b*F x^2 - 2*γ x*F x - 2*pair m radius F x
    unfold D at ht
    linarith
  obtain ⟨F,hF⟩ := (hk.prod compact_directions).elim_finite_subcover _
    (fun b => open_feasible h hr hc b 0) hcover
  refine ⟨_,zero_lt_one.trans_le ((insert 1 F).le_max' 1 (Finset.mem_insert_self _ _)),?_⟩
  intro p hp
  obtain ⟨b,hb⟩ := mem_iUnion.mp (hF hp)
  obtain ⟨hbF,hpb⟩ := mem_iUnion.mp hb
  exact feasible_mono ((insert 1 F).le_max' b (Finset.mem_insert_of_mem hbF)) hpb

private theorem all_directions {a b c : ℝ}
    (ht : ∀ X ∈ directions, c < regularForm m x a b X) (X : Vec5) :
    c * ‖X‖^2 ≤ regularForm m x a b X := by
  by_cases hx : X = 0
  · have he := regularForm_scale m x a b 0 X
    simp only [zero_smul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul] at he
    simp [hx,he]
  have hX : ‖X‖⁻¹ • X ∈ directions := by
    rw [directions,Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)
  have hb := ht _ hX
  rw [regularForm_scale,inv_pow,← div_eq_inv_mul] at hb
  exact ((lt_div_iff₀ (pow_pos (norm_pos_iff.mpr hx) 2)).mp hb).le

/-- Choose the smooth stationary coefficient and a single β on a
neighborhood of a compact time-zero level. This simultaneously supplies
the strict leading hypothesis for Regular.compact_potential and the
gradient bound for every stationary test field and all λ ≥ 0. -/
theorem regular_selection (h : Patch m U) (hr : ContDiffOn ℝ ∞ radius U)
    (hk : IsCompact K) (hne : K.Nonempty) (hi : K ⊆ U) (ht : ∀ x ∈ K, x 0 = 0)
    (hs : ∀ x ∈ K, strictLevel m x) :
    ∃ (γ : Scalar) (β c : ℝ) (V : Set Vec5), ContDiff ℝ ∞ γ ∧
      (∀ x t, γ (translate t x) = γ x) ∧ 0 < β ∧ 0 < c ∧ IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
      ∀ x ∈ V, 0 < Regular.cubic m radius γ β x ∧
        ∀ (l : ℝ), 0 ≤ l → ∀ (v : Scalar), pderiv5 0 v x = 0 →
          Regular.sigma radius β l x * (c * ‖vector m v x‖^2) ≤
            principal m radius (Regular.sigma radius β l) (Regular.mu radius γ β l) v x := by
  obtain ⟨γ,hg,hT,ha⟩ := smooth_parameter h hr hk hi ht hs
  obtain ⟨b,hb,hP⟩ := one_parameter h hr hk hi hs hg ha
  have hd : directions.Nonempty := by
    refine ⟨basisVec5 0, ?_⟩
    simp [directions,basisVec5]
  let F := fun p : Vec5 × Vec5 => regularForm m p.1 (γ p.1) b p.2
  have hm : ContinuousOn F (K ×ˢ directions) :=
    fun _ hp => (continuous_form h hr hg.continuous b (hi hp.1)).continuousWithinAt
  obtain ⟨p,hp,hmin⟩ := (hk.prod compact_directions).exists_isMinOn (hne.prod hd) hm
  have hc : 0 < F p := (hP hp).1.2
  have hsub : K ×ˢ directions ⊆ feasible m U γ b (F p/2) :=
    fun _ hy => ⟨⟨(hP hy).1.1, (half_lt_self hc).trans_le (hmin hy)⟩,(hP hy).2⟩
  obtain ⟨V,W,hV,_,hv,hw,hall⟩ := generalized_tube_lemma hk compact_directions
    (open_feasible h hr hg b (F p/2)) hsub
  have he {x X} (hx : x ∈ V) (hX : X ∈ directions) : (x,X) ∈ feasible m U γ b (F p/2) :=
    hall ⟨hx,hw hX⟩
  obtain ⟨X,hX⟩ := hd
  refine ⟨γ,b,F p/2,V,hg,hT,hb,half_pos hc,hV,hv,fun _ hx => (he hx hX).1.1,
    fun x hx => ⟨(he hx hX).2.2, fun l hl v hv' => ?_⟩⟩
  rw [regular_principal h (he hx hX).1.1 hr γ v b l hv']
  exact mul_le_mul_of_nonneg_left
    (all_directions (fun _ hY => (he hx hY).1.2) _) (by unfold Regular.sigma Regular.bump; positivity)

end Multiplier

end TruthMines.Results.MyersPerryRigidity
