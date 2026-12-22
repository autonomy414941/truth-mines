module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalNeronHeightAnalytic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Mathlib.Tactic.LinearCombination

/-!
# Existence and uniqueness of the finite-place Néron function

The difference of two candidates extends continuously across the identity.
The doubling relation extends over the finite two-torsion kernel by density.
Compactness and iteration then force the difference to vanish.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open WeierstrassCurve LocalReduction TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local (integers)
open Set Filter
open scoped Classical Padic Topology

variable {A : Type*} [Field A] [NumberField A] {p : ℕ} [Fact p.Prime] (v : PPlace A p)
local notation "K" => v.place.Completion
local notation "O" => integers K

variable (W : WeierstrassCurve v.place.Completion)
  [W.IsElliptic] [W.IsMinimal (integers v.place.Completion)]
local notation "G" => W.toAffine.Point

local instance : MetricSpace G := finitePlacePointMetric v W
local instance : IsTopologicalAddGroup G := finitePlacePointMetric_topologicalGroup v W

omit [Fact (Nat.Prime p)] [W.IsElliptic] [W.IsMinimal (integers v.place.Completion)] in
private theorem twoTorsion_affine_linear {x y : K} (h : W.toAffine.Nonsingular x y)
    (h₂ : (2 : ℕ) • Affine.Point.some x y h = 0) : 2 * y + W.a₁ * x + W.a₃ = 0 := by
  let P : G := Affine.Point.some x y h
  have hAdd : P + P = 0 := by simpa only [two_nsmul] using h₂
  have hNeg : P = -P := calc
    P = (P + P) - P := by abel
    _ = -P := by rw [hAdd, zero_sub]
  change Affine.Point.some x y h = -Affine.Point.some x y h at hNeg
  rw [Affine.Point.neg_some, Affine.Point.some.injEq] at hNeg
  have hY := hNeg.2
  unfold Affine.negY at hY
  linear_combination hY

omit [Fact (Nat.Prime p)] [W.IsElliptic] [W.IsMinimal (integers v.place.Completion)] in
private theorem finitePlace_twoTorsion_finite :
    ({P : G | (2 : ℕ) • P = 0} : Set G).Finite := by
  let s : Set G := {P : G | (2 : ℕ) • P = 0}
  let f (P : G) : Option K := match P with
    | .zero => none
    | .some x _ _ => some x
  have hF : W.Ψ₂Sq ≠ 0 := W.Ψ₂Sq_ne_zero (by norm_num)
  have hRoots := Polynomial.finite_setOfPred_isRoot hF
  have himg : (f '' s).Finite := by
    refine ((hRoots.image Option.some).insert none).subset ?_
    rintro _ ⟨P, hP, rfl⟩
    cases P with
    | zero => simp [f]
    | some x y h =>
      refine Set.mem_insert_of_mem _ ⟨x, ?_, rfl⟩
      change W.Ψ₂Sq.eval x = 0
      simp only [WeierstrassCurve.Ψ₂Sq, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      rw [Affine.den_duplication_eq h.1, twoTorsion_affine_linear v W h hP, zero_pow (by decide)]
  refine himg.of_finite_image ?_
  intro P hP Q hQ he
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some => simp [f] at he
  | some x y hP' =>
    cases Q with
    | zero => simp [f] at he
    | some x' y' hQ' =>
      have hx : x = x' := Option.some.inj he
      subst x'
      have hy : y = y' := by
        have hMul : (2 : K) * y = 2 * y' := by
          linear_combination twoTorsion_affine_linear v W hP' hP -
            twoTorsion_affine_linear v W hQ' hQ
        exact mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0) hMul
      subst y'
      rfl

private theorem finitePlace_exists_small_ne_zero (ε : ℝ) (hε : 0 < ε) :
    ∃ P : G, P ≠ 0 ∧ dist P 0 < ε := by
  obtain ⟨t, htPos, ht⟩ := NormedField.exists_norm_lt K (lt_min hε zero_lt_one)
  have ht₀ : t ≠ 0 := norm_pos_iff.mp htPos
  have ht₁ := (lt_min_iff.mp ht).2
  have hb : t ∈ Metric.ball (0 : K) 1 := by simpa only [Metric.mem_ball, dist_zero_right] using ht₁
  have hr : t ∈ Set.range (fun P : placeNativeFormalDisc v W ↦ nativeZ W P.val) := by
    rwa [finitePlaceFormalDisc_nativeZ_range]
  obtain ⟨P, hP⟩ := hr
  change nativeZ W P.val = t at hP
  let P₀ : placeNativeFormalDisc v W := ⟨0, (placeNativeFormalDisc v W).zero_mem⟩
  have hd := (finitePlaceFormalDisc_nativeZ_isometry v W).dist_eq P P₀
  change dist (nativeZ W P.val) (nativeZ W 0) = dist P.val 0 at hd
  rw [hP, show nativeZ W 0 = 0 from rfl, dist_zero_right] at hd
  refine ⟨P.val, ?_, ?_⟩
  · intro he
    rw [he, show nativeZ W 0 = 0 from rfl] at hP
    exact ht₀ hP.symm
  · rw [← hd]
    exact (lt_min_iff.mp ht).1


private theorem finitePlace_nonTwoTorsion_dense :
    Dense ({P : G | (2 : ℕ) • P ≠ 0} : Set G) := by
  let s : Set G := {P : G | (2 : ℕ) • P = 0}
  have hs : s.Finite := finitePlace_twoTorsion_finite v W
  apply dense_iff_inter_open.mpr
  intro U hU hne
  obtain ⟨P, hP⟩ := hne
  let V := U \ (s \ {P})
  have hV : IsOpen V := hU.sdiff ((hs.sdiff : (s \ {P}).Finite).isClosed)
  have hpV : P ∈ V := ⟨hP, by simp⟩
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hV P hpV
  obtain ⟨Q, hQ, hQε⟩ := finitePlace_exists_small_ne_zero v W ε hε
  have hdist : dist (P + Q) P = dist Q 0 := by
    change finitePlacePointDist v W (P + Q) P = finitePlacePointDist v W Q 0
    unfold finitePlacePointDist
    rw [show P + Q - P = Q by abel, sub_zero]
  have hV' : P + Q ∈ V := hsub (by simpa only [Metric.mem_ball, hdist] using hQε)
  have hNP : P + Q ≠ P := fun h ↦ hQ (add_left_cancel (h.trans (add_zero P).symm))
  have hs' : P + Q ∉ s := by
    intro h
    exact hV'.2 ⟨h, hNP⟩
  exact ⟨P + Q, hV'.1, hs'⟩

private theorem eq_zero_of_continuous_doubling {G₀ : Type*} [AddCommGroup G₀]
    [TopologicalSpace G₀] [IsTopologicalAddGroup G₀] [CompactSpace G₀]
    (hd : Dense ({P : G₀ | (2 : ℕ) • P ≠ 0} : Set G₀)) {g : G₀ → ℝ}
    (hc : Continuous g)
    (hg : ∀ P, (2 : ℕ) • P ≠ 0 → g ((2 : ℕ) • P) = 4 * g P) :
    g = 0 := by
  let s : Set G₀ := {P : G₀ | g ((2 : ℕ) • P) = 4 * g P}
  have hLeft : Continuous (fun P : G₀ ↦ g ((2 : ℕ) • P)) :=
    hc.comp (continuous_const_smul _)
  have hRight : Continuous (fun P : G₀ ↦ 4 * g P) := continuous_const.mul hc
  have hs : IsClosed s := isClosed_eq hLeft hRight
  have hAll : closure ({P : G₀ | (2 : ℕ) • P ≠ 0} : Set G₀) ⊆ s :=
    closure_minimal (fun P hP ↦ hg P hP) hs
  rw [hd.closure_eq] at hAll
  have hRule (P : G₀) : g ((2 : ℕ) • P) = 4 * g P := hAll (mem_univ P)
  have hIter (P : G₀) (n : ℕ) : g ((2 ^ n : ℕ) • P) = (4 : ℝ) ^ n * g P := by
    induction n with
    | zero => simp
    | succ n hn =>
      calc
        g ((2 ^ (n + 1) : ℕ) • P) = g ((2 : ℕ) • ((2 ^ n : ℕ) • P)) := by
          rw [smul_smul, pow_succ']
        _ = 4 * g ((2 ^ n : ℕ) • P) := hRule _
        _ = (4 : ℝ) ^ (n + 1) * g P := by rw [hn, pow_succ']; ring
  obtain ⟨B, hB⟩ := (isCompact_range hc.abs).bddAbove
  funext P
  change g P = 0
  by_contra hne
  have hpos : 0 < |g P| := abs_pos.mpr hne
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (B / |g P|) (by norm_num : (1 : ℝ) < 4)
  have hb : |g ((2 ^ n : ℕ) • P)| ≤ B := hB (mem_range_self _)
  rw [hIter, abs_mul, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 4) _)] at hb
  exact (not_lt_of_ge hb) ((div_lt_iff₀ hpos).mp hn)

/-- The conditions in Silverman C.18.1(i)–(iii) in the discriminant
normalization, on the actual finite-place punctured point group. -/
def IsFinitePlaceNeronFunction (f : {P : G // P ≠ 0} → ℝ) : Prop :=
  letI : TopologicalSpace G := nativePointAffineCompactificationTopology W
  Continuous f ∧
  (∃ c : ℝ, Tendsto (fun P : {P : G // P ≠ 0} ↦ f P - (1 / 2 : ℝ) * Real.log ‖P.val.xRep 0‖)
    (comap (Subtype.val : {P : G // P ≠ 0} → G) (𝓝 0)) (𝓝 c)) ∧
  ∀ {x y : K} (h : W.toAffine.Nonsingular x y)
    (h₂ : (2 : ℕ) • Affine.Point.some x y h ≠ 0),
    f ⟨(2 : ℕ) • Affine.Point.some x y h, h₂⟩ =
      4 * f ⟨Affine.Point.some x y h, by simp⟩ -
        Real.log ‖2 * y + W.a₁ * x + W.a₃‖ + Real.log ‖W.Δ‖ / 4

private theorem finitePlaceNeronFunction_eq {f g : {P : G // P ≠ 0} → ℝ}
    (hf : IsFinitePlaceNeronFunction v W f) (hg : IsFinitePlaceNeronFunction v W g) :
    f = g := by
  let : CompactSpace G := finitePlacePointMetric_compact v W
  unfold IsFinitePlaceNeronFunction at hf hg
  rw [← finitePlacePointTopology_eq_affineCompactification v W] at hf hg
  obtain ⟨hfC, ⟨cf, hfLim⟩, hfDouble⟩ := hf
  obtain ⟨hgC, ⟨cg, hgLim⟩, hgDouble⟩ := hg
  let d (P : G) : ℝ := if hp : P ≠ 0 then f ⟨P,hp⟩ - g ⟨P,hp⟩ else cf - cg
  let s : Set G := {0}ᶜ
  have h₀ : d 0 = cf - cg := by simp [d]
  have hSubPunct :
      Tendsto (d ∘ (Subtype.val : {P : G // P ≠ 0} → G))
        (comap (Subtype.val : {P : G // P ≠ 0} → G) (𝓝 0)) (𝓝 (cf - cg)) := by
    refine (hfLim.sub hgLim).congr' (Eventually.of_forall fun P ↦ ?_)
    simp only [Function.comp_def, d, dite_eq_left P.property]
    ring
  have hpunct : ContinuousWithinAt d s 0 := by
    change Tendsto d (𝓝[s] 0) (𝓝 (d 0))
    have hmap : Filter.map (Subtype.val : {P : G // P ≠ 0} → G)
        (comap (Subtype.val : {P : G // P ≠ 0} → G) (𝓝 0)) = 𝓝[s] 0 :=
      subtype_coe_map_comap s (𝓝 0)
    rw [h₀, ← hmap, tendsto_map'_iff]
    exact hSubPunct
  have hAt₀ : ContinuousAt d 0 := by
    have hin : insert 0 s = Set.univ := by
      ext P
      by_cases h : P = 0 <;> simp [s, h]
    have hi := hpunct.insert
    rwa [hin, continuousWithinAt_univ] at hi
  have hAway : ContinuousOn d s := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun P : {P : G // P ≠ 0} ↦ d P.val)
    have hd : (fun P : {P : G // P ≠ 0} ↦ d P.val) = (fun P ↦ f P - g P) := by
      funext P
      simp [d, P.property]
    rw [hd]
    exact hfC.sub hgC
  have hCont : Continuous d := by
    refine continuous_iff_continuousAt.2 fun P ↦ ?_
    by_cases hP : P = 0
    · simpa only [hP] using hAt₀
    · exact hAway.continuousAt (isOpen_compl_singleton.mem_nhds hP)
  have hRec (P : G) (h₂ : (2 : ℕ) • P ≠ 0) : d ((2 : ℕ) • P) = 4 * d P := by
    cases P with
    | zero => exact (h₂ (show (2 : ℕ) • (0 : G) = 0 from nsmul_zero _)).elim
    | some x y hp =>
      have hn : (Affine.Point.some x y hp : G) ≠ 0 := by simp
      simp only [d, dite_eq_left h₂, dite_eq_left hn]
      rw [hfDouble hp h₂, hgDouble hp h₂]
      ring
  have he := eq_zero_of_continuous_doubling (finitePlace_nonTwoTorsion_dense v W) hCont hRec
  funext P
  have hp : d P.val = 0 := congrFun he P.val
  simpa only [d, dite_eq_left P.property, sub_eq_zero] using hp

/-- The three classical clauses identify the existing normalized local Néron
height on the actual point group, in the finite-place minimal-model case. -/
theorem isFinitePlaceNeronFunction_iff_eq_localNeronHeight (f : {P : G // P ≠ 0} → ℝ) :
    IsFinitePlaceNeronFunction v W f ↔ f = localNeronHeight (NormedField.toAbsoluteValue K) W := by
  have hCanonical : IsFinitePlaceNeronFunction v W (localNeronHeight (NormedField.toAbsoluteValue K) W) := by
    unfold IsFinitePlaceNeronFunction
    rw [← finitePlacePointTopology_eq_affineCompactification v W]
    refine ⟨finitePlaceNeronHeight_continuous v W,
      ⟨_, finitePlaceNeronHeight_logarithmic_remainder v W⟩, ?_⟩
    intro x y h h₂
    exact localNeronHeight_double_affine (NormedField.toAbsoluteValue K) W h h₂
  exact ⟨fun hf ↦ finitePlaceNeronFunction_eq v W hf hCanonical, fun hf ↦ hf.symm ▸ hCanonical⟩

/-- The finite-place local-height characterization of Silverman, *The
Arithmetic of Elliptic Curves*, C.18, Proposition 18.1(i)–(iii), for the
actual point group of a minimal model. The witness is the existing
discriminant-normalized Néron local height. -/
theorem finitePlaceNeronFunction_existsUnique :
    ∃! f, IsFinitePlaceNeronFunction v W f := by
  exact ⟨_, (isFinitePlaceNeronFunction_iff_eq_localNeronHeight v W _).mpr rfl,
    fun f hf ↦ (isFinitePlaceNeronFunction_iff_eq_localNeronHeight v W f).mp hf⟩

end TruthMines.Core.NumberTheory.EllipticArithmetic

end
