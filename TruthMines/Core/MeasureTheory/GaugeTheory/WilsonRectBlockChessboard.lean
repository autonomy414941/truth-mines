module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonRectBlockGeometry

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Set Finset Matrix Filter
open scoped BigOperators Matrix Topology

/-- Tensorization of the four reflected block-word bounds. The nonnegative
part of each bound is retained so that signed local observables are allowed. -/
private theorem blockChessboard_tensor4 {α : Type*} {m : Fin 4 → ℕ}
    [∀ i, NeZero (m i)] (E : ((∀ i, ZMod (m i)) → α) → ℝ)
    (hpow : ∀ (i : Fin 4) (w : (∀ j, ZMod (m j)) → α),
      |E w| ^ (m i) ≤ ∏ t : ZMod (m i), E (fun x => w (Function.update x i t)))
    (hnonneg : ∀ (i : Fin 4) (w : (∀ j, ZMod (m j)) → α) (t : ZMod (m i)),
      0 ≤ E (fun x => w (Function.update x i t)))
    (w : (∀ j, ZMod (m j)) → α) :
    |E w| ^ Fintype.card (∀ i, ZMod (m i)) ≤
      ∏ t : (∀ i, ZMod (m i)), E (fun _ => w t) := by
  classical
  let w₁ (t₀ : ZMod (m 0)) (x : ∀ i, ZMod (m i)) : α := w (Function.update x 0 t₀)
  let w₂ (t₀ : ZMod (m 0)) (t₁ : ZMod (m 1)) (x : ∀ i, ZMod (m i)) : α :=
    w₁ t₀ (Function.update x 1 t₁)
  let w₃ (t₀ : ZMod (m 0)) (t₁ : ZMod (m 1)) (t₂ : ZMod (m 2))
      (x : ∀ i, ZMod (m i)) : α := w₂ t₀ t₁ (Function.update x 2 t₂)
  let w₄ (t₀ : ZMod (m 0)) (t₁ : ZMod (m 1)) (t₂ : ZMod (m 2)) (t₃ : ZMod (m 3))
      (x : ∀ i, ZMod (m i)) : α := w₃ t₀ t₁ t₂ (Function.update x 3 t₃)
  have hProdPow {τ : Type} (s : Finset τ) {f g : τ → ℝ} (n : ℕ)
      (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, (f x) ^ n ≤ g x) :
      (∏ x ∈ s, f x) ^ n ≤ ∏ x ∈ s, g x := by
    rw [← Finset.prod_pow]
    exact Finset.prod_le_prod₀ (fun x hx => pow_nonneg (hf x hx) _) hfg
  have h1 : |E w| ^ (m 0) ≤ ∏ t₀ : ZMod (m 0), E (w₁ t₀) := hpow 0 w
  have h2 : |E w| ^ (m 0 * m 1) ≤
      ∏ t₀ : ZMod (m 0), ∏ t₁ : ZMod (m 1), E (w₂ t₀ t₁) := by
    rw [pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) _) h1 (m 1)).trans
      (hProdPow (Finset.univ : Finset (ZMod (m 0))) (m 1) (f := fun t₀ => E (w₁ t₀))
        (g := fun t₀ => ∏ t₁ : ZMod (m 1), E (w₂ t₀ t₁)) (fun t₀ _ => hnonneg 0 w t₀) fun t₀ _ => by
        have hn : 0 ≤ E (w₁ t₀) := hnonneg 0 w t₀
        have hh := hpow 1 (w₁ t₀)
        rw [abs_of_nonneg hn] at hh
        exact hh)
  have h3 : |E w| ^ (m 0 * m 1 * m 2) ≤
      ∏ t₀ : ZMod (m 0), ∏ t₁ : ZMod (m 1), ∏ t₂ : ZMod (m 2), E (w₃ t₀ t₁ t₂) := by
    rw [pow_mul]
    refine (pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) _) h2 (m 2)).trans ?_
    refine hProdPow (Finset.univ : Finset (ZMod (m 0))) (m 2)
      (f := fun t₀ => ∏ t₁ : ZMod (m 1), E (w₂ t₀ t₁))
      (g := fun t₀ => ∏ t₁ : ZMod (m 1), ∏ t₂ : ZMod (m 2), E (w₃ t₀ t₁ t₂))
      (fun t₀ _ => Finset.prod_nonneg fun t₁ _ => hnonneg 1 (w₁ t₀) t₁) fun t₀ _ => ?_
    exact hProdPow (Finset.univ : Finset (ZMod (m 1))) (m 2) (f := fun t₁ => E (w₂ t₀ t₁))
      (g := fun t₁ => ∏ t₂ : ZMod (m 2), E (w₃ t₀ t₁ t₂)) (fun t₁ _ => hnonneg 1 (w₁ t₀) t₁) fun t₁ _ => by
      have hn : 0 ≤ E (w₂ t₀ t₁) := hnonneg 1 (w₁ t₀) t₁
      have hh := hpow 2 (w₂ t₀ t₁)
      rw [abs_of_nonneg hn] at hh
      exact hh
  have h4 : |E w| ^ (m 0 * m 1 * m 2 * m 3) ≤
      ∏ t₀ : ZMod (m 0), ∏ t₁ : ZMod (m 1), ∏ t₂ : ZMod (m 2), ∏ t₃ : ZMod (m 3),
        E (w₄ t₀ t₁ t₂ t₃) := by
    rw [pow_mul]
    refine (pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) _) h3 (m 3)).trans ?_
    refine hProdPow (Finset.univ : Finset (ZMod (m 0))) (m 3)
      (f := fun t₀ => ∏ t₁ : ZMod (m 1), ∏ t₂ : ZMod (m 2), E (w₃ t₀ t₁ t₂))
      (g := fun t₀ => ∏ t₁ : ZMod (m 1), ∏ t₂ : ZMod (m 2), ∏ t₃ : ZMod (m 3),
        E (w₄ t₀ t₁ t₂ t₃))
      (fun t₀ _ => Finset.prod_nonneg fun t₁ _ => Finset.prod_nonneg fun t₂ _ =>
        hnonneg 2 (w₂ t₀ t₁) t₂) fun t₀ _ => ?_
    refine hProdPow (Finset.univ : Finset (ZMod (m 1))) (m 3)
      (f := fun t₁ => ∏ t₂ : ZMod (m 2), E (w₃ t₀ t₁ t₂))
      (g := fun t₁ => ∏ t₂ : ZMod (m 2), ∏ t₃ : ZMod (m 3), E (w₄ t₀ t₁ t₂ t₃))
      (fun t₁ _ => Finset.prod_nonneg fun t₂ _ => hnonneg 2 (w₂ t₀ t₁) t₂) fun t₁ _ => ?_
    exact hProdPow (Finset.univ : Finset (ZMod (m 2))) (m 3)
      (f := fun t₂ => E (w₃ t₀ t₁ t₂))
      (g := fun t₂ => ∏ t₃ : ZMod (m 3), E (w₄ t₀ t₁ t₂ t₃)) (fun t₂ _ => hnonneg 2 (w₂ t₀ t₁) t₂) fun t₂ _ => by
      have hn : 0 ≤ E (w₃ t₀ t₁ t₂) := hnonneg 2 (w₂ t₀ t₁) t₂
      have hh := hpow 3 (w₃ t₀ t₁ t₂)
      rw [abs_of_nonneg hn] at hh
      exact hh
  let equiv4 : ((ZMod (m 0) × ZMod (m 1)) × ZMod (m 2)) × ZMod (m 3) ≃
      (∀ j : Fin 4, ZMod (m j)) :=
    { toFun := fun p => fun
        | 0 => p.1.1.1
        | 1 => p.1.1.2
        | 2 => p.1.2
        | 3 => p.2
      invFun := fun t => (((t 0, t 1), t 2), t 3)
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
      right_inv := by intro t; funext i; fin_cases i <;> rfl }
  have hw₄ (p : ((ZMod (m 0) × ZMod (m 1)) × ZMod (m 2)) × ZMod (m 3)) :
      w₄ p.1.1.1 p.1.1.2 p.1.2 p.2 = fun _ => w (equiv4 p) := by
    funext x
    apply congrArg w
    funext i
    fin_cases i <;> simp [equiv4, Function.update]
  have hcard : Fintype.card (∀ i, ZMod (m i)) = m 0 * m 1 * m 2 * m 3 := by
    rw [Fintype.card_pi, Fin.prod_univ_four]
    simp only [ZMod.card]
  rw [hcard]
  refine h4.trans (le_of_eq ?_)
  rw [← Fintype.prod_prod_type', ← Fintype.prod_prod_type', ← Fintype.prod_prod_type']
  exact Fintype.prod_equiv equiv4 _ _ fun p => congrArg E (hw₄ p)


/-- Reference closed rectangular block links. A link parallel to axis i
has anchor strictly below the upper face in that axis. -/
def IsWilsonClosedBlockLink {L : Fin 4 → ℕ} (k : Fin 4 → ℕ) (e : Link4D L) : Prop :=
  ∀ i, if e.2 = i then (e.1 i).val < k i else (e.1 i).val ≤ k i

/-- Disseminate a local observable using the site reflections on the native
periodic Wilson lattice. -/
noncomputable def wilsonRectBlockPlace {N : ℕ} {L M k : Fin 4 → ℕ}
    (hL : ∀ i, L i = 2 * (M i * k i)) (t : WilsonBlockIndex M)
    (f : GaugeConfig N L → ℝ) (U : GaugeConfig N L) : ℝ :=
  f (wilsonBlockMoveOn hL Finset.univ t U)

private def wilsonBlockSliceEquiv (M : Fin 4 → ℕ) (i : Fin 4) :
    ZMod (2 * M i) × {x : WilsonBlockIndex M // x i = 0} ≃ WilsonBlockIndex M where
  toFun p := Function.update p.2.1 i p.1
  invFun x := (x i, ⟨Function.update x i 0, Function.update_self _ _ _⟩)
  left_inv p := by
    rcases p with ⟨j, ⟨x, hx⟩⟩
    apply Prod.ext
    · exact Function.update_self i j x
    · apply Subtype.ext
      funext a
      by_cases ha : a = i
      · subst a
        simp [hx]
      · simp [Function.update_of_ne ha]
  right_inv x := by
    funext a
    by_cases ha : a = i
    · subst a; simp
    · simp [Function.update_of_ne ha]

private theorem wilsonBlockMoveOn_split {N : ℕ} {L M k : Fin 4 → ℕ}
    (hL : ∀ i, L i = 2 * (M i * k i)) (axis : Fin 4) (y : WilsonBlockIndex M)
    (s : ZMod (2 * M axis)) (U : GaugeConfig N L) :
    wilsonBlockMoveOn hL Finset.univ (Function.update y axis s) U =
      wilsonBlockMoveOn hL (Finset.univ.erase axis) y
        (wilsonBlockMoveOn hL {axis} (Function.update 0 axis s) U) := by
  let I := (Finset.univ : Finset (Fin 4)).erase axis
  have hdisj : Disjoint I {axis} := by simp [I]
  have hIu : I ∪ {axis} = Finset.univ := by
    ext j; by_cases h : j = axis <;> simp [I, h]
  have hy (V : GaugeConfig N L) :
      wilsonBlockMoveOn hL I (Function.update y axis s) V = wilsonBlockMoveOn hL I y V := by
    apply wilsonBlockMoveOn_indexes
    intro j hj
    exact Function.update_of_ne (Finset.mem_erase.mp hj).1 ..
  have hs : wilsonBlockMoveOn hL {axis} (Function.update y axis s) U =
      wilsonBlockMoveOn hL {axis} (Function.update 0 axis s) U := by
    apply wilsonBlockMoveOn_indexes
    intro j hj
    have h : j = axis := Finset.mem_singleton.mp hj
    subst j
    simp only [Function.update_self]
  change _ = wilsonBlockMoveOn hL I y (wilsonBlockMoveOn hL {axis} (Function.update 0 axis s) U)
  calc
    _ = wilsonBlockMoveOn hL (I ∪ {axis}) (Function.update y axis s) U := by rw [hIu]
    _ = _ := by rw [wilsonBlockMoveOn_union hL hdisj, hs, hy]

/-- Biskup's block chessboard inequality on the actual four-dimensional
periodic Wilson measure. Block widths may vary by axis; each direction has an
even number of blocks. This is the powered real-valued form of Eq. (5.34). -/
theorem wilson_rectBlock_chessboard (N : ℕ) (L M k : Fin 4 → ℕ)
    [∀ i, NeZero (L i)] [∀ i, NeZero (M i)]
    (hL : ∀ i, L i = 2 * (M i * k i)) (hk : ∀ i, 0 < k i) (β : ℝ)
    (f : WilsonBlockIndex M → GaugeConfig N L → ℝ)
    (hf_cont : ∀ t, Continuous (f t))
    (hf_supp : ∀ t U₁ U₂,
      (∀ e : Link4D L, IsWilsonClosedBlockLink k e → U₁ e = U₂ e) →
        f t U₁ = f t U₂) :
    |wilsonExpectation N L β (fun U => ∏ s : WilsonBlockIndex M,
      wilsonRectBlockPlace hL s (f s) U)| ^ Fintype.card (WilsonBlockIndex M) ≤
      (∏ t : WilsonBlockIndex M, wilsonExpectation N L β (fun U => ∏ s : WilsonBlockIndex M,
        wilsonRectBlockPlace hL s (f t) U)) := by
  let B := WilsonBlockIndex M
  let Local := { g : GaugeConfig N L → ℝ // Continuous g ∧
    ∀ U₁ U₂, (∀ e : Link4D L, IsWilsonClosedBlockLink k e → U₁ e = U₂ e) → g U₁ = g U₂ }
  let E (F : B → Local) := wilsonExpectation N L β
    (fun U => ∏ s : B, wilsonRectBlockPlace hL s (F s).1 U)
  have haxis (i : Fin 4) (F : B → Local) :
      |E F| ^ (2 * M i) ≤ ∏ t : ZMod (2 * M i), E (fun x => F (Function.update x i t)) ∧
        ∀ t : ZMod (2 * M i), 0 ≤ E (fun x => F (Function.update x i t)) := by
    let I := (Finset.univ : Finset (Fin 4)).erase i
    let g (r : ZMod (2 * M i)) (U : GaugeConfig N L) :=
      ∏ y : {x : B // x i = 0}, (F (Function.update y.1 i r)).1
        (wilsonBlockMoveOn hL I y.1 U)
    have hc (r : ZMod (2 * M i)) : Continuous (g r) :=
      continuous_finsetProd Finset.univ fun y _ =>
        (F (Function.update y.1 i r)).2.1.comp (continuous_wilsonBlockMoveOn hL I y.1)
    have hs (r : ZMod (2 * M i)) (U₁ U₂ : GaugeConfig N L)
        (hU : ∀ e : Link4D L, (if e.2 = i then (e.1 i).val < k i else
          (e.1 i).val ≤ k i) → U₁ e = U₂ e) : g r U₁ = g r U₂ := by
      unfold g
      refine Finset.prod_congr rfl fun y _ => (F (Function.update y.1 i r)).2.2 _ _ ?_
      intro e he
      exact wilsonBlockMoveOn_slab_supp hL (show i ∉ I by simp [I]) y.1 hU (he i)
    have hrew (v : ZMod (2 * M i) → ZMod (2 * M i)) (U : GaugeConfig N L) :
        (∏ s : ZMod (2 * M i), wilsonAxisBlockPlace hL i s (g (v s)) U) =
          ∏ x : B, wilsonRectBlockPlace hL x (F (Function.update x i (v (x i)))).1 U := by
      simp only [wilsonAxisBlockPlace, g, wilsonRectBlockPlace]
      rw [← Fintype.prod_prod_type']
      refine Fintype.prod_equiv (wilsonBlockSliceEquiv M i) _ _ ?_
      rintro ⟨s, ⟨y, hy⟩⟩
      simp only [wilsonBlockSliceEquiv, Equiv.coe_fn_mk, Function.update_self,
        Function.update_idem]
      rw [wilsonBlockMoveOn_split]
    have hleft :
        wilsonExpectation N L β (fun U => ∏ s : ZMod (2 * M i),
          wilsonAxisBlockPlace hL i s (g s) U) = E F := by
      unfold E
      congr 1; funext U
      simpa only [id_eq, Function.update_eq_self] using hrew id U
    have hright (r : ZMod (2 * M i)) :
        wilsonExpectation N L β (fun U => ∏ s : ZMod (2 * M i),
          wilsonAxisBlockPlace hL i s (g r) U) =
          E (fun x => F (Function.update x i r)) := by
      unfold E
      congr 1; funext U
      exact hrew (fun _ => r) U
    simpa only [hleft, hright] using wilson_axisBlock_chessboard hL hk β i g hc hs
  let F (t : B) : Local := ⟨f t, hf_cont t, hf_supp t⟩
  exact blockChessboard_tensor4 (m := fun i => 2 * M i) E
    (fun i A => (haxis i A).1) (fun i A => (haxis i A).2) F


private noncomputable def blockOpenCut (n : ℕ) (x : ℝ) : ℝ :=
  min 1 ((n : ℝ) * max 0 x)

private theorem continuous_blockOpenCut (n : ℕ) : Continuous (blockOpenCut n) :=
  continuous_const.min (continuous_const.mul (continuous_const.max continuous_id))

private theorem blockOpenCut_nonneg (n : ℕ) (x : ℝ) : 0 ≤ blockOpenCut n x :=
  le_min (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _))

private theorem blockOpenCut_le_one (n : ℕ) (x : ℝ) : blockOpenCut n x ≤ 1 :=
  min_le_left _ _

private theorem blockOpenCut_eq_zero (n : ℕ) {x : ℝ} (h : x ≤ 0) : blockOpenCut n x = 0 := by
  simp [blockOpenCut, max_eq_left h]

private theorem blockOpenCut_eventually_eq_one {x : ℝ} (h : 0 < x) :
    ∀ᶠ n : ℕ in atTop, blockOpenCut n x = 1 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / x)
  filter_upwards [eventually_ge_atTop m] with n hn
  have h' : (1 : ℝ) / x ≤ (n : ℝ) := hm.le.trans (Nat.cast_le.mpr hn)
  simp only [blockOpenCut, max_eq_right h.le, min_eq_left ((div_le_iff₀ h).mp h')]

private theorem tendsto_blockOpenCut_prod_integral {Ω ι : Type*} [Fintype ι]
    [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (p : ι → Ω → ℝ)
    (hp : ∀ i, Continuous (p i)) :
    Tendsto (fun n : ℕ => ∫ U, (∏ i : ι, blockOpenCut n (p i U)) ∂μ)
      atTop (𝓝 (μ.real {U | ∀ i, 0 < p i U})) := by
  classical
  let A : Set Ω := {U | ∀ i, 0 < p i U}
  have hA : MeasurableSet A := by
    rw [show A = ⋂ i, {U | 0 < p i U} by ext; simp [A]]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (hp i).measurable
  have hAint : (∫ U, A.indicator (fun _ => (1 : ℝ)) U ∂μ) = μ.real A := by
    rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
  rw [← hAint]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (continuous_finsetProd Finset.univ fun i _ =>
      (continuous_blockOpenCut n).comp (hp i)).aestronglyMeasurable)
    (integrable_const 1) ?_ ?_
  · intro n
    filter_upwards [] with U
    have hnn : 0 ≤ ∏ i : ι, blockOpenCut n (p i U) :=
      Finset.prod_nonneg fun i _ => blockOpenCut_nonneg n (p i U)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    calc
      _ ≤ ∏ _i : ι, (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun i _ => blockOpenCut_nonneg n (p i U))
          (fun i _ => blockOpenCut_le_one n (p i U))
      _ = _ := Finset.prod_const_one
  · filter_upwards [] with U
    by_cases hU : U ∈ A
    · have hfin : ∀ᶠ n : ℕ in atTop, ∀ i, blockOpenCut n (p i U) = 1 :=
        eventually_all.mpr fun i => blockOpenCut_eventually_eq_one (hU i)
      rw [Set.indicator_of_mem hU]
      apply tendsto_const_nhds.congr'
      filter_upwards [hfin] with n hn
      simp only [hn, Finset.prod_const_one]
    · have hnall : ¬ ∀ i, 0 < p i U := hU
      obtain ⟨i, hi⟩ := not_forall.mp hnall
      rw [Set.indicator_of_notMem hU]
      apply tendsto_const_nhds.congr'
      exact Eventually.of_forall fun n =>
        (Finset.prod_eq_zero (Finset.mem_univ i) (blockOpenCut_eq_zero n (le_of_not_gt hi))).symm

/-- Open-event chessboard bound (the probability form of Biskup Eq. (5.35))
for continuous real local thresholds on actual closed Wilson blocks. -/
theorem wilson_rectBlock_openEvents_chessboard (N : ℕ) (L M k : Fin 4 → ℕ)
    [∀ i, NeZero (L i)] [∀ i, NeZero (M i)]
    (hL : ∀ i, L i = 2 * (M i * k i)) (hk : ∀ i, 0 < k i) (β : ℝ)
    (p : WilsonBlockIndex M → GaugeConfig N L → ℝ)
    (hp_cont : ∀ t, Continuous (p t))
    (hp_supp : ∀ t U₁ U₂,
      (∀ e : Link4D L, IsWilsonClosedBlockLink k e → U₁ e = U₂ e) →
        p t U₁ = p t U₂) :
    ((wilsonMeasure N L β).real
      {U | ∀ s : WilsonBlockIndex M, 0 < wilsonRectBlockPlace hL s (p s) U}) ^
        Fintype.card (WilsonBlockIndex M) ≤
      ∏ t : WilsonBlockIndex M, (wilsonMeasure N L β).real
        {U | ∀ s : WilsonBlockIndex M, 0 < wilsonRectBlockPlace hL s (p t) U} := by
  let B := WilsonBlockIndex M
  let μ := wilsonMeasure N L β
  let f (n : ℕ) (s : B) (U : GaugeConfig N L) := blockOpenCut n (p s U)
  have hc (n : ℕ) (s : B) : Continuous (f n s) :=
    (continuous_blockOpenCut n).comp (hp_cont s)
  have hs (n : ℕ) (s : B) (U₁ U₂ : GaugeConfig N L)
      (hU : ∀ e, IsWilsonClosedBlockLink k e → U₁ e = U₂ e) : f n s U₁ = f n s U₂ :=
    congrArg (blockOpenCut n) (hp_supp s U₁ U₂ hU)
  let W (v : B → B) (n : ℕ) := wilsonExpectation N L β (fun U => ∏ s : B,
    wilsonRectBlockPlace hL s (f n (v s)) U)
  let Q (v : B → B) := μ.real {U | ∀ s : B, 0 < wilsonRectBlockPlace hL s (p (v s)) U}
  have hlim (v : B → B) : Tendsto (W v) atTop (𝓝 (Q v)) := by
    have hcv (s : B) : Continuous (wilsonRectBlockPlace hL s (p (v s))) :=
      (hp_cont (v s)).comp (continuous_wilsonBlockMoveOn hL Finset.univ s)
    convert tendsto_blockOpenCut_prod_integral (μ := μ)
      (fun s : B => wilsonRectBlockPlace hL s (p (v s))) hcv using 1
    funext n
    exact (integral_wilsonMeasure β _).symm
  have hL' := ((hlim id).abs).pow (Fintype.card B)
  have hQ : 0 ≤ Q id := ENNReal.toReal_nonneg
  rw [abs_of_nonneg hQ] at hL'
  have hR' := tendsto_finsetProd Finset.univ (fun t : B => fun _ => hlim (fun _ => t))
  exact le_of_tendsto_of_tendsto hL' hR' (Eventually.of_forall fun n =>
    wilson_rectBlock_chessboard N L M k hL hk β (f n) (hc n) (hs n))


/-- The block Peierls input for a prescribed set of blocks. Its right side
uses the probability of the fully disseminated open event, not an
independence hypothesis on the blocks. -/
theorem wilson_rectBlock_openEvent_contour_pow_le (N : ℕ) (L M k : Fin 4 → ℕ)
    [∀ i, NeZero (L i)] [∀ i, NeZero (M i)]
    (hL : ∀ i, L i = 2 * (M i * k i)) (hk : ∀ i, 0 < k i) (β : ℝ)
    (p : GaugeConfig N L → ℝ) (hp_cont : Continuous p)
    (hp_supp : ∀ U₁ U₂,
      (∀ e : Link4D L, IsWilsonClosedBlockLink k e → U₁ e = U₂ e) → p U₁ = p U₂)
    (S : Finset (WilsonBlockIndex M)) :
    ((wilsonMeasure N L β).real {U | ∀ s ∈ S, 0 < wilsonRectBlockPlace hL s p U}) ^
        Fintype.card (WilsonBlockIndex M) ≤
      ((wilsonMeasure N L β).real
        {U | ∀ s : WilsonBlockIndex M, 0 < wilsonRectBlockPlace hL s p U}) ^ S.card := by
  classical
  let B := WilsonBlockIndex M
  let μ := wilsonMeasure N L β
  let q (s : B) : GaugeConfig N L → ℝ := if s ∈ S then p else fun _ => 1
  have hq_cont (s : B) : Continuous (q s) := by
    by_cases h : s ∈ S
    · simpa [q, h] using hp_cont
    · simpa only [q, h, ↓reduceIte] using (continuous_const : Continuous fun _ : GaugeConfig N L => (1 : ℝ))
  have hq_supp (s : B) (U₁ U₂ : GaugeConfig N L)
      (hU : ∀ e, IsWilsonClosedBlockLink k e → U₁ e = U₂ e) : q s U₁ = q s U₂ := by
    by_cases h : s ∈ S
    · simpa [q, h] using hp_supp U₁ U₂ hU
    · simp only [q, h, ↓reduceIte]
  have h := wilson_rectBlock_openEvents_chessboard N L M k hL hk β q hq_cont hq_supp
  have hleft : {U | ∀ s : B, 0 < wilsonRectBlockPlace hL s (q s) U} =
      {U | ∀ s ∈ S, 0 < wilsonRectBlockPlace hL s p U} := by
    ext U
    constructor
    · intro hU s hs
      simpa [q, hs] using hU s
    · intro hU s
      by_cases hs : s ∈ S
      · simpa [q, hs] using hU s hs
      · simpa only [q, hs, ↓reduceIte, wilsonRectBlockPlace] using (zero_lt_one : (0 : ℝ) < 1)
  have hright (t : B) : μ.real {U | ∀ s : B, 0 < wilsonRectBlockPlace hL s (q t) U} =
      if t ∈ S then μ.real {U | ∀ s : B, 0 < wilsonRectBlockPlace hL s p U} else 1 := by
    by_cases ht : t ∈ S
    · simp only [q, ht, ↓reduceIte]
    · simp [q, ht, wilsonRectBlockPlace, Measure.real]
  change (μ.real {U | ∀ s : B, 0 < wilsonRectBlockPlace hL s (q s) U}) ^
    Fintype.card B ≤ ∏ t : B, μ.real {U | ∀ s : B, 0 < wilsonRectBlockPlace hL s (q t) U} at h
  simp_rw [hleft, hright] at h
  have hfilter : (Finset.univ : Finset B).filter (fun t => t ∈ S) = S := by ext; simp
  rwa [← Finset.prod_filter, hfilter, Finset.prod_const] at h

end TruthMines.Core.MeasureTheory.GaugeTheory
