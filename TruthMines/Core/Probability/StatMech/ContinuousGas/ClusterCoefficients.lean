module

public import Mathlib.Data.Fintype.Sort
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Taylor coefficients of the correlation functions of a classical gas

Consider particles in a measure space `(X, μ)` with a pair interaction which is given by its
Boltzmann factors `g x y`, for example `g x y = exp (-β φ (x - y))`. In a finite volume, divide the
partition function with additional fixed particles at the entries of a list `L` by the partition
function. The quotient is a power series in the activity `z`. The Kirkwood–Salsburg equations
determine its coefficients recursively. The recursion makes sense in infinite volume too, so we take
it as the definition of the coefficients (`clusterCoeff`).

* `IsStableFactor g b`: stability. The product of `g` over all pairs from `n` points is at most
  `b ^ n`.
* `IsRegularFactor g μ C`: regularity. The integral of `|g x y - 1|` in `y` is at most `C`.
* `volumeCoeff_cons`: the Kirkwood–Salsburg equations for the partition functions with fixed
  particles in a finite volume.
* `volumeCoeff_eq_sum`: in a finite volume, `clusterCoeff` gives the coefficients of the quotient of
  the two partition functions.
* `clusterCoeff_perm_of_isFiniteMeasure`: in a finite volume, the coefficients do not depend on the
  order of the particles.

References: O. Penrose, *Convergence of fugacity expansions for fluids and lattice gases*, J. Math.
Phys. 4 (1963) 1312–1320; D. Ruelle, *Correlation functions of classical gases*, Ann. Phys. 25
(1963) 109–120; D. Ruelle, *Statistical Mechanics: Rigorous Results*, Benjamin, 1969, Chapter 4.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech.ContinuousGas

open Finset MeasureTheory
open scoped Nat

variable {X : Type*}

/-- The product of `g x y` over all pairs of entries of a list. -/
def pairWeight (g : X → X → ℝ) : List X → ℝ
  | [] => 1
  | x :: L => (L.map (g x)).prod * pairWeight g L

theorem pairWeight_perm {g : X → X → ℝ} (hg : ∀ x y, g x y = g y x) {L L' : List X}
    (h : L.Perm L') : pairWeight g L = pairWeight g L' := by
  induction h with
  | nil => rfl
  | cons x h ih => rw [pairWeight, pairWeight, ih, (h.map (g x)).prod_eq]
  | swap x y L =>
    simp only [pairWeight, List.map_cons, List.prod_cons, hg y x]
    ring
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem pairWeight_ofFn (g : X → X → ℝ) {n : ℕ} (v : Fin n → X) :
    pairWeight g (List.ofFn v) = ∏ i, ∏ j ∈ Ioi i, g (v i) (v j) := by
  induction n with
  | zero => simp [pairWeight]
  | succ n ih =>
    rw [List.ofFn_succ, pairWeight, ih, Fin.prod_univ_succ, Fin.prod_Ioi_zero, List.map_ofFn,
      List.prod_ofFn]
    simp only [Fin.prod_Ioi_succ, Function.comp_apply]

variable [MeasurableSpace X]

/-- The coefficients of the reduced correlation functions, defined by the Kirkwood–Salsburg
recursion. -/
noncomputable def clusterCoeff (g : X → X → ℝ) (μ : Measure X) : ℕ → List X → ℝ
  | 0, [] => 1
  | _ + 1, [] => 0
  | k, x :: L => (L.map (g x)).prod * ∑ m : Fin (k + 1), ((m : ℕ)! : ℝ)⁻¹ *
      ∫ u : Fin m → X, (∏ i, (g x (u i) - 1)) * clusterCoeff g μ (k - m) (L ++ List.ofFn u)
        ∂Measure.pi fun _ ↦ μ
termination_by k L => (k, L.length)
decreasing_by
  rcases Nat.eq_zero_or_pos (m : ℕ) with h | h
  · have h₁ : k - (m : ℕ) = k := by omega
    simp only [h₁]
    exact Prod.Lex.right _ (by simp [h])
  · exact Prod.Lex.left _ _ (by omega)

theorem measurable_pairFactor {g : X → X → ℝ} (hg : Measurable (Function.uncurry g))
    {Ω : Type*} [MeasurableSpace Ω] {a b : Ω → X} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun ω ↦ g (a ω) (b ω) :=
  hg.comp (ha.prodMk hb)

/-- `F` is measurable as a function of the entries of a list. -/
def MeasurableOnTuples (F : List X → ℝ) : Prop :=
  ∀ n, Measurable fun v : Fin n → X ↦ F (List.ofFn v)

theorem measurable_finAppend (m n : ℕ) :
    Measurable fun p : (Fin m → X) × (Fin n → X) ↦ Fin.append p.1 p.2 := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  induction i using Fin.addCases with
  | left i =>
    simp only [Fin.append_left]
    exact (measurable_pi_apply i).comp measurable_fst
  | right i =>
    simp only [Fin.append_right]
    exact (measurable_pi_apply i).comp measurable_snd

theorem MeasurableOnTuples.append {F : List X → ℝ} (hF : MeasurableOnTuples F) (m n : ℕ) :
    Measurable fun p : (Fin m → X) × (Fin n → X) ↦ F (List.ofFn p.1 ++ List.ofFn p.2) := by
  simpa only [Function.comp_def, List.ofFn_fin_append] using
    (hF (m + n)).comp (measurable_finAppend m n)

theorem measurableOnTuples_pairWeight {g : X → X → ℝ} (hg : Measurable (Function.uncurry g)) :
    MeasurableOnTuples (pairWeight g) := by
  intro n
  simp only [pairWeight_ofFn]
  exact Finset.measurable_prod _ fun i _ ↦ Finset.measurable_prod _ fun j _ ↦
    measurable_pairFactor hg (measurable_pi_apply i) (measurable_pi_apply j)

theorem measurableOnTuples_clusterCoeff {g : X → X → ℝ} (hg : Measurable (Function.uncurry g))
    (μ : Measure X) [SigmaFinite μ] (k : ℕ) : MeasurableOnTuples (clusterCoeff g μ k) := by
  induction k using Nat.strong_induction_on with | _ k ihk
  intro n
  induction n with
  | zero =>
    have : (fun v : Fin 0 → X ↦ clusterCoeff g μ k (List.ofFn v)) =
        fun _ ↦ clusterCoeff g μ k [] := by simp
    rw [this]
    exact measurable_const
  | succ n ihn =>
    simp only [List.ofFn_succ, clusterCoeff, List.map_ofFn, List.prod_ofFn, Function.comp_apply]
    refine (Finset.measurable_prod _ fun i _ ↦ measurable_pairFactor hg
      (measurable_pi_apply _) (measurable_pi_apply _)).mul
        (Finset.measurable_sum _ fun m _ ↦ Measurable.const_mul ?_ _)
    have hsucc : Measurable fun v : Fin (n + 1) → X ↦ fun i : Fin n ↦ v i.succ :=
      measurable_pi_iff.2 fun i ↦ measurable_pi_apply _
    have h₁ : Measurable fun p : (Fin (n + 1) → X) × (Fin m → X) ↦
        ∏ i, (g (p.1 0) (p.2 i) - 1) :=
      Finset.measurable_prod _ fun i _ ↦ (measurable_pairFactor hg ((measurable_pi_apply 0).comp
        measurable_fst) ((measurable_pi_apply i).comp measurable_snd)).sub_const 1
    have h₂ : Measurable fun p : (Fin (n + 1) → X) × (Fin m → X) ↦
        clusterCoeff g μ (k - m) (List.ofFn (fun i ↦ p.1 (Fin.succ i)) ++ List.ofFn p.2) := by
      obtain ⟨_ | m, hm⟩ := m
      · simp only [List.ofFn_zero, List.append_nil, Nat.sub_zero]
        exact ihn.comp (hsucc.comp measurable_fst)
      · exact ((ihk (k - (m + 1)) (by omega)).append n (m + 1)).comp
          ((hsucc.comp measurable_fst).prodMk measurable_snd)
    exact ((h₁.mul h₂).stronglyMeasurable.integral_prod_right').measurable

theorem clusterCoeff_nil (g : X → X → ℝ) (μ : Measure X) (k : ℕ) :
    clusterCoeff g μ k [] = if k = 0 then 1 else 0 := by
  cases k <;> simp [clusterCoeff]

theorem clusterCoeff_cons (g : X → X → ℝ) (μ : Measure X) (k : ℕ) (x : X) (L : List X) :
    clusterCoeff g μ k (x :: L) = (L.map (g x)).prod * ∑ m : Fin (k + 1), ((m : ℕ)! : ℝ)⁻¹ *
      ∫ u : Fin m → X, (∏ i, (g x (u i) - 1)) * clusterCoeff g μ (k - m) (L ++ List.ofFn u)
        ∂Measure.pi fun _ ↦ μ := by
  rw [clusterCoeff]

/-- The integral of `|g x y - 1|` in `y` is finite, and at most `C` for every `x`. -/
def IsRegularFactor (g : X → X → ℝ) (μ : Measure X) (C : ℝ) : Prop :=
  ∀ x, Integrable (fun y ↦ g x y - 1) μ ∧ ∫ y, |g x y - 1| ∂μ ≤ C

theorem IsRegularFactor.nonneg [Nonempty X] {g : X → X → ℝ} {μ : Measure X} {C : ℝ}
    (h : IsRegularFactor g μ C) : 0 ≤ C :=
  (integral_nonneg fun _ ↦ abs_nonneg _).trans (h (Classical.arbitrary X)).2

theorem IsRegularFactor.restrict {g : X → X → ℝ} {μ : Measure X} {C : ℝ}
    (h : IsRegularFactor g μ C) (Λ : Set X) : IsRegularFactor g (μ.restrict Λ) C := fun x ↦
  ⟨(h x).1.restrict, (setIntegral_le_integral (h x).1.abs
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)).trans (h x).2⟩

theorem IsRegularFactor.integral_abs_mul_le {g : X → X → ℝ} {μ : Measure X} [SigmaFinite μ] {C : ℝ}
    (h : IsRegularFactor g μ C) (x : X) {m : ℕ} {F : (Fin m → X) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ u, |F u| ≤ M) :
    ∫ u : Fin m → X, |(∏ i, (g x (u i) - 1)) * F u| ∂Measure.pi (fun _ ↦ μ) ≤ C ^ m * M := by
  have h₁ : Integrable (fun u : Fin m → X ↦ ∏ i, |g x (u i) - 1|) (Measure.pi fun _ ↦ μ) :=
    Integrable.fintype_prod fun _ ↦ (h x).1.abs
  calc ∫ u : Fin m → X, |(∏ i, (g x (u i) - 1)) * F u| ∂Measure.pi (fun _ ↦ μ)
      ≤ ∫ u : Fin m → X, (∏ i, |g x (u i) - 1|) * M ∂Measure.pi fun _ ↦ μ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (h₁.mul_const M) (Filter.Eventually.of_forall fun u ↦ ?_)
        dsimp only
        rw [abs_mul, Finset.abs_prod]
        exact mul_le_mul_of_nonneg_left (hF u) (prod_nonneg fun _ _ ↦ abs_nonneg _)
    _ = (∫ y, |g x y - 1| ∂μ) ^ m * M := by
        rw [integral_mul_const, integral_fintype_prod_eq_pow (fun y ↦ |g x y - 1|),
          Fintype.card_fin]
    _ ≤ C ^ m * M := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (integral_nonneg fun _ ↦ abs_nonneg _) (h x).2 m) hM

/-- A bound for the integral of a function against the product of the `g x (u i) - 1`. -/
theorem IsRegularFactor.abs_integral_le {g : X → X → ℝ} {μ : Measure X} [SigmaFinite μ] {C : ℝ}
    (h : IsRegularFactor g μ C) (x : X) {m : ℕ} {F : (Fin m → X) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ u, |F u| ≤ M) :
    |∫ u : Fin m → X, (∏ i, (g x (u i) - 1)) * F u ∂Measure.pi fun _ ↦ μ| ≤ C ^ m * M :=
  abs_integral_le_integral_abs.trans (h.integral_abs_mul_le x hM hF)

theorem IsRegularFactor.integrable_mul {g : X → X → ℝ} {μ : Measure X} [SigmaFinite μ] {C : ℝ}
    (h : IsRegularFactor g μ C) (x : X) {m : ℕ} {F : (Fin m → X) → ℝ} {M : ℝ}
    (hF : ∀ u, |F u| ≤ M) (hFm : Measurable F) :
    Integrable (fun u : Fin m → X ↦ (∏ i, (g x (u i) - 1)) * F u) (Measure.pi fun _ ↦ μ) :=
  (Integrable.fintype_prod (f := fun _ y ↦ g x y - 1) fun _ ↦ (h x).1).mul_bdd
    hFm.aestronglyMeasurable (Filter.Eventually.of_forall hF)

/-- `F` is bounded on the lists of any given length. -/
def BoundedOnTuples (F : List X → ℝ) : Prop :=
  ∀ n, ∃ M, 0 ≤ M ∧ ∀ L : List X, L.length = n → |F L| ≤ M

/-- The coefficients are bounded on lists of a given length. The bound does not depend on the
measure. -/
theorem exists_abs_clusterCoeff_le {g : X → X → ℝ} {G : ℝ} (hG : ∀ x y, |g x y| ≤ G) (C : ℝ)
    (k n : ℕ) : ∃ M, 0 ≤ M ∧ ∀ (μ : Measure X) [SigmaFinite μ], IsRegularFactor g μ C →
      ∀ L : List X, L.length = n → |clusterCoeff g μ k L| ≤ M := by
  induction k using Nat.strong_induction_on generalizing n with | _ k ihk
  induction n with
  | zero =>
    refine ⟨1, zero_le_one, fun μ _ _ L hL ↦ ?_⟩
    rw [List.length_eq_zero_iff.1 hL, clusterCoeff_nil]
    split_ifs <;> simp
  | succ n ihn =>
    have h (m : Fin (k + 1)) : ∃ M, 0 ≤ M ∧ ∀ (μ : Measure X) [SigmaFinite μ],
        IsRegularFactor g μ C → ∀ L : List X, L.length = n + m →
          |clusterCoeff g μ (k - m) L| ≤ M := by
      rcases Nat.eq_zero_or_pos (m : ℕ) with h | h
      · simpa only [h, Nat.sub_zero, Nat.add_zero] using ihn
      · exact ihk _ (by omega) _
    choose M hM₀ hM using h
    refine ⟨|G| ^ n * ∑ m : Fin (k + 1), ((m : ℕ)! : ℝ)⁻¹ * (|C| ^ (m : ℕ) * M m),
      mul_nonneg (by positivity) (sum_nonneg fun m _ ↦ mul_nonneg (by positivity)
        (mul_nonneg (by positivity) (hM₀ m))), fun μ _ hμ L hL ↦ ?_⟩
    obtain ⟨x, L, rfl⟩ := List.exists_cons_of_length_eq_add_one hL
    have hL' := hL
    replace hL : L.length = n := by simpa using hL
    rw [clusterCoeff_cons, abs_mul]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
    · rw [← hL]
      clear hL hL'
      induction L with
      | nil => simp
      | cons y L ih =>
        rw [List.map_cons, List.prod_cons, abs_mul, List.length_cons, pow_succ']
        exact mul_le_mul ((hG x y).trans (le_abs_self G)) ih (abs_nonneg _) (abs_nonneg _)
    · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((m : ℕ)! : ℝ)⁻¹)]
      have hC : C ≤ |C| := le_abs_self C
      have : Nonempty X := ⟨x⟩
      refine mul_le_mul_of_nonneg_left ((hμ.abs_integral_le x (hM₀ m) fun u ↦
        hM m μ hμ _ (by simp [hL])).trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hμ.nonneg hC _) (hM₀ m)

/-- Integrals over `Fin (m + n) → X`, for any splitting of the coordinates into `m` and `n`. -/
theorem integral_comp_sumElim {k m n : ℕ} (e : Fin m ⊕ Fin n ≃ Fin k) (μ : Measure X)
    [SigmaFinite μ] (F : (Fin k → X) → ℝ) :
    ∫ u, F u ∂(Measure.pi fun _ : Fin k ↦ μ) =
      ∫ p : (Fin m → X) × (Fin n → X), F (Sum.elim p.1 p.2 ∘ e.symm)
        ∂(Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ μ) := by
  rw [← (measurePreserving_piCongrLeft (fun _ : Fin k ↦ μ) e).integral_comp',
    ← (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Fin n ↦ μ)).integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only
  congr 1
  ext i
  obtain ⟨j, rfl⟩ := e.surjective i
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply, Function.comp_apply,
    Equiv.symm_apply_apply]
  cases j <;> rfl

omit [MeasurableSpace X] in
theorem ofFn_sumElim_perm {k m n : ℕ} (e : Fin m ⊕ Fin n ≃ Fin k) (v : Fin m → X)
    (w : Fin n → X) :
    (List.ofFn (Sum.elim v w ∘ e.symm)).Perm (List.ofFn v ++ List.ofFn w) := by
  have h : k = m + n := by simpa using (Fintype.card_congr e).symm
  subst h
  rw [← List.ofFn_fin_append]
  have : Sum.elim v w ∘ e.symm = Fin.append v w ∘ (e.symm.trans finSumFinEquiv) := by
    ext i
    simp only [Function.comp_apply, Equiv.trans_apply]
    cases e.symm i <;> simp
  rw [this]
  exact Equiv.Perm.ofFn_comp_perm _ _

theorem MeasurableOnTuples.append_left {F : List X → ℝ} (hF : MeasurableOnTuples F)
    (L : List X) : MeasurableOnTuples fun L' ↦ F (L ++ L') := fun n ↦ by
  simpa only [Function.comp_def, List.ofFn_get, id] using
    (hF.append L.length n).comp (measurable_const (a := L.get) |>.prodMk measurable_id)

/-- **The binomial formula for symmetric functions.** Expand the product of the `1 + h (u i)` in an
integral over `k` variables. The variables which carry a factor `h` can be put first. -/
theorem integral_prod_one_add_mul (μ : Measure X) [IsFiniteMeasure μ] {h : X → ℝ}
    (hh : Integrable h μ) {F : List X → ℝ} (hF : MeasurableOnTuples F) (hb : BoundedOnTuples F)
    (hperm : ∀ L L' : List X, L.Perm L' → F L = F L') (k : ℕ) :
    ∫ u : Fin k → X, (∏ i, (1 + h (u i))) * F (List.ofFn u) ∂(Measure.pi fun _ ↦ μ) =
      ∑ m ∈ range (k + 1), (k.choose m : ℝ) * ∫ v : Fin m → X, (∏ i, h (v i)) *
        ∫ w : Fin (k - m) → X, F (List.ofFn v ++ List.ofFn w) ∂(Measure.pi fun _ ↦ μ)
          ∂(Measure.pi fun _ ↦ μ) := by
  set A : ℕ → ℝ := fun m ↦ ∫ v : Fin m → X, (∏ i, h (v i)) *
        ∫ w : Fin (k - m) → X, F (List.ofFn v ++ List.ofFn w) ∂(Measure.pi fun _ ↦ μ)
          ∂(Measure.pi fun _ ↦ μ) with hA
  obtain ⟨M, -, hM⟩ := hb k
  have h₁ (S : Finset (Fin k)) : Integrable
      (fun u : Fin k → X ↦ (∏ i ∈ S, h (u i)) * F (List.ofFn u)) (Measure.pi fun _ ↦ μ) := by
    have h₂ : Integrable (fun u : Fin k → X ↦ ∏ i, (if i ∈ S then h else fun _ ↦ 1) (u i))
        (Measure.pi fun _ ↦ μ) := by
      refine Integrable.fintype_prod (f := fun i : Fin k ↦ if i ∈ S then h else fun _ ↦ 1)
        fun i ↦ ?_
      split_ifs
      · exact hh
      · exact integrable_const _
    have h₃ : (fun u : Fin k → X ↦ ∏ i, (if i ∈ S then h else fun _ ↦ 1) (u i)) =
        fun u ↦ ∏ i ∈ S, h (u i) := by
      ext u
      rw [← Fintype.prod_ite_mem S]
      exact prod_congr rfl fun i _ ↦ by split_ifs <;> rfl
    rw [h₃] at h₂
    exact h₂.mul_bdd (hF k).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ hM _ (by simp))
  have h₂ (S : Finset (Fin k)) :
      ∫ u : Fin k → X, (∏ i ∈ S, h (u i)) * F (List.ofFn u) ∂(Measure.pi fun _ ↦ μ) = A #S := by
    have hS : #Sᶜ = k - #S := by rw [card_compl, Fintype.card_fin]
    have hk : #S + (k - #S) = k := by
      have := card_le_univ S
      rw [Fintype.card_fin] at this
      omega
    set e := finSumEquivOfFinset rfl hS
    rw [integral_comp_sumElim e]
    have h₃ (p : (Fin #S → X) × (Fin (k - #S) → X)) :
        (∏ i ∈ S, h ((Sum.elim p.1 p.2 ∘ e.symm) i)) *
          F (List.ofFn (Sum.elim p.1 p.2 ∘ e.symm)) =
        (∏ i, h (p.1 i)) * F (List.ofFn p.1 ++ List.ofFn p.2) := by
      rw [hperm _ _ (ofFn_sumElim_perm e p.1 p.2)]
      congr 1
      have h₄ := prod_map univ (S.orderEmbOfFin rfl).toEmbedding
        fun i ↦ h ((Sum.elim p.1 p.2 ∘ e.symm) i)
      rw [S.map_orderEmbOfFin_univ rfl] at h₄
      rw [h₄]
      refine prod_congr rfl fun i _ ↦ ?_
      have : e.symm (S.orderEmbOfFin rfl i) = Sum.inl i := by
        rw [Equiv.symm_apply_eq]
        exact (finSumEquivOfFinset_inl rfl hS i).symm
      simp [this]
    simp only [h₃]
    rw [integral_prod]
    · simp only [hA, integral_const_mul]
    · have h₄ : Integrable (fun v : Fin #S → X ↦ ∏ i, h (v i)) (Measure.pi fun _ ↦ μ) :=
        Integrable.fintype_prod fun _ ↦ hh
      exact (h₄.comp_fst _).mul_bdd (hF.append _ _).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ hM _ (by simp [hk]))
  simp only [prod_one_add, sum_mul]
  rw [integral_finsetSum _ fun S _ ↦ h₁ S, sum_congr rfl fun S _ ↦ h₂ S, sum_powerset_apply_card]
  simp [nsmul_eq_mul, hA]

/-- The Taylor coefficients in the activity of the partition function of a gas in a finite volume
in which particles are fixed at the entries of `L`. -/
noncomputable def volumeCoeff (g : X → X → ℝ) (μ : Measure X) (k : ℕ) (L : List X) : ℝ :=
  (k ! : ℝ)⁻¹ * ∫ w : Fin k → X, pairWeight g (L ++ List.ofFn w) ∂Measure.pi fun _ ↦ μ

/-- A symmetric measurable function `g ≥ 0` for which the product of `g` over all pairs from `n`
points is at most `b ^ n`. For `g x y = exp (-β φ (x - y))` this is the stability of the pair
potential `φ`. -/
structure IsStableFactor (g : X → X → ℝ) (b : ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ g x y
  symm : ∀ x y, g x y = g y x
  measurable : Measurable (Function.uncurry g)
  weight_le : ∀ L, pairWeight g L ≤ b ^ L.length

namespace IsStableFactor

variable {g : X → X → ℝ} {b : ℝ}

theorem weight_nonneg (hg : IsStableFactor g b) (L : List X) : 0 ≤ pairWeight g L := by
  induction L with
  | nil => simp [pairWeight]
  | cons x L ih =>
    refine mul_nonneg (List.prod_nonneg fun a ha ↦ ?_) ih
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 ha
    exact hg.nonneg x y

theorem one_le [Nonempty X] (hg : IsStableFactor g b) : 1 ≤ b := by
  simpa [pairWeight] using hg.weight_le [Classical.arbitrary X]

theorem abs_le (hg : IsStableFactor g b) (x y : X) : |g x y| ≤ b ^ 2 := by
  rw [abs_of_nonneg (hg.nonneg x y)]
  simpa [pairWeight] using hg.weight_le [x, y]

theorem abs_weight_le (hg : IsStableFactor g b) (L : List X) :
    |pairWeight g L| ≤ b ^ L.length := by
  rw [abs_of_nonneg (hg.weight_nonneg L)]
  exact hg.weight_le L

end IsStableFactor

theorem volumeCoeff_zero (g : X → X → ℝ) (μ : Measure X) (L : List X) :
    volumeCoeff g μ 0 L = pairWeight g L := by
  simp [volumeCoeff, measureReal_def]

theorem volumeCoeff_perm {g : X → X → ℝ} (hg : ∀ x y, g x y = g y x) (μ : Measure X) (k : ℕ)
    {L L' : List X} (h : L.Perm L') : volumeCoeff g μ k L = volumeCoeff g μ k L' := by
  simp only [volumeCoeff, pairWeight_perm hg (h.append_right _)]

/-- The **Kirkwood–Salsburg equations** in a finite volume, for the Taylor coefficients. -/
theorem volumeCoeff_cons {g : X → X → ℝ} {b C : ℝ} (hg : IsStableFactor g b) {μ : Measure X}
    [IsFiniteMeasure μ] (hμ : IsRegularFactor g μ C) (k : ℕ) (x : X) (L : List X) :
    volumeCoeff g μ k (x :: L) = (L.map (g x)).prod * ∑ m : Fin (k + 1), ((m : ℕ)! : ℝ)⁻¹ *
      ∫ u : Fin m → X, (∏ i, (g x (u i) - 1)) * volumeCoeff g μ (k - m) (L ++ List.ofFn u)
        ∂Measure.pi fun _ ↦ μ := by
  have : Nonempty X := ⟨x⟩
  have h₁ (w : Fin k → X) : pairWeight g (x :: L ++ List.ofFn w) =
      (L.map (g x)).prod * ((∏ i, (1 + (g x (w i) - 1))) * pairWeight g (L ++ List.ofFn w)) := by
    rw [List.cons_append, pairWeight, List.map_append, List.prod_append, List.map_ofFn,
      List.prod_ofFn, mul_assoc]
    simp
  have h₂ := integral_prod_one_add_mul μ (hμ x).1
    ((measurableOnTuples_pairWeight hg.measurable).append_left L)
    (fun n ↦ ⟨b ^ (L.length + n), pow_nonneg (zero_le_one.trans hg.one_le) _, fun L' hL' ↦ by
      simpa [hL'] using hg.abs_weight_le (L ++ L')⟩)
    (fun L₁ L₂ h ↦ pairWeight_perm hg.symm (h.append_left L)) k
  simp only [volumeCoeff, h₁]
  rw [integral_const_mul, h₂, mul_left_comm, mul_sum, sum_range]
  congr 1
  refine sum_congr rfl fun m _ ↦ ?_
  have hm : (m : ℕ) ≤ k := by omega
  simp only [mul_left_comm _ (((k - m)! : ℕ) : ℝ)⁻¹, integral_const_mul, List.append_assoc]
  rw [← mul_assoc, ← mul_assoc, Nat.cast_choose ℝ hm]
  congr 1
  have := Nat.factorial_ne_zero k
  field_simp

/-- Two ways to sum over the triples with a given sum. -/
theorem sum_antidiagonal_assoc (k : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    ∑ p ∈ antidiagonal k, ∑ q ∈ antidiagonal p.2, f p.1 q.1 q.2 =
      ∑ p ∈ antidiagonal k, ∑ q ∈ antidiagonal p.1, f q.1 q.2 p.2 := by
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun a ↦ ⟨(a.1.1 + a.2.1, a.2.2), (a.1.1, a.2.1)⟩)
    (fun a ↦ ⟨(a.2.1, a.2.2 + a.1.2), (a.2.2, a.1.2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, c, d⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h ⊢
    exact ⟨by omega, trivial⟩
  · rintro ⟨⟨a, b⟩, c, d⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h ⊢
    exact ⟨by omega, trivial⟩
  · rintro ⟨⟨a, b⟩, c, d⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h
    obtain ⟨-, rfl⟩ := h
    rfl
  · rintro ⟨⟨a, b⟩, c, d⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h
    obtain ⟨-, rfl⟩ := h
    rfl
  · rintro ⟨⟨a, b⟩, c, d⟩ -
    rfl

theorem sum_fin_eq_sum_antidiagonal (k : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ m : Fin (k + 1), f m (k - m) = ∑ p ∈ antidiagonal k, f p.1 p.2 := by
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range]

/-- The recursion is linear: it holds for the convolution of the coefficients with any sequence. -/
theorem sum_antidiagonal_clusterCoeff_cons {g : X → X → ℝ} {b C : ℝ} (hg : IsStableFactor g b)
    {μ : Measure X} [SigmaFinite μ] (hμ : IsRegularFactor g μ C) (c : ℕ → ℝ) (k : ℕ) (x : X)
    (L : List X) :
    ∑ p ∈ antidiagonal k, clusterCoeff g μ p.1 (x :: L) * c p.2 =
      (L.map (g x)).prod * ∑ m : Fin (k + 1), ((m : ℕ)! : ℝ)⁻¹ *
        ∫ u : Fin m → X, (∏ i, (g x (u i) - 1)) *
          ∑ p ∈ antidiagonal (k - m), clusterCoeff g μ p.1 (L ++ List.ofFn u) * c p.2
            ∂Measure.pi fun _ ↦ μ := by
  set I : ℕ → ℕ → ℝ := fun m i ↦ (m ! : ℝ)⁻¹ * ∫ u : Fin m → X, (∏ j, (g x (u j) - 1)) *
    clusterCoeff g μ i (L ++ List.ofFn u) ∂Measure.pi fun _ ↦ μ with hI
  have h₁ (m : ℕ) (j : ℕ) : (m ! : ℝ)⁻¹ * ∫ u : Fin m → X, (∏ i, (g x (u i) - 1)) *
      ∑ p ∈ antidiagonal j, clusterCoeff g μ p.1 (L ++ List.ofFn u) * c p.2
        ∂(Measure.pi fun _ ↦ μ) = ∑ p ∈ antidiagonal j, I m p.1 * c p.2 := by
    simp only [mul_sum, ← mul_assoc]
    rw [integral_finsetSum, mul_sum]
    · refine sum_congr rfl fun p _ ↦ ?_
      rw [integral_mul_const, ← mul_assoc]
    · intro p _
      obtain ⟨M, -, hM⟩ := exists_abs_clusterCoeff_le hg.abs_le C p.1 (L.length + m)
      exact (hμ.integrable_mul x (fun u ↦ hM μ hμ _ (by simp))
        (((measurableOnTuples_clusterCoeff hg.measurable μ p.1).append_left L) m)).mul_const _
  rw [sum_congr rfl fun (m : Fin (k + 1)) _ ↦ h₁ m (k - m),
    sum_fin_eq_sum_antidiagonal k fun m l ↦ ∑ p ∈ antidiagonal l, I m p.1 * c p.2,
    sum_antidiagonal_assoc k fun m i j ↦ I m i * c j, mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [clusterCoeff_cons, sum_fin_eq_sum_antidiagonal p.1 I, ← sum_mul, mul_assoc]

theorem sum_antidiagonal_clusterCoeff_nil (g : X → X → ℝ) (μ : Measure X) (c : ℕ → ℝ) (k : ℕ) :
    ∑ p ∈ antidiagonal k, clusterCoeff g μ p.1 [] * c p.2 = c k := by
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ', sum_eq_zero]
  · simp [clusterCoeff_nil]
  · intro i _
    simp [clusterCoeff_nil]

/-- In a finite volume the coefficients `clusterCoeff` are the Taylor coefficients of the quotient
of the partition function with fixed particles at `L` and the partition function. -/
theorem volumeCoeff_eq_sum {g : X → X → ℝ} {b C : ℝ} (hg : IsStableFactor g b) {μ : Measure X}
    [IsFiniteMeasure μ] (hμ : IsRegularFactor g μ C) (k : ℕ) (L : List X) :
    volumeCoeff g μ k L =
      ∑ p ∈ antidiagonal k, clusterCoeff g μ p.1 L * volumeCoeff g μ p.2 [] := by
  induction k using Nat.strong_induction_on generalizing L with | _ k ihk
  induction L with
  | nil => exact (sum_antidiagonal_clusterCoeff_nil g μ (fun j ↦ volumeCoeff g μ j []) k).symm
  | cons x L ihL =>
    refine Eq.trans ?_
      (sum_antidiagonal_clusterCoeff_cons hg hμ (fun j ↦ volumeCoeff g μ j []) k x L).symm
    rw [volumeCoeff_cons hg hμ]
    congr 1
    refine sum_congr rfl fun ⟨m, hm⟩ _ ↦ ?_
    dsimp only
    congr 2
    ext u
    rcases m with _ | m
    · simp only [List.ofFn_zero, List.append_nil, Nat.sub_zero, ihL]
    · rw [ihk (k - (m + 1)) (by omega)]

/-- In a finite volume the coefficients are symmetric. -/
theorem clusterCoeff_perm_of_isFiniteMeasure {g : X → X → ℝ} {b C : ℝ} (hg : IsStableFactor g b)
    {μ : Measure X} [IsFiniteMeasure μ] (hμ : IsRegularFactor g μ C) (k : ℕ) {L L' : List X}
    (h : L.Perm L') : clusterCoeff g μ k L = clusterCoeff g μ k L' := by
  induction k using Nat.strong_induction_on with | _ k ih
  have h₁ (M : List X) : volumeCoeff g μ k M =
      ∑ i ∈ range k, clusterCoeff g μ i M * volumeCoeff g μ (k - i) [] + clusterCoeff g μ k M := by
    rw [volumeCoeff_eq_sum hg hμ k M, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ]
    simp [volumeCoeff_zero, pairWeight]
  have h₂ := volumeCoeff_perm hg.symm μ k h
  rw [h₁, h₁, sum_congr rfl fun i hi ↦ by rw [ih i (mem_range.1 hi)]] at h₂
  exact add_left_cancel h₂

end TruthMines.Core.Probability.StatMech.ContinuousGas
