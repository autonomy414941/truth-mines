/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.HorizonJetsAndCalibration
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.KroneckerTorus
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.DiophantineSubsequence

/-!
# All-Order 5D Horizon Jet Induction, 3D Dunajski–Lucietti–Colling Equation, and Kronecker Jet Promotion

Establishes without real analyticity (`C^ω`) and without any Diophantine hypothesis on
`(Ω₁, Ω₂) ∈ ℝ² \ {(0, 0)}`:

1. **5D Iterated Partial-Derivative & `u`-Jet Algebra (`iterPderiv5`, `IsHorFlatUpTo`, `IsUFlatUpTo`)**:
   ring closure, order-addition product laws, and a Cramer-free matrix-inverse jet transfer law
   (`∂_0 (G⁻¹) = - G⁻¹ (∂_0 G) G⁻¹`).
2. **Universal Bounded-Affinity Jet Upgrade & Simultaneous `E_{ab}(y) = 0` Derivation**:
   any `helixShift5`-invariant and `(2π, 2π)`-periodic smooth function on `collarBeltBox5 S` is
   uniformly bounded along `u ∈ ℝ` on `{r = 0}`, so `∂_0² K|_{r=0} = 0` forces `∂_0 K|_{r=0} = 0`
   for **every** `(Ω₁, Ω₂) ∈ ℝ²`. Applied to `Ric_{AB}|_{r=0} = 0` (`A, B ∈ {2, 3, 4}`), this
   simultaneously yields the intrinsic 3D Dunajski–Lucietti–Colling Einstein-twist equation
   `E_{ab}(y) = 0` on `(-1, 1)` and base order-1 `u`-flatness `IsUFlatUpTo V_reg 1`.
3. **All-Order Inductive Closure (`m' + 1 → m' + 2`) & Ambient/Kronecker Horizon Jet Promotion**:
   inductive upgrades via `Ric_{1B} = 0`, `Ric_{01} = 0`, and `Ric_{AB} = 0` establish
   `IsUFlatUpTo (collarBeltRegSet5 S g) m (G · α β)` for all `m : ℕ`, transferring to all-order
   ambient jet vanishing of `ℒ_K g` on `S.horizonSet5` (and, when `Ω₁ ≠ 0 ∧ Irrational (Ω₂ / Ω₁)`,
   all-order ambient jet vanishing of both `ℒ_{Z₁} g` and `ℒ_{Z₂} g` on `S.horizonSet5` via
   Kronecker torus density).
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Metric Set
open scoped ContDiff Real Topology

open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-! ### 1. Iterated Partial Derivatives `iterPderiv5`, `IsHorFlatUpTo`, and `IsUFlatUpTo` -/

/-- Iterated partial derivative `∂_{L_1} ⋯ ∂_{L_k} f` on `Vec5`. -/
def iterPderiv5 : List (Fin 5) → (Vec5 → ℝ) → Vec5 → ℝ
  | [], f => f
  | μ :: L, f => pderiv5 μ (iterPderiv5 L f)

lemma contDiffOn_pderiv5_of_isOpen {V : Set Vec5} (hOpen : IsOpen V)
    {f : Vec5 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f V) (μ : Fin 5) :
    ContDiffOn ℝ (⊤ : ℕ∞) (pderiv5 μ f) V :=
  ((hf.fderiv_of_isOpen hOpen (by simp)).clm_apply contDiffOn_const)

lemma contDiffOn_iterPderiv5 {V : Set Vec5} (hOpen : IsOpen V)
    {f : Vec5 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f V) :
    ∀ L : List (Fin 5), ContDiffOn ℝ (⊤ : ℕ∞) (iterPderiv5 L f) V
  | [] => hf
  | μ :: L => contDiffOn_pderiv5_of_isOpen hOpen (contDiffOn_iterPderiv5 hOpen hf L) μ

lemma iterPderiv5_append (L₁ L₂ : List (Fin 5)) (f : Vec5 → ℝ) :
    iterPderiv5 (L₁ ++ L₂) f = iterPderiv5 L₁ (iterPderiv5 L₂ f) := by
  induction L₁ with
  | nil => rfl
  | cons μ L₁' ih => simp [iterPderiv5, ih]

lemma iterPderiv5_congr_nhds (L : List (Fin 5)) {f₁ f₂ : Vec5 → ℝ} {z : Vec5}
    (hev : f₁ =ᶠ[𝓝 z] f₂) :
    iterPderiv5 L f₁ z = iterPderiv5 L f₂ z := by
  induction L generalizing z with
  | nil => exact hev.self_of_nhds
  | cons μ L' ih =>
    refine pderiv5_congr_nhds ?_ μ
    rcases _root_.eventually_nhds_iff.mp hev with ⟨U, hU_eq, hU_open, hzU⟩
    filter_upwards [hU_open.mem_nhds hzU] with w hw
    exact ih (_root_.eventually_nhds_iff.mpr ⟨U, hU_eq, hU_open, hw⟩)

lemma iterPderiv5_perm {V : Set Vec5} (hOpen : IsOpen V)
    {f : Vec5 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f V)
    {L₁ L₂ : List (Fin 5)} (hp : L₁.Perm L₂) :
    ∀ {z : Vec5}, z ∈ V → iterPderiv5 L₁ f z = iterPderiv5 L₂ f z := by
  induction hp with
  | nil => intro _ _; rfl
  | @cons μ L₁ L₂ _ ih =>
    intro z hz
    refine pderiv5_congr_nhds ?_ μ
    filter_upwards [hOpen.mem_nhds hz] with w hw using ih hw
  | swap μ ν L =>
    intro z hz
    exact Coordinate.partial_comm basisVec5 hOpen (contDiffOn_iterPderiv5 hOpen hf L) hz ν μ
  | trans _ _ ih₁ ih₂ =>
    intro z hz
    exact (ih₁ hz).trans (ih₂ hz)

lemma iterPderiv5_const (L : List (Fin 5)) (z : Vec5) :
    iterPderiv5 L (fun _ => (0 : ℝ)) z = 0 := by
  induction L generalizing z with
  | nil => rfl
  | cons μ L' ih =>
    have hfn : iterPderiv5 L' (fun _ => (0 : ℝ)) = fun _ => (0 : ℝ) := funext ih
    simp [iterPderiv5, hfn, pderiv5_const]

lemma iterPderiv5_add {V : Set Vec5} (hOpen : IsOpen V)
    {f₁ f₂ : Vec5 → ℝ} (h₁ : ContDiffOn ℝ (⊤ : ℕ∞) f₁ V) (h₂ : ContDiffOn ℝ (⊤ : ℕ∞) f₂ V)
    (L : List (Fin 5)) :
    ∀ {z : Vec5}, z ∈ V →
      iterPderiv5 L (fun w => f₁ w + f₂ w) z = iterPderiv5 L f₁ z + iterPderiv5 L f₂ z := by
  induction L with
  | nil => intro _ _; rfl
  | cons μ L' ih =>
    intro z hz
    have hev : iterPderiv5 L' (fun w => f₁ w + f₂ w) =ᶠ[𝓝 z]
        fun w => iterPderiv5 L' f₁ w + iterPderiv5 L' f₂ w := by
      filter_upwards [hOpen.mem_nhds hz] with w hw using ih hw
    have hd₁ : DifferentiableAt ℝ (iterPderiv5 L' f₁) z :=
      ((contDiffOn_iterPderiv5 hOpen h₁ L').contDiffAt (hOpen.mem_nhds hz)).differentiableAt (by simp)
    have hd₂ : DifferentiableAt ℝ (iterPderiv5 L' f₂) z :=
      ((contDiffOn_iterPderiv5 hOpen h₂ L').contDiffAt (hOpen.mem_nhds hz)).differentiableAt (by simp)
    simp only [iterPderiv5]
    rw [pderiv5_congr_nhds hev μ, pderiv5_add hd₁ hd₂ μ]

lemma iterPderiv5_const_mul {V : Set Vec5} (hOpen : IsOpen V) (c : ℝ)
    {f : Vec5 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f V) (L : List (Fin 5)) :
    ∀ {z : Vec5}, z ∈ V →
      iterPderiv5 L (fun w => c * f w) z = c * iterPderiv5 L f z := by
  induction L with
  | nil => intro _ _; rfl
  | cons μ L' ih =>
    intro z hz
    have hev : iterPderiv5 L' (fun w => c * f w) =ᶠ[𝓝 z]
        fun w => c * iterPderiv5 L' f w := by
      filter_upwards [hOpen.mem_nhds hz] with w hw using ih hw
    have hd : DifferentiableAt ℝ (iterPderiv5 L' f) z :=
      ((contDiffOn_iterPderiv5 hOpen hf L').contDiffAt (hOpen.mem_nhds hz)).differentiableAt (by simp)
    simp only [iterPderiv5]
    rw [pderiv5_congr_nhds hev μ, pderiv5_const_mul c hd μ]

lemma iterPderiv5_neg {V : Set Vec5} (hOpen : IsOpen V)
    {f : Vec5 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f V) (L : List (Fin 5))
    {z : Vec5} (hz : z ∈ V) :
    iterPderiv5 L (fun w => -f w) z = -iterPderiv5 L f z := by
  have hfn : (fun w => -f w) = fun w => (-1 : ℝ) * f w := by ext w; ring
  rw [hfn, iterPderiv5_const_mul hOpen (-1) hf L hz]; ring

lemma iterPderiv5_sub {V : Set Vec5} (hOpen : IsOpen V)
    {f₁ f₂ : Vec5 → ℝ} (h₁ : ContDiffOn ℝ (⊤ : ℕ∞) f₁ V) (h₂ : ContDiffOn ℝ (⊤ : ℕ∞) f₂ V)
    (L : List (Fin 5)) {z : Vec5} (hz : z ∈ V) :
    iterPderiv5 L (fun w => f₁ w - f₂ w) z = iterPderiv5 L f₁ z - iterPderiv5 L f₂ z := by
  have hfn : (fun w => f₁ w - f₂ w) = fun w => f₁ w + (-f₂ w) := by ext w; ring
  rw [hfn, iterPderiv5_add hOpen h₁ h₂.neg L hz, iterPderiv5_neg hOpen h₂ L hz]; ring

lemma iterPderiv5_sum {ι : Type*} (s : Finset ι) {V : Set Vec5} (hOpen : IsOpen V)
    {f : ι → Vec5 → ℝ} (hf : ∀ i ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (f i) V)
    (L : List (Fin 5)) {z : Vec5} (hz : z ∈ V) :
    iterPderiv5 L (fun w => ∑ i ∈ s, f i w) z = ∑ i ∈ s, iterPderiv5 L (f i) z := by
  induction s using Finset.cons_induction with
  | empty => simpa using iterPderiv5_const L z
  | cons a s ha ih =>
    have hfn : (fun w => ∑ i ∈ cons a s ha, f i w) =
        fun w => f a w + ∑ i ∈ s, f i w := by ext w; exact Finset.sum_cons ha
    have ha_sm : ContDiffOn ℝ (⊤ : ℕ∞) (f a) V := hf a (Finset.mem_cons_self a s)
    have hs_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => ∑ i ∈ s, f i w) V :=
      ContDiffOn.sum fun i hi => hf i (Finset.mem_cons_of_mem hi)
    rw [hfn, iterPderiv5_add hOpen ha_sm hs_sm L hz, Finset.sum_cons,
        ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))]

lemma iterPderiv5_cons_mul {V : Set Vec5} (hOpen : IsOpen V)
    (μ : Fin 5) (L : List (Fin 5)) {f₁ f₂ : Vec5 → ℝ}
    (hf₁ : ContDiffOn ℝ (⊤ : ℕ∞) f₁ V) (hf₂ : ContDiffOn ℝ (⊤ : ℕ∞) f₂ V)
    {z : Vec5} (hz : z ∈ V) :
    iterPderiv5 (μ :: L) (fun w => f₁ w * f₂ w) z =
      iterPderiv5 L (fun w => pderiv5 μ f₁ w * f₂ w) z +
      iterPderiv5 L (fun w => f₁ w * pderiv5 μ f₂ w) z := by
  have hperm : (μ :: L).Perm (L ++ [μ]) := (List.perm_append_singleton μ L).symm
  rw [iterPderiv5_perm hOpen (hf₁.mul hf₂) hperm hz, iterPderiv5_append]
  have hev : iterPderiv5 [μ] (fun w => f₁ w * f₂ w) =ᶠ[𝓝 z]
      fun w => pderiv5 μ f₁ w * f₂ w + f₁ w * pderiv5 μ f₂ w := by
    filter_upwards [hOpen.mem_nhds hz] with w hw
    have hd₁ : DifferentiableAt ℝ f₁ w :=
      (hf₁.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp)
    have hd₂ : DifferentiableAt ℝ f₂ w :=
      (hf₂.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp)
    exact pderiv5_mul hd₁ hd₂ μ
  rw [iterPderiv5_congr_nhds L hev]
  exact iterPderiv5_add hOpen
    ((contDiffOn_pderiv5_of_isOpen hOpen hf₁ μ).mul hf₂)
    (hf₁.mul (contDiffOn_pderiv5_of_isOpen hOpen hf₂ μ)) L hz

/-- Horizon jet flatness up to transverse order `m` on an open set `V ⊆ Vec5`: `f` is `C^∞` on `V`
and `iterPderiv5 L f z = 0` at `{z ∈ V | z 1 = 0}` whenever `L.count 1 ≤ m`. -/
def IsHorFlatUpTo (V : Set Vec5) (m : ℕ) (f : Vec5 → ℝ) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) f V ∧
  ∀ L : List (Fin 5), L.count 1 ≤ m →
    ∀ z ∈ V, z 1 = 0 → iterPderiv5 L f z = 0

/-- `u`-derivative (`K`-derivative) horizon jet flatness up to transverse order `m` on `V ⊆ Vec5`. -/
def IsUFlatUpTo (V : Set Vec5) (m : ℕ) (f : Vec5 → ℝ) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) f V ∧
  IsHorFlatUpTo V m (pderiv5 0 f)

private lemma list_perm_tangential_append_replicate_one5 (L : List (Fin 5)) :
    ∃ L_tang : List (Fin 5),
      (∀ c ∈ L_tang, c ≠ 1) ∧ L.Perm (L_tang ++ List.replicate (L.count 1) 1) := by
  induction L with
  | nil => exact ⟨[], fun _ h => absurd h (List.not_mem_nil), List.Perm.nil⟩
  | cons μ L' ih =>
    rcases ih with ⟨L_tang, htang, hperm⟩
    by_cases hμ : μ = 1
    · subst hμ
      refine ⟨L_tang, htang, ?_⟩
      have hcnt : ((1 : Fin 5) :: L').count 1 = L'.count 1 + 1 := by simp
      rw [hcnt, List.replicate_succ]
      exact (hperm.cons 1).trans List.perm_middle.symm
    · refine ⟨μ :: L_tang, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact hμ
        · exact htang c hc'
      · have hcnt : (μ :: L').count 1 = L'.count 1 := by fin_cases μ <;> simp_all
        rw [hcnt, List.cons_append]
        exact hperm.cons μ

lemma isHorFlatUpTo_of_replicate5 {V : Set Vec5} (hOpen : IsOpen V)
    {m : ℕ} {f : Vec5 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f V)
    (hrep : ∀ k ≤ m, ∀ z ∈ V, z 1 = 0 → iterPderiv5 (List.replicate k 1) f z = 0) :
    IsHorFlatUpTo V m f := by
  refine ⟨hf, fun L hL z hz hz1 => ?_⟩
  rcases list_perm_tangential_append_replicate_one5 L with ⟨L_tang, htang, hperm⟩
  rw [iterPderiv5_perm hOpen hf hperm hz, iterPderiv5_append]
  let h_base := iterPderiv5 (List.replicate (L.count 1) 1) f
  have hbase_sm : ContDiffOn ℝ (⊤ : ℕ∞) h_base V := contDiffOn_iterPderiv5 hOpen hf _
  have hbase_zero : ∀ w ∈ V, w 1 = 0 → h_base w = 0 :=
    fun w hw hw1 => hrep (L.count 1) hL w hw hw1
  have hstep : ∀ Lt : List (Fin 5), (∀ c ∈ Lt, c ≠ 1) →
      ∀ w ∈ V, w 1 = 0 → iterPderiv5 Lt h_base w = 0 := by
    intro Lt
    induction Lt with
    | nil => exact fun _ w hw hw1 => hbase_zero w hw hw1
    | cons D Lt' ih =>
      intro hD_all w hw hw1
      have hD : D ≠ 1 := hD_all D (List.mem_cons_self ..)
      have hLt' : ∀ c ∈ Lt', c ≠ 1 := fun c hc => hD_all c (List.mem_cons_of_mem D hc)
      exact pderiv5_eq_zero_of_horizon_const hOpen
        (contDiffOn_iterPderiv5 hOpen hbase_sm Lt')
        (ih hLt') hw hw1 hD
  exact hstep L_tang htang z hz hz1

lemma IsHorFlatUpTo.mono_nat {V : Set Vec5} {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂)
    {f : Vec5 → ℝ} (hf : IsHorFlatUpTo V m₂ f) :
    IsHorFlatUpTo V m₁ f :=
  ⟨hf.1, fun L hL z hz hz1 => hf.2 L (le_trans hL hle) z hz hz1⟩

lemma IsHorFlatUpTo.congr_on {V : Set Vec5} (hOpen : IsOpen V) {m : ℕ}
    {f₁ f₂ : Vec5 → ℝ} (hf₁ : IsHorFlatUpTo V m f₁) (heq : EqOn f₁ f₂ V) :
    IsHorFlatUpTo V m f₂ := by
  refine ⟨hf₁.1.congr heq.symm, fun L hL z hz hz1 => ?_⟩
  have hev : f₂ =ᶠ[𝓝 z] f₁ := by
    filter_upwards [hOpen.mem_nhds hz] with w hw using (heq hw).symm
  rw [iterPderiv5_congr_nhds L hev]
  exact hf₁.2 L hL z hz hz1

lemma isHorFlatUpTo_zero (V : Set Vec5) (m : ℕ) :
    IsHorFlatUpTo V m (fun _ => (0 : ℝ)) :=
  ⟨contDiffOn_const, fun L _ z _ _ => iterPderiv5_const L z⟩

lemma IsHorFlatUpTo.add {V : Set Vec5} (hOpen : IsOpen V) {m : ℕ}
    {f₁ f₂ : Vec5 → ℝ} (h₁ : IsHorFlatUpTo V m f₁) (h₂ : IsHorFlatUpTo V m f₂) :
    IsHorFlatUpTo V m (fun w => f₁ w + f₂ w) := by
  refine ⟨h₁.1.add h₂.1, fun L hL z hz hz1 => ?_⟩
  rw [iterPderiv5_add hOpen h₁.1 h₂.1 L hz, h₁.2 L hL z hz hz1, h₂.2 L hL z hz hz1, add_zero]

lemma IsHorFlatUpTo.neg {V : Set Vec5} (hOpen : IsOpen V) {m : ℕ}
    {f : Vec5 → ℝ} (hf : IsHorFlatUpTo V m f) :
    IsHorFlatUpTo V m (fun w => -f w) := by
  refine ⟨hf.1.neg, fun L hL z hz hz1 => ?_⟩
  rw [iterPderiv5_neg hOpen hf.1 L hz, hf.2 L hL z hz hz1, neg_zero]

lemma IsHorFlatUpTo.sub {V : Set Vec5} (hOpen : IsOpen V) {m : ℕ}
    {f₁ f₂ : Vec5 → ℝ} (h₁ : IsHorFlatUpTo V m f₁) (h₂ : IsHorFlatUpTo V m f₂) :
    IsHorFlatUpTo V m (fun w => f₁ w - f₂ w) := by
  refine ⟨h₁.1.sub h₂.1, fun L hL z hz hz1 => ?_⟩
  rw [iterPderiv5_sub hOpen h₁.1 h₂.1 L hz, h₁.2 L hL z hz hz1, h₂.2 L hL z hz hz1, sub_self]

lemma IsHorFlatUpTo.const_mul {V : Set Vec5} (hOpen : IsOpen V) (c : ℝ) {m : ℕ}
    {f : Vec5 → ℝ} (hf : IsHorFlatUpTo V m f) :
    IsHorFlatUpTo V m (fun w => c * f w) := by
  refine ⟨contDiffOn_const.mul hf.1, fun L hL z hz hz1 => ?_⟩
  rw [iterPderiv5_const_mul hOpen c hf.1 L hz, hf.2 L hL z hz hz1, mul_zero]

lemma IsHorFlatUpTo.sum {ι : Type*} (s : Finset ι) {V : Set Vec5} (hOpen : IsOpen V)
    {m : ℕ} {f : ι → Vec5 → ℝ} (hf : ∀ i ∈ s, IsHorFlatUpTo V m (f i)) :
    IsHorFlatUpTo V m (fun w => ∑ i ∈ s, f i w) := by
  refine ⟨ContDiffOn.sum fun i hi => (hf i hi).1, fun L hL z hz hz1 => ?_⟩
  rw [iterPderiv5_sum s hOpen (fun i hi => (hf i hi).1) L hz]
  exact Finset.sum_eq_zero fun i hi => (hf i hi).2 L hL z hz hz1

lemma IsHorFlatUpTo.pderiv_tangential {V : Set Vec5} (hOpen : IsOpen V) {m : ℕ}
    {D : Fin 5} (hD : D ≠ 1) {f : Vec5 → ℝ} (hf : IsHorFlatUpTo V m f) :
    IsHorFlatUpTo V m (pderiv5 D f) := by
  refine ⟨contDiffOn_pderiv5_of_isOpen hOpen hf.1 D, fun L hL z hz hz1 => ?_⟩
  have hrw : iterPderiv5 L (pderiv5 D f) z = iterPderiv5 (L ++ [D]) f z := by
    rw [iterPderiv5_append]; rfl
  rw [hrw]
  have hcnt : (L ++ [D]).count 1 = L.count 1 := by fin_cases D <;> simp_all
  exact hf.2 (L ++ [D]) (hcnt.symm ▸ hL) z hz hz1

lemma IsHorFlatUpTo.pderiv_one {V : Set Vec5} (hOpen : IsOpen V) {m : ℕ}
    {f : Vec5 → ℝ} (hf : IsHorFlatUpTo V (m + 1) f) :
    IsHorFlatUpTo V m (pderiv5 1 f) := by
  refine ⟨contDiffOn_pderiv5_of_isOpen hOpen hf.1 1, fun L hL z hz hz1 => ?_⟩
  have hrw : iterPderiv5 L (pderiv5 1 f) z = iterPderiv5 (L ++ [1]) f z := by
    rw [iterPderiv5_append]; rfl
  rw [hrw]
  have hcnt : (L ++ [1]).count 1 = L.count 1 + 1 := by simp
  exact hf.2 (L ++ [1]) (by omega) z hz hz1

lemma IsHorFlatUpTo.mul_smooth_right {V : Set Vec5} (hOpen : IsOpen V) {m : ℕ}
    {f₁ f₂ : Vec5 → ℝ} (h₁ : IsHorFlatUpTo V m f₁) (h₂ : ContDiffOn ℝ (⊤ : ℕ∞) f₂ V) :
    IsHorFlatUpTo V m (fun w => f₁ w * f₂ w) := by
  refine ⟨h₁.1.mul h₂, ?_⟩
  intro L
  induction L generalizing m f₁ f₂ with
  | nil =>
    intro _ z hz hz1
    have h0 : f₁ z = 0 := h₁.2 [] (Nat.zero_le m) z hz hz1
    simp [iterPderiv5, h0]
  | cons μ L' ih =>
    intro hL z hz hz1
    rw [iterPderiv5_cons_mul hOpen μ L' h₁.1 h₂ hz]
    have hdf₂ := contDiffOn_pderiv5_of_isOpen hOpen h₂ μ
    by_cases hμ : μ = 1
    · subst hμ
      have hcnt : ((1 : Fin 5) :: L').count 1 = L'.count 1 + 1 := by simp
      cases m with
      | zero => omega
      | succ m' =>
        have hL' : L'.count 1 ≤ m' := by omega
        rw [ih (h₁.pderiv_one hOpen) h₂ hL' z hz hz1,
            ih (h₁.mono_nat (Nat.le_succ m')) hdf₂ hL' z hz hz1, add_zero]
    · have hcnt : (μ :: L').count 1 = L'.count 1 := by fin_cases μ <;> simp_all
      have hL' : L'.count 1 ≤ m := hcnt ▸ hL
      rw [ih (h₁.pderiv_tangential hOpen hμ) h₂ hL' z hz hz1,
          ih h₁ hdf₂ hL' z hz hz1, add_zero]

lemma IsHorFlatUpTo.mul_smooth_left {V : Set Vec5} (hOpen : IsOpen V) {m : ℕ}
    {f₁ f₂ : Vec5 → ℝ} (h₁ : ContDiffOn ℝ (⊤ : ℕ∞) f₁ V) (h₂ : IsHorFlatUpTo V m f₂) :
    IsHorFlatUpTo V m (fun w => f₁ w * f₂ w) :=
  (h₂.mul_smooth_right hOpen h₁).congr_on hOpen fun w _ => mul_comm (f₂ w) (f₁ w)

lemma IsHorFlatUpTo.mul_orders {V : Set Vec5} (hOpen : IsOpen V) {a b : ℕ}
    {f₁ f₂ : Vec5 → ℝ} (h₁ : IsHorFlatUpTo V a f₁) (h₂ : IsHorFlatUpTo V b f₂) :
    IsHorFlatUpTo V (a + b + 1) (fun w => f₁ w * f₂ w) := by
  refine ⟨h₁.1.mul h₂.1, ?_⟩
  intro L
  induction L generalizing a b f₁ f₂ with
  | nil =>
    intro _ z hz hz1
    have h0 : f₁ z = 0 := h₁.2 [] (Nat.zero_le a) z hz hz1
    simp [iterPderiv5, h0]
  | cons μ L' ih =>
    intro hL z hz hz1
    rw [iterPderiv5_cons_mul hOpen μ L' h₁.1 h₂.1 hz]
    by_cases hμ : μ = 1
    · subst hμ
      have hcnt : ((1 : Fin 5) :: L').count 1 = L'.count 1 + 1 := by simp
      have ht1 : iterPderiv5 L' (fun w => pderiv5 1 f₁ w * f₂ w) z = 0 := by
        cases a with
        | zero =>
          exact (h₂.mul_smooth_left hOpen
            (contDiffOn_pderiv5_of_isOpen hOpen h₁.1 1)).2 L' (by omega) z hz hz1
        | succ a' =>
          exact ih (h₁.pderiv_one hOpen) h₂ (by omega) z hz hz1
      have ht2 : iterPderiv5 L' (fun w => f₁ w * pderiv5 1 f₂ w) z = 0 := by
        cases b with
        | zero =>
          exact (h₁.mul_smooth_right hOpen
            (contDiffOn_pderiv5_of_isOpen hOpen h₂.1 1)).2 L' (by omega) z hz hz1
        | succ b' =>
          exact ih h₁ (h₂.pderiv_one hOpen) (by omega) z hz hz1
      rw [ht1, ht2, add_zero]
    · have hcnt : (μ :: L').count 1 = L'.count 1 := by fin_cases μ <;> simp_all
      have hL' : L'.count 1 ≤ a + b + 1 := hcnt ▸ hL
      rw [ih (h₁.pderiv_tangential hOpen hμ) h₂ hL' z hz hz1,
          ih h₁ (h₂.pderiv_tangential hOpen hμ) hL' z hz hz1, add_zero]

lemma IsUFlatUpTo.mono_nat {V : Set Vec5} {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂)
    {f : Vec5 → ℝ} (hf : IsUFlatUpTo V m₂ f) :
    IsUFlatUpTo V m₁ f :=
  ⟨hf.1, hf.2.mono_nat hle⟩

lemma IsUFlatUpTo.congr_on {V : Set Vec5} (hOpen : IsOpen V) {m : ℕ}
    {f₁ f₂ : Vec5 → ℝ} (hf₁ : IsUFlatUpTo V m f₁) (heq : EqOn f₁ f₂ V) :
    IsUFlatUpTo V m f₂ := by
  have hp : EqOn (pderiv5 0 f₁) (pderiv5 0 f₂) V := fun w hw => by
    refine pderiv5_congr_nhds ?_ 0
    filter_upwards [hOpen.mem_nhds hw] with u hu using heq hu
  exact ⟨hf₁.1.congr heq.symm, hf₁.2.congr_on hOpen hp⟩

lemma isUFlatUpTo_const {V : Set Vec5} (hOpen : IsOpen V) (m : ℕ) (c : ℝ) :
    IsUFlatUpTo V m (fun _ => c) := by
  have hp : EqOn (fun _ : Vec5 => (0 : ℝ)) (pderiv5 0 (fun _ => c)) V :=
    fun w _ => (pderiv5_const 0 c w).symm
  exact ⟨contDiffOn_const, (isHorFlatUpTo_zero V m).congr_on hOpen hp⟩

lemma IsUFlatUpTo.add {V : Set Vec5} (hOpen : IsOpen V) {m : ℕ}
    {f₁ f₂ : Vec5 → ℝ} (h₁ : IsUFlatUpTo V m f₁) (h₂ : IsUFlatUpTo V m f₂) :
    IsUFlatUpTo V m (fun w => f₁ w + f₂ w) := by
  have hp : EqOn (fun w => pderiv5 0 f₁ w + pderiv5 0 f₂ w)
      (pderiv5 0 (fun w => f₁ w + f₂ w)) V := fun w hw =>
    (pderiv5_add ((h₁.1.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp))
      ((h₂.1.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp)) 0).symm
  exact ⟨h₁.1.add h₂.1, (h₁.2.add hOpen h₂.2).congr_on hOpen hp⟩

lemma IsUFlatUpTo.const_mul {V : Set Vec5} (hOpen : IsOpen V) (c : ℝ) {m : ℕ}
    {f : Vec5 → ℝ} (hf : IsUFlatUpTo V m f) :
    IsUFlatUpTo V m (fun w => c * f w) := by
  have hp : EqOn (fun w => c * pderiv5 0 f w) (pderiv5 0 (fun w => c * f w)) V := fun w hw =>
    (pderiv5_const_mul c ((hf.1.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp)) 0).symm
  exact ⟨contDiffOn_const.mul hf.1, (hf.2.const_mul hOpen c).congr_on hOpen hp⟩

lemma IsUFlatUpTo.neg {V : Set Vec5} (hOpen : IsOpen V) {m : ℕ}
    {f : Vec5 → ℝ} (hf : IsUFlatUpTo V m f) :
    IsUFlatUpTo V m (fun w => -f w) := by
  have hfn : (fun w => -f w) = fun w => (-1 : ℝ) * f w := by ext w; ring
  rw [hfn]; exact hf.const_mul hOpen (-1)

lemma IsUFlatUpTo.sub {V : Set Vec5} (hOpen : IsOpen V) {m : ℕ}
    {f₁ f₂ : Vec5 → ℝ} (h₁ : IsUFlatUpTo V m f₁) (h₂ : IsUFlatUpTo V m f₂) :
    IsUFlatUpTo V m (fun w => f₁ w - f₂ w) := by
  have hfn : (fun w => f₁ w - f₂ w) = fun w => f₁ w + (-f₂ w) := by ext w; ring
  rw [hfn]; exact h₁.add hOpen (h₂.neg hOpen)

lemma IsUFlatUpTo.sum {ι : Type*} (s : Finset ι) {V : Set Vec5} (hOpen : IsOpen V)
    {m : ℕ} {f : ι → Vec5 → ℝ} (hf : ∀ i ∈ s, IsUFlatUpTo V m (f i)) :
    IsUFlatUpTo V m (fun w => ∑ i ∈ s, f i w) := by
  have hp : EqOn (fun w => ∑ i ∈ s, pderiv5 0 (f i) w)
      (pderiv5 0 (fun w => ∑ i ∈ s, f i w)) V := fun w hw =>
    (pderiv5_sum s (fun i hi =>
      (((hf i hi).1.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp))) 0).symm
  exact ⟨ContDiffOn.sum fun i hi => (hf i hi).1,
    (IsHorFlatUpTo.sum s hOpen fun i hi => (hf i hi).2).congr_on hOpen hp⟩

lemma IsUFlatUpTo.mul {V : Set Vec5} (hOpen : IsOpen V) {m : ℕ}
    {f₁ f₂ : Vec5 → ℝ} (h₁ : IsUFlatUpTo V m f₁) (h₂ : IsUFlatUpTo V m f₂) :
    IsUFlatUpTo V m (fun w => f₁ w * f₂ w) := by
  have hp : EqOn (fun w => pderiv5 0 f₁ w * f₂ w + f₁ w * pderiv5 0 f₂ w)
      (pderiv5 0 (fun w => f₁ w * f₂ w)) V := fun w hw =>
    (pderiv5_mul ((h₁.1.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp))
      ((h₂.1.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp)) 0).symm
  exact ⟨h₁.1.mul h₂.1,
    ((h₁.2.mul_smooth_right hOpen h₂.1).add hOpen
      (h₂.2.mul_smooth_left hOpen h₁.1)).congr_on hOpen hp⟩

lemma IsUFlatUpTo.pderiv_tangential {V : Set Vec5} (hOpen : IsOpen V) {m : ℕ}
    {D : Fin 5} (hD : D ≠ 1) {f : Vec5 → ℝ} (hf : IsUFlatUpTo V m f) :
    IsUFlatUpTo V m (pderiv5 D f) := by
  have hp : EqOn (pderiv5 D (pderiv5 0 f)) (pderiv5 0 (pderiv5 D f)) V :=
    fun _ hw => Coordinate.partial_comm basisVec5 hOpen hf.1 hw D 0
  exact ⟨contDiffOn_pderiv5_of_isOpen hOpen hf.1 D,
    (hf.2.pderiv_tangential hOpen hD).congr_on hOpen hp⟩

lemma IsUFlatUpTo.pderiv_one {V : Set Vec5} (hOpen : IsOpen V) {m : ℕ}
    {f : Vec5 → ℝ} (hf : IsUFlatUpTo V (m + 1) f) :
    IsUFlatUpTo V m (pderiv5 1 f) := by
  have hp : EqOn (pderiv5 1 (pderiv5 0 f)) (pderiv5 0 (pderiv5 1 f)) V :=
    fun _ hw => Coordinate.partial_comm basisVec5 hOpen hf.1 hw 1 0
  exact ⟨contDiffOn_pderiv5_of_isOpen hOpen hf.1 1,
    (hf.2.pderiv_one hOpen).congr_on hOpen hp⟩

lemma IsUFlatUpTo.mul_of_flat_succ_and_zero_hor {V : Set Vec5} (hOpen : IsOpen V)
    {m : ℕ} {f₁ f₂ : Vec5 → ℝ}
    (h₁ : IsUFlatUpTo V (m + 1) f₁)
    (h₁_hor : ∀ z ∈ V, z 1 = 0 → f₁ z = 0)
    (h₂ : IsUFlatUpTo V m f₂) :
    IsUFlatUpTo V (m + 1) (fun w => f₁ w * f₂ w) := by
  have h₁_0 : IsHorFlatUpTo V 0 f₁ :=
    isHorFlatUpTo_of_replicate5 hOpen h₁.1 fun k hk z hz hz1 => by
      have hk0 : k = 0 := Nat.le_zero.mp hk
      subst hk0; exact h₁_hor z hz hz1
  have hp : EqOn (fun w => pderiv5 0 f₁ w * f₂ w + f₁ w * pderiv5 0 f₂ w)
      (pderiv5 0 (fun w => f₁ w * f₂ w)) V := fun w hw =>
    (pderiv5_mul ((h₁.1.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp))
      ((h₂.1.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp)) 0).symm
  exact ⟨h₁.1.mul h₂.1,
    ((h₁.2.mul_smooth_right hOpen h₂.1).add hOpen
      (by simpa using h₁_0.mul_orders hOpen h₂.2)).congr_on hOpen hp⟩

lemma IsUFlatUpTo.mul_second_deriv_of_double_zero_hor {V : Set Vec5} (hOpen : IsOpen V)
    {m : ℕ} (hm : 1 ≤ m) {f₁ g₂ : Vec5 → ℝ}
    (h₁ : IsUFlatUpTo V m f₁)
    (h₁_hor0 : ∀ z ∈ V, z 1 = 0 → f₁ z = 0)
    (h₁_hor1 : ∀ z ∈ V, z 1 = 0 → pderiv5 1 f₁ z = 0)
    (hg₂ : IsUFlatUpTo V m g₂) :
    IsUFlatUpTo V m (fun w => f₁ w * pderiv5 1 (pderiv5 1 g₂) w) := by
  have h₁_flat1 : IsHorFlatUpTo V 1 f₁ :=
    isHorFlatUpTo_of_replicate5 hOpen h₁.1 fun k hk z hz hz1 => by
      interval_cases k
      · exact h₁_hor0 z hz hz1
      · exact h₁_hor1 z hz hz1
  let f₂ := pderiv5 1 (pderiv5 1 g₂)
  have hf₂_sm : ContDiffOn ℝ (⊤ : ℕ∞) f₂ V :=
    contDiffOn_pderiv5_of_isOpen hOpen (contDiffOn_pderiv5_of_isOpen hOpen hg₂.1 1) 1
  have hp : EqOn (fun w => pderiv5 0 f₁ w * f₂ w + f₁ w * pderiv5 0 f₂ w)
      (pderiv5 0 (fun w => f₁ w * f₂ w)) V := fun w hw =>
    (pderiv5_mul ((h₁.1.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp))
      ((hf₂_sm.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp)) 0).symm
  have hsecond : IsHorFlatUpTo V m (fun w => f₁ w * pderiv5 0 f₂ w) := by
    cases m with
    | zero => omega
    | succ m' =>
      cases m' with
      | zero =>
        exact h₁_flat1.mul_smooth_right hOpen (contDiffOn_pderiv5_of_isOpen hOpen hf₂_sm 0)
      | succ m'' =>
        have hg₂_dd : IsHorFlatUpTo V m'' (pderiv5 0 f₂) := by
          have hcomm : EqOn (pderiv5 1 (pderiv5 1 (pderiv5 0 g₂))) (pderiv5 0 f₂) V := by
            intro w hw
            dsimp only [f₂]
            have hev1 : pderiv5 1 (pderiv5 0 g₂) =ᶠ[𝓝 w] pderiv5 0 (pderiv5 1 g₂) := by
              filter_upwards [hOpen.mem_nhds hw] with u hu using
                Coordinate.partial_comm basisVec5 hOpen hg₂.1 hu 1 0
            rw [pderiv5_congr_nhds hev1 1]
            exact Coordinate.partial_comm basisVec5 hOpen
              (contDiffOn_pderiv5_of_isOpen hOpen hg₂.1 1) hw 1 0
          exact ((hg₂.2.pderiv_one hOpen).pderiv_one hOpen).congr_on hOpen hcomm
        have hm_eq : 1 + m'' + 1 = m'' + 1 + 1 := by omega
        exact hm_eq ▸ (h₁_flat1.mul_orders hOpen hg₂_dd)
  exact ⟨h₁.1.mul hf₂_sm,
    ((h₁.2.mul_smooth_right hOpen hf₂_sm).add hOpen hsecond).congr_on hOpen hp⟩

/-- **Cramer-Free Matrix-Inverse `IsUFlatUpTo` Transfer**:
Differentiating `M(w) * (M(w))⁻¹ = 1` along `pderiv5 0` gives
`pderiv5 0 ((M ·)⁻¹ σ ρ) w = - ∑ μ, ∑ τ, ((M w)⁻¹ σ μ * (M w)⁻¹ τ ρ) * pderiv5 0 (M · μ τ) w`,
immediately transferring `IsUFlatUpTo V m` from any nonsingular smooth `5 × 5` matrix field `M` to
every entry of `(M ·)⁻¹` at arbitrary order `m : ℕ`. -/
lemma isUFlatUpTo_matrix_inv_entry {V : Set Vec5} (hOpen : IsOpen V) {m : ℕ}
    {M : Vec5 → Matrix (Fin 5) (Fin 5) ℝ}
    (hdet : ∀ w ∈ V, (M w).det ≠ 0)
    (hM : ∀ μ ν : Fin 5, IsUFlatUpTo V m (fun w => M w μ ν))
    (σ ρ : Fin 5) :
    IsUFlatUpTo V m (fun w => (M w)⁻¹ σ ρ) := by
  have hinv_sm : ∀ α β : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => (M w)⁻¹ α β) V :=
    fun α β => Coordinate.smooth_inv (fun μ ν => (hM μ ν).1) hdet α β
  refine ⟨hinv_sm σ ρ, ?_⟩
  have hflat_rhs : IsHorFlatUpTo V m
      (fun w => - ∑ μ : Fin 5, ∑ τ : Fin 5,
        ((M w)⁻¹ σ μ * (M w)⁻¹ τ ρ) * pderiv5 0 (fun u => M u μ τ) w) :=
    (IsHorFlatUpTo.sum Finset.univ hOpen fun μ _ =>
      IsHorFlatUpTo.sum Finset.univ hOpen fun τ _ =>
        (hM μ τ).2.mul_smooth_left hOpen ((hinv_sm σ μ).mul (hinv_sm τ ρ))).neg hOpen
  refine hflat_rhs.congr_on hOpen fun w hw => ?_
  dsimp only
  have hMi_M : (M w)⁻¹ * M w = 1 :=
    Matrix.nonsing_inv_mul (M w) (isUnit_iff_ne_zero.mpr (hdet w hw))
  have hM_Mi : M w * (M w)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (M w) (isUnit_iff_ne_zero.mpr (hdet w hw))
  have hd_prod : ∀ μ : Fin 5,
      (∑ τ : Fin 5, pderiv5 0 (fun u => M u μ τ) w * (M w)⁻¹ τ ρ) +
      (∑ τ : Fin 5, M w μ τ * pderiv5 0 (fun u => (M u)⁻¹ τ ρ) w) = 0 := by
    intro μ
    have hev_const : (fun u => ∑ τ : Fin 5, M u μ τ * (M u)⁻¹ τ ρ) =ᶠ[𝓝 w]
        fun _ => (1 : Matrix (Fin 5) (Fin 5) ℝ) μ ρ := by
      filter_upwards [hOpen.mem_nhds hw] with u hu
      have hm := congr_fun (congr_fun (Matrix.mul_nonsing_inv (M u)
        (isUnit_iff_ne_zero.mpr (hdet u hu))) μ) ρ
      simpa [Matrix.mul_apply] using hm
    have hd_each : ∀ τ ∈ (Finset.univ : Finset (Fin 5)),
        DifferentiableAt ℝ (fun u => M u μ τ * (M u)⁻¹ τ ρ) w := fun τ _ =>
      (((hM μ τ).1.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp)).mul
      (((hinv_sm τ ρ).contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp))
    have h0 : pderiv5 0 (fun u => ∑ τ : Fin 5, M u μ τ * (M u)⁻¹ τ ρ) w = 0 := by
      rw [pderiv5_congr_nhds hev_const 0, pderiv5_const]
    rw [pderiv5_sum Finset.univ hd_each 0] at h0
    rw [← Finset.sum_add_distrib, ← h0]
    refine Finset.sum_congr rfl fun τ _ => ?_
    exact (pderiv5_mul
      (((hM μ τ).1.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp))
      (((hinv_sm τ ρ).contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp)) 0).symm
  have hcancel :
      ∑ μ : Fin 5, (M w)⁻¹ σ μ *
        (∑ τ : Fin 5, M w μ τ * pderiv5 0 (fun u => (M u)⁻¹ τ ρ) w) =
      pderiv5 0 (fun u => (M u)⁻¹ σ ρ) w := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    trans (∑ τ : Fin 5, ((M w)⁻¹ * M w) σ τ * pderiv5 0 (fun u => (M u)⁻¹ τ ρ) w)
    · refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun μ _ => by ring
    · rw [hMi_M]
      simp [Matrix.one_apply]
  have hsum0 :
      ∑ μ : Fin 5, (M w)⁻¹ σ μ *
        ((∑ τ : Fin 5, pderiv5 0 (fun u => M u μ τ) w * (M w)⁻¹ τ ρ) +
         (∑ τ : Fin 5, M w μ τ * pderiv5 0 (fun u => (M u)⁻¹ τ ρ) w)) = 0 :=
    Finset.sum_eq_zero fun μ _ => by rw [hd_prod μ, mul_zero]
  simp_rw [mul_add, Finset.sum_add_distrib] at hsum0
  rw [hcancel] at hsum0
  have hrew : ∑ μ : Fin 5, (M w)⁻¹ σ μ *
      (∑ τ : Fin 5, pderiv5 0 (fun u => M u μ τ) w * (M w)⁻¹ τ ρ) =
    ∑ μ : Fin 5, ∑ τ : Fin 5,
      ((M w)⁻¹ σ μ * (M w)⁻¹ τ ρ) * pderiv5 0 (fun u => M u μ τ) w := by
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ => by ring
  rw [hrew] at hsum0
  linarith

/-! ### 2. Bounded-Affinity Jet Upgrade, 3D Dunajski–Lucietti–Colling Equation, and Base `m = 1` -/

lemma iterPderiv5_comp_translate {U : Set Vec5} (hOpen : IsOpen U) {f : Vec5 → ℝ} (v : Vec5)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (L : List (Fin 5)) {w : Vec5} (hw : w + v ∈ U) :
    iterPderiv5 L (fun u => f (u + v)) w = iterPderiv5 L f (w + v) := by
  induction L generalizing w with
  | nil => rfl
  | cons μ L' ih =>
    have hOpen_pre : IsOpen {u : Vec5 | u + v ∈ U} :=
      hOpen.preimage (continuous_id.add continuous_const)
    have hev : iterPderiv5 L' (fun u => f (u + v)) =ᶠ[𝓝 w]
        fun u => iterPderiv5 L' f (u + v) := by
      filter_upwards [hOpen_pre.mem_nhds hw] with u hu using ih hu
    simp only [iterPderiv5]
    rw [pderiv5_congr_nhds hev μ]
    exact pderiv5_comp_translate hOpen v (contDiffOn_iterPderiv5 hOpen hf L') hw μ

/-- **Universal Bounded-Affinity Derivative Vanishing**:
if `φ : ℝ → ℝ` is uniformly bounded on `ℝ` with `φ'' ≡ 0`, then `φ'(0) = 0`. -/
lemma bounded_affine_deriv_eq_zero {φ φ' : ℝ → ℝ}
    (hbound : ∃ C : ℝ, ∀ u : ℝ, |φ u| ≤ C)
    (hd1 : ∀ u : ℝ, HasDerivAt φ (φ' u) u)
    (hd2 : ∀ u : ℝ, HasDerivAt φ' 0 u) :
    φ' 0 = 0 := by
  have hφ'_const : ∀ u : ℝ, φ' u = φ' 0 := fun u =>
    is_const_of_deriv_eq_zero (fun s => (hd2 s).differentiableAt) (fun s => (hd2 s).deriv) u 0
  let ψ : ℝ → ℝ := fun u => φ u - (φ 0 + u * φ' 0)
  have hψ_deriv : ∀ u : ℝ, HasDerivAt ψ 0 u := fun u => by
    have hlin : HasDerivAt (fun s : ℝ => φ 0 + s * φ' 0) (φ' 0) u := by
      simpa using ((hasDerivAt_id u).mul_const (φ' 0)).const_add (φ 0)
    have hsub := (hd1 u).sub hlin
    rw [hφ'_const u, sub_self] at hsub
    exact hsub
  have hφ_aff : ∀ u : ℝ, φ u = φ 0 + u * φ' 0 := fun u => by
    have h0 : ψ u = ψ 0 :=
      is_const_of_deriv_eq_zero (fun s => (hψ_deriv s).differentiableAt)
        (fun s => (hψ_deriv s).deriv) u 0
    dsimp [ψ] at h0
    linarith
  rcases hbound with ⟨C, hC⟩
  have hC_nonneg : 0 ≤ C := le_trans (abs_nonneg (φ 0)) (hC 0)
  by_contra hne
  let u₀ : ℝ := (C + |φ 0| + 1) / φ' 0
  have hu_mul : u₀ * φ' 0 = C + |φ 0| + 1 := div_mul_cancel₀ _ hne
  have hval : φ u₀ = φ 0 + C + |φ 0| + 1 := by
    rw [hφ_aff u₀, hu_mul]; ring
  have hup : φ u₀ ≤ C := le_trans (le_abs_self (φ u₀)) (hC u₀)
  have hlow : -|φ 0| ≤ φ 0 := neg_abs_le (φ 0)
  linarith

/-- Any continuous function `F` on `collarBeltRegSet5 S g` invariant under `helixShift5 Ω₁ Ω₂ s`,
`periodShift1_5`, and `periodShift2_5` is uniformly bounded along `u ↦ z + u • basisVec5 0` at every
horizon belt point `z ∈ collarBeltRegSet5 S g` (`z 1 = 0`), without any Diophantine hypothesis on
`(Ω₁, Ω₂)`. -/
lemma bounded_along_u_on_beltRegSet5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂)
    {F : Vec5 → ℝ}
    (hF_cont : ContinuousOn F (collarBeltRegSet5 S g))
    (hF_helix : ∀ w ∈ collarBeltRegSet5 S g, ∀ s : ℝ, F (w + helixShift5 Ω₁ Ω₂ s) = F w)
    (hF_per1 : ∀ w ∈ collarBeltRegSet5 S g, F (w + periodShift1_5) = F w)
    (hF_per2 : ∀ w ∈ collarBeltRegSet5 S g, F (w + periodShift2_5) = F w)
    {z : Vec5} (hz : z ∈ collarBeltRegSet5 S g) (hz1 : z 1 = 0) :
    ∃ C : ℝ, ∀ u : ℝ, |F (z + u • basisVec5 0)| ≤ C := by
  let y : ℝ := z 2
  have hy : y ∈ Ioo (-1 : ℝ) 1 := hz.1.2
  have hr0 : (0 : ℝ) ∈ Ioo (-S.r₀) S.r₀ := ⟨neg_lt_zero.mpr S.hr₀, S.hr₀⟩
  have hmem_hor : ∀ u₀ θ₁ θ₂ : ℝ, mkVec5 u₀ 0 y θ₁ θ₂ ∈ collarBeltRegSet5 S g :=
    fun u₀ θ₁ θ₂ =>
      horizon_mem_collarBeltRegSet5 D
        ⟨by simpa [mkVec5] using hr0, by simpa [mkVec5] using hy⟩
        (by simp [mkVec5])
  have hper1_int : ∀ (k : ℤ) (θ₁ θ₂ : ℝ),
      F (mkVec5 0 0 y (θ₁ + (k : ℝ) * (2 * Real.pi)) θ₂) = F (mkVec5 0 0 y θ₁ θ₂) := by
    intro k θ₁ θ₂
    have hp : Function.Periodic (fun s : ℝ => F (mkVec5 0 0 y s θ₂)) (2 * Real.pi) := fun s => by
      dsimp only
      have heq : mkVec5 0 0 y (s + 2 * Real.pi) θ₂ = mkVec5 0 0 y s θ₂ + periodShift1_5 := by
        ext μ; fin_cases μ <;> simp [mkVec5, periodShift1_5]
      rw [heq]; exact hF_per1 _ (hmem_hor 0 s θ₂)
    simpa [mul_comm (2 * Real.pi)] using hp.int_mul k θ₁
  have hper2_int : ∀ (k : ℤ) (θ₁ θ₂ : ℝ),
      F (mkVec5 0 0 y θ₁ (θ₂ + (k : ℝ) * (2 * Real.pi))) = F (mkVec5 0 0 y θ₁ θ₂) := by
    intro k θ₁ θ₂
    have hp : Function.Periodic (fun s : ℝ => F (mkVec5 0 0 y θ₁ s)) (2 * Real.pi) := fun s => by
      dsimp only
      have heq : mkVec5 0 0 y θ₁ (s + 2 * Real.pi) = mkVec5 0 0 y θ₁ s + periodShift2_5 := by
        ext μ; fin_cases μ <;> simp [mkVec5, periodShift2_5]
      rw [heq]; exact hF_per2 _ (hmem_hor 0 θ₁ s)
    simpa [mul_comm (2 * Real.pi)] using hp.int_mul k θ₂
  let ι_y : ℝ × ℝ → Vec5 := fun p => mkVec5 0 0 y p.1 p.2
  have hι_cont : Continuous ι_y := by
    have hfn : ι_y = fun p : ℝ × ℝ =>
        y • basisVec5 2 + p.1 • basisVec5 3 + p.2 • basisVec5 4 := by
      ext p μ; fin_cases μ <;> simp [ι_y, mkVec5, basisVec5, EuclideanSpace.single]
    rw [hfn]
    exact (continuous_const.add (continuous_fst.smul continuous_const)).add
      (continuous_snd.smul continuous_const)
  let Sq : Set (ℝ × ℝ) := Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)
  let K_y : Set Vec5 := ι_y '' Sq
  have hK_compact : IsCompact K_y := (isCompact_Icc.prod isCompact_Icc).image hι_cont
  have hK_sub : K_y ⊆ collarBeltRegSet5 S g := by
    rintro _ ⟨⟨θ₁, θ₂⟩, _, rfl⟩
    exact hmem_hor 0 θ₁ θ₂
  obtain ⟨C, hC⟩ := hK_compact.exists_bound_of_continuousOn (hF_cont.mono hK_sub)
  refine ⟨C, fun u => ?_⟩
  let wu := z + u • basisVec5 0
  have hwu_eq : wu = mkVec5 (z 0 + u) 0 y (z 3) (z 4) := by
    ext μ; fin_cases μ <;> simp [wu, mkVec5, basisVec5, EuclideanSpace.single, hz1, y]
  have hwu_mem : wu ∈ collarBeltRegSet5 S g := by
    rw [hwu_eq]; exact hmem_hor (z 0 + u) (z 3) (z 4)
  let θ₁_u := z 3 - (z 0 + u) * Ω₁
  let θ₂_u := z 4 - (z 0 + u) * Ω₂
  have hsh : wu + helixShift5 Ω₁ Ω₂ (-(z 0 + u)) = mkVec5 0 0 y θ₁_u θ₂_u := by
    rw [hwu_eq]
    ext μ; fin_cases μ <;> simp [mkVec5, helixShift5, θ₁_u, θ₂_u] <;> ring
  have h1 : F wu = F (mkVec5 0 0 y θ₁_u θ₂_u) := by
    rw [← hF_helix wu hwu_mem (-(z 0 + u)), hsh]
  have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
  let k₁ : ℤ := -⌊θ₁_u / (2 * Real.pi)⌋
  let k₂ : ℤ := -⌊θ₂_u / (2 * Real.pi)⌋
  let φ₁ : ℝ := θ₁_u + (k₁ : ℝ) * (2 * Real.pi)
  let φ₂ : ℝ := θ₂_u + (k₂ : ℝ) * (2 * Real.pi)
  have hφ_Icc : ∀ (θ : ℝ),
      θ + ((-⌊θ / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi) ∈ Icc (0 : ℝ) (2 * Real.pi) := by
    intro θ
    have hfl := Int.floor_le (θ / (2 * Real.pi))
    have hlt := (Int.lt_floor_add_one (θ / (2 * Real.pi))).le
    have hle1 : (⌊θ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ≤ θ :=
      (le_div_iff₀ h2pi_pos).mp hfl
    have hle2 : θ ≤ ((⌊θ / (2 * Real.pi)⌋ : ℝ) + 1) * (2 * Real.pi) :=
      (div_le_iff₀ h2pi_pos).mp hlt
    push_cast
    constructor <;> linarith
  have h2 : F (mkVec5 0 0 y θ₁_u θ₂_u) = F (mkVec5 0 0 y φ₁ φ₂) := by
    dsimp [φ₁, φ₂, k₁, k₂]
    rw [← hper1_int (-⌊θ₁_u / (2 * Real.pi)⌋) θ₁_u θ₂_u,
        ← hper2_int (-⌊θ₂_u / (2 * Real.pi)⌋) _ θ₂_u]
  rw [h1, h2]
  have hmem_K : mkVec5 0 0 y φ₁ φ₂ ∈ K_y :=
    ⟨(φ₁, φ₂), ⟨hφ_Icc θ₁_u, hφ_Icc θ₂_u⟩, rfl⟩
  simpa [Real.norm_eq_abs] using hC _ hmem_K

/-- **Direct Transverse Second-Derivative `IsUFlatUpTo` Upgrade (`m' + 1 → m' + 2`)**:
if `f` is `IsUFlatUpTo V (m' + 1)` and `pderiv5 1 (pderiv5 1 f)` is `IsUFlatUpTo V m'`, then
`f` is `IsUFlatUpTo V (m' + 2)`. -/
lemma upgrade_of_pderiv1_sq_flat5 {V : Set Vec5} (hOpen : IsOpen V) {m' : ℕ}
    {f : Vec5 → ℝ} (hf : IsUFlatUpTo V (m' + 1) f)
    (hdd : IsUFlatUpTo V m' (pderiv5 1 (pderiv5 1 f))) :
    IsUFlatUpTo V (m' + 2) f := by
  refine ⟨hf.1, isHorFlatUpTo_of_replicate5 hOpen (contDiffOn_pderiv5_of_isOpen hOpen hf.1 0) ?_⟩
  intro k hk z hz hz1
  by_cases hle : k ≤ m' + 1
  · exact hf.2.2 (List.replicate k 1) (by simp [hle]) z hz hz1
  · have hk_eq : k = m' + 2 := by omega
    subst hk_eq
    have hrep : List.replicate (m' + 2) (1 : Fin 5) = List.replicate m' 1 ++ [1, 1] :=
      List.replicate_add m' 2 (1 : Fin 5)
    rw [hrep, iterPderiv5_append]
    have hev : iterPderiv5 [1, 1] (pderiv5 0 f) =ᶠ[𝓝 z]
        pderiv5 0 (pderiv5 1 (pderiv5 1 f)) := by
      filter_upwards [hOpen.mem_nhds hz] with w hw
      simp only [iterPderiv5]
      have hev1 : pderiv5 1 (pderiv5 0 f) =ᶠ[𝓝 w] pderiv5 0 (pderiv5 1 f) := by
        filter_upwards [hOpen.mem_nhds hw] with u hu using
          Coordinate.partial_comm basisVec5 hOpen hf.1 hu 1 0
      rw [pderiv5_congr_nhds hev1 1]
      exact Coordinate.partial_comm basisVec5 hOpen
        (contDiffOn_pderiv5_of_isOpen hOpen hf.1 1) hw 1 0
    rw [iterPderiv5_congr_nhds (List.replicate m' 1) hev]
    exact hdd.2.2 (List.replicate m' 1) (by simp) z hz hz1

/-- **Diophantine-Free Bounded-Affinity `IsUFlatUpTo` Upgrade (`m → m + 1`)**:
on `V = collarBeltRegSet5 S g`, if `f` is `helixShift5`-invariant and `(2π, 2π)`-periodic,
`IsUFlatUpTo V m f`, and `IsUFlatUpTo V m (pderiv5 0 (pderiv5 1 f))`, then
`IsUFlatUpTo V (m + 1) f` (applicable at both `m = 0` and `m = m' + 1`). -/
lemma upgrade_of_pderiv0_pderiv1_flat_belt5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂)
    {m : ℕ} {f : Vec5 → ℝ}
    (hf_helix : ∀ w ∈ collarBeltRegSet5 S g, ∀ s : ℝ, f (w + helixShift5 Ω₁ Ω₂ s) = f w)
    (hf_per1 : ∀ w ∈ collarBeltRegSet5 S g, f (w + periodShift1_5) = f w)
    (hf_per2 : ∀ w ∈ collarBeltRegSet5 S g, f (w + periodShift2_5) = f w)
    (hf : IsUFlatUpTo (collarBeltRegSet5 S g) m f)
    (hmix : IsUFlatUpTo (collarBeltRegSet5 S g) m (pderiv5 0 (pderiv5 1 f))) :
    IsUFlatUpTo (collarBeltRegSet5 S g) (m + 1) f := by
  let V := collarBeltRegSet5 S g
  have hOpen : IsOpen V := isOpen_collarBeltRegSet5 S D.vacuum.smooth
  refine ⟨hf.1, isHorFlatUpTo_of_replicate5 hOpen (contDiffOn_pderiv5_of_isOpen hOpen hf.1 0) ?_⟩
  intro k hk z hz hz1
  by_cases hle : k ≤ m
  · exact hf.2.2 (List.replicate k 1) (by simp [hle]) z hz hz1
  · have hk_eq : k = m + 1 := by omega
    subst hk_eq
    let L1 := List.replicate (m + 1) (1 : Fin 5)
    let H : Vec5 → ℝ := iterPderiv5 L1 f
    have hH_sm : ContDiffOn ℝ (⊤ : ℕ∞) H V := contDiffOn_iterPderiv5 hOpen hf.1 L1
    have hH_helix : ∀ w ∈ V, ∀ s : ℝ, H (w + helixShift5 Ω₁ Ω₂ s) = H w := by
      intro w hw s
      have hws : w + helixShift5 Ω₁ Ω₂ s ∈ V := collarBeltRegSet5_helixShift5 D s hw
      dsimp [H]
      rw [← iterPderiv5_comp_translate hOpen (helixShift5 Ω₁ Ω₂ s) hf.1 L1 hws]
      refine iterPderiv5_congr_nhds L1 ?_
      filter_upwards [hOpen.mem_nhds hw] with u hu using hf_helix u hu s
    have hH_per1 : ∀ w ∈ V, H (w + periodShift1_5) = H w := by
      intro w hw
      have hws : w + periodShift1_5 ∈ V := collarBeltRegSet5_periodShift1 S g hw
      dsimp [H]
      rw [← iterPderiv5_comp_translate hOpen periodShift1_5 hf.1 L1 hws]
      refine iterPderiv5_congr_nhds L1 ?_
      filter_upwards [hOpen.mem_nhds hw] with u hu using hf_per1 u hu
    have hH_per2 : ∀ w ∈ V, H (w + periodShift2_5) = H w := by
      intro w hw
      have hws : w + periodShift2_5 ∈ V := collarBeltRegSet5_periodShift2 S g hw
      dsimp [H]
      rw [← iterPderiv5_comp_translate hOpen periodShift2_5 hf.1 L1 hws]
      refine iterPderiv5_congr_nhds L1 ?_
      filter_upwards [hOpen.mem_nhds hw] with u hu using hf_per2 u hu
    have hbound := bounded_along_u_on_beltRegSet5 D hH_sm.continuousOn
      hH_helix hH_per1 hH_per2 hz hz1
    have hmem_u : ∀ u : ℝ, z + u • basisVec5 0 ∈ V ∧ (z + u • basisVec5 0) 1 = 0 := by
      intro u
      have h1 : (z + u • basisVec5 0) 1 = 0 := by
        simp [basisVec5, EuclideanSpace.single, hz1]
      have hbox : z + u • basisVec5 0 ∈ collarBeltBox5 S :=
        ⟨by simpa [h1] using (show (0 : ℝ) ∈ Ioo (-S.r₀) S.r₀ from ⟨neg_lt_zero.mpr S.hr₀, S.hr₀⟩),
         by simpa [basisVec5, EuclideanSpace.single] using hz.1.2⟩
      exact ⟨horizon_mem_collarBeltRegSet5 D hbox h1, h1⟩
    have hshift_u : ∀ {G : Vec5 → ℝ} (hG_sm : ContDiffOn ℝ (⊤ : ℕ∞) G V) (u : ℝ),
        HasDerivAt (fun s : ℝ => G (z + s • basisVec5 0))
          (pderiv5 0 G (z + u • basisVec5 0)) u := by
      intro G hG_sm u
      have hdf : DifferentiableAt ℝ G (z + u • basisVec5 0) :=
        (hG_sm.contDiffAt (hOpen.mem_nhds (hmem_u u).1)).differentiableAt (by simp)
      have hγ : HasDerivAt (fun s : ℝ => z + s • basisVec5 0) (basisVec5 0) u := by
        have h1 := (hasDerivAt_id u).smul_const (basisVec5 0)
        rw [one_smul] at h1
        simpa using h1.const_add z
      exact hdf.hasFDerivAt.comp_hasDerivAt u hγ
    let φ : ℝ → ℝ := fun u => H (z + u • basisVec5 0)
    let φ' : ℝ → ℝ := fun u => pderiv5 0 H (z + u • basisVec5 0)
    have hd1 : ∀ u : ℝ, HasDerivAt φ (φ' u) u := hshift_u hH_sm
    have hd2 : ∀ u : ℝ, HasDerivAt φ' 0 u := by
      intro u
      have hd_raw := hshift_u (contDiffOn_pderiv5_of_isOpen hOpen hH_sm 0) u
      have hzero : pderiv5 0 (pderiv5 0 H) (z + u • basisVec5 0) = 0 := by
        let wu := z + u • basisVec5 0
        obtain ⟨hwu, hwu1⟩ := hmem_u u
        have hperm : ((0 : Fin 5) :: 0 :: L1).Perm (List.replicate m 1 ++ [0, 0, 1]) := by
          have hL1 : L1 = (1 : Fin 5) :: List.replicate m 1 := rfl
          rw [hL1]
          have p1 : ([(0 : Fin 5), 0, 1] ++ List.replicate m 1).Perm
              (List.replicate m 1 ++ [(0 : Fin 5), 0, 1]) := List.perm_append_comm
          simpa using p1
        change iterPderiv5 (0 :: 0 :: L1) f wu = 0
        rw [iterPderiv5_perm hOpen hf.1 hperm hwu, iterPderiv5_append]
        exact hmix.2.2 (List.replicate m 1) (by simp) wu hwu hwu1
      simpa [φ', hzero] using hd_raw
    have hφ'0 : φ' 0 = 0 := bounded_affine_deriv_eq_zero hbound hd1 hd2
    have hz0 : z + (0 : ℝ) • basisVec5 0 = z := by simp
    have hcomm : φ' 0 = iterPderiv5 L1 (pderiv5 0 f) z := by
      dsimp [φ', H]
      rw [hz0]
      have hrhs : iterPderiv5 L1 (pderiv5 0 f) z = iterPderiv5 (L1 ++ [0]) f z := by
        rw [iterPderiv5_append]; rfl
      rw [hrhs]
      exact iterPderiv5_perm hOpen hf.1 (List.perm_append_singleton 0 L1).symm hz
    linarith

/-- Coordinate projection continuous linear map `Vec3 →L[ℝ] ℝ`. -/
def proj3CLM (a : Fin 3) : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj a

/-- Open 3D belt domain `{x ∈ ℝ³ | x₀ ∈ (-1, 1)}` for the horizon cross-section chart `(y, θ₁, θ₂)`. -/
def beltDomain3 : Set Vec3 := {x : Vec3 | x 0 ∈ Ioo (-1 : ℝ) 1}

lemma isOpen_beltDomain3 : IsOpen beltDomain3 :=
  isOpen_Ioo.preimage (proj3CLM 0).continuous

/-- Continuous linear embedding `x = (y, θ₁, θ₂) ↦ (0, 0, y, θ₁, θ₂)` of `Vec3` into `Vec5`. -/
def embedBelt3_5CLM : Vec3 →L[ℝ] Vec5 :=
  (proj3CLM 0).smulRight (basisVec5 2) +
  (proj3CLM 1).smulRight (basisVec5 3) +
  (proj3CLM 2).smulRight (basisVec5 4)

/-- Projection `z = (u, r, y, θ₁, θ₂) ↦ (y, θ₁, θ₂)` from `Vec5` to `Vec3`. -/
def projBelt5_3 (z : Vec5) : Vec3 := mkVec3 (z 2) (z 3) (z 4)

lemma embedBelt3_5CLM_eq_mkVec5 (x : Vec3) :
    embedBelt3_5CLM x = mkVec5 0 0 (x 0) (x 1) (x 2) := by
  ext μ; fin_cases μ <;> simp [embedBelt3_5CLM, proj3CLM, mkVec5, basisVec5, EuclideanSpace.single]

lemma embedBelt3_5CLM_basisVec3 (a : Fin 3) :
    embedBelt3_5CLM (basisVec3 a) = basisVec5 (spatialIdx5 a) := by
  ext μ
  fin_cases a <;> fin_cases μ <;>
    simp [embedBelt3_5CLM, proj3CLM, basisVec3, basisVec5, spatialIdx5, EuclideanSpace.single]

lemma projBelt5_3_embedBelt3_5 (x : Vec3) :
    projBelt5_3 (embedBelt3_5CLM x) = x := by
  rw [embedBelt3_5CLM_eq_mkVec5]
  ext a; fin_cases a <;> simp [projBelt5_3, mkVec3, mkVec5]

lemma embedBelt3_5_mem_collarBeltRegSet5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x ∈ beltDomain3) :
    embedBelt3_5CLM x ∈ collarBeltRegSet5 S g ∧ (embedBelt3_5CLM x) 1 = 0 := by
  rw [embedBelt3_5CLM_eq_mkVec5]
  have hr0 : (0 : ℝ) ∈ Ioo (-S.r₀) S.r₀ := ⟨neg_lt_zero.mpr S.hr₀, S.hr₀⟩
  have h1 : (mkVec5 0 0 (x 0) (x 1) (x 2)) 1 = 0 := by simp [mkVec5]
  have hx0 : x 0 ∈ Ioo (-1 : ℝ) 1 := hx
  have hbox : mkVec5 0 0 (x 0) (x 1) (x 2) ∈ collarBeltBox5 S :=
    ⟨by simpa [mkVec5] using hr0, by simpa [mkVec5] using hx0⟩
  exact ⟨horizon_mem_collarBeltRegSet5 D hbox h1, h1⟩

lemma pderiv5_comm {V : Set Vec5} (hOpen : IsOpen V)
    {f : Vec5 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f V) {z : Vec5} (hz : z ∈ V) (α β : Fin 5) :
    pderiv5 α (pderiv5 β f) z = pderiv5 β (pderiv5 α f) z :=
  Coordinate.partial_comm basisVec5 hOpen hf hz α β

lemma hasDerivAt_along_basis3 {f3 : Vec3 → ℝ} (hf3 : ContDiffOn ℝ (⊤ : ℕ∞) f3 beltDomain3)
    {x : Vec3} (hx : x ∈ beltDomain3) (c : Fin 3) :
    HasDerivAt (fun t : ℝ => f3 (x + t • basisVec3 c)) (pderiv3 c f3 x) 0 := by
  have hpt : x + (0 : ℝ) • basisVec3 c = x := by simp
  have hdf : DifferentiableAt ℝ f3 (x + (0 : ℝ) • basisVec3 c) := by
    rw [hpt]
    exact (hf3.contDiffAt (isOpen_beltDomain3.mem_nhds hx)).differentiableAt (by simp)
  have hγ : HasDerivAt (fun t : ℝ => x + t • basisVec3 c) (basisVec3 c) (0 : ℝ) := by
    have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (basisVec3 c)
    rw [one_smul] at h1
    simpa using h1.const_add x
  have hc := hdf.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ
  rw [hpt] at hc
  exact hc

/-- If `F : Vec5 → ℝ` (`C^∞` on `collarBeltRegSet5 S g`) and `f3 : Vec3 → ℝ` (`C^∞` on `beltDomain3`)
satisfy `F w = f3 (projBelt5_3 w)` on `{w ∈ collarBeltRegSet5 S g | w 1 = 0}`, then their tangential
spatial partial derivatives coincide at every horizon belt point `z`. -/
lemma pderiv5_spatial_of_horizon_eq_projBelt
    {S : CompactT2HorizonShell3} {g : Sym2Field5}
    {F : Vec5 → ℝ} (hF_sm : ContDiffOn ℝ (⊤ : ℕ∞) F (collarBeltRegSet5 S g))
    (hOpenReg : IsOpen (collarBeltRegSet5 S g))
    {f3 : Vec3 → ℝ} (hf3_sm : ContDiffOn ℝ (⊤ : ℕ∞) f3 beltDomain3)
    (heq : ∀ w ∈ collarBeltRegSet5 S g, w 1 = 0 → F w = f3 (projBelt5_3 w))
    {z : Vec5} (hz : z ∈ collarBeltRegSet5 S g) (hz1 : z 1 = 0) (c : Fin 3) :
    pderiv5 (spatialIdx5 c) F z = pderiv3 c f3 (projBelt5_3 z) := by
  have hd5 : HasDerivAt (fun t : ℝ => F (z + t • basisVec5 (spatialIdx5 c)))
      (pderiv5 (spatialIdx5 c) F z) 0 :=
    hasDerivAt_along_basis5 hOpenReg hF_sm hz (spatialIdx5 c)
  let x := projBelt5_3 z
  have hx : x ∈ beltDomain3 := by simpa [x, projBelt5_3, beltDomain3, mkVec3] using hz.1.2
  have hd3 : HasDerivAt (fun t : ℝ => f3 (x + t • basisVec3 c)) (pderiv3 c f3 x) 0 :=
    hasDerivAt_along_basis3 hf3_sm hx c
  have hOpen_t : IsOpen {t : ℝ | z + t • basisVec5 (spatialIdx5 c) ∈ collarBeltRegSet5 S g} :=
    hOpenReg.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have h0_mem : (0 : ℝ) ∈ {t : ℝ | z + t • basisVec5 (spatialIdx5 c) ∈ collarBeltRegSet5 S g} := by
    simpa using hz
  have hev : (fun t : ℝ => F (z + t • basisVec5 (spatialIdx5 c))) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ => f3 (x + t • basisVec3 c) := by
    filter_upwards [hOpen_t.mem_nhds h0_mem] with t ht
    have ht1 : (z + t • basisVec5 (spatialIdx5 c)) 1 = 0 := by
      fin_cases c <;> simp [spatialIdx5, basisVec5, EuclideanSpace.single, hz1]
    have hpr : projBelt5_3 (z + t • basisVec5 (spatialIdx5 c)) = x + t • basisVec3 c := by
      ext a
      fin_cases c <;> fin_cases a <;>
        simp [projBelt5_3, x, mkVec3, spatialIdx5, basisVec5, basisVec3, EuclideanSpace.single]
    rw [heq _ ht ht1, hpr]
  exact (hd5.congr_of_eventuallyEq hev.symm).unique hd3

/-- Intrinsic 3D horizon twist 1-form `b_a(y, θ₁, θ₂) = -beltTwist1Jet S g y a` on `beltDomain3`
(matching `g_{uA} = -r b_A + O(r²)` in Hollands–Ishibashi / Dunajski–Lucietti / Colling). -/
def horizonTwist3 (S : CompactT2HorizonShell3) (g : Sym2Field5) (x : Vec3) (a : Fin 3) : ℝ :=
  - beltTwist1Jet S g (x 0) a

/-- Intrinsic 3D contravariant twist vector `b^c(x) = ∑_d γ^{cd}(x) b_d(x)` on `beltDomain3`. -/
def horizonTwistUpper3 (S : CompactT2HorizonShell3) (g : Sym2Field5) (x : Vec3) (c : Fin 3) : ℝ :=
  ∑ d : Fin 3, (S.sectionChartMetric3 g x)⁻¹ c d * horizonTwist3 S g x d

/-- Intrinsic 3D Levi-Civita covariant derivative `(∇^{(3)}_a w1)_b` of a 1-form `w1` on `Vec3`. -/
def covDerivCovec3 (γ : Vec3 → Matrix (Fin 3) (Fin 3) ℝ) (w1 : Vec3 → Fin 3 → ℝ)
    (x : Vec3) (a b : Fin 3) : ℝ :=
  pderiv3 a (fun u => w1 u b) x - ∑ c : Fin 3, christoffel3 γ x c a b * w1 x c

/-- Intrinsic 3D Levi-Civita divergence `∇^{(3)}_c V^c` of a vector field `V` on `Vec3`. -/
def divVec3 (γ : Vec3 → Matrix (Fin 3) (Fin 3) ℝ) (V : Vec3 → Fin 3 → ℝ) (x : Vec3) : ℝ :=
  ∑ c : Fin 3, (pderiv3 c (fun u => V u c) x + ∑ e : Fin 3, christoffel3 γ x c c e * V x e)

/-- Intrinsic 3D Dunajski–Lucietti–Colling near-horizon Einstein-twist tensor
`E_{ab}(x) = Ric^{(3)}_{ab} - (1/2)(∇^{(3)}_a b_b + ∇^{(3)}_b b_a) - (1/2) b_a b_b`. -/
def collingHorizonTensor3 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (x : Vec3) (a b : Fin 3) : ℝ :=
  ricci3 (S.sectionChartMetric3 g) x a b -
  (1 / 2 : ℝ) * (covDerivCovec3 (S.sectionChartMetric3 g) (horizonTwist3 S g) x a b +
    covDerivCovec3 (S.sectionChartMetric3 g) (horizonTwist3 S g) x b a) -
  (1 / 2 : ℝ) * (horizonTwist3 S g x a * horizonTwist3 S g x b)

lemma sectionChartMetric3_eq_collarBeltMetric5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    {x : Vec3} (hx : x ∈ beltDomain3) (a b : Fin 3) :
    S.sectionChartMetric3 g x a b =
      collarBeltMetric5 S g (embedBelt3_5CLM x) (spatialIdx5 a) (spatialIdx5 b) := by
  let w := embedBelt3_5CLM x
  have hw_eq : w = mkVec5 0 0 (x 0) (x 1) (x 2) := embedBelt3_5CLM_eq_mkVec5 x
  have hr0 : (0 : ℝ) ∈ Ioo (-S.r₀) S.r₀ := ⟨neg_lt_zero.mpr S.hr₀, S.hr₀⟩
  have hx0 : x 0 ∈ Ioo (-1 : ℝ) 1 := hx
  have hw_box : w ∈ collarBeltBox5 S := by
    rw [hw_eq]
    exact ⟨by simpa [mkVec5] using hr0, by simpa [mkVec5] using hx0⟩
  have hw1 : w 1 = 0 := by rw [hw_eq]; simp [mkVec5]
  have hpr : mkVec3 (w 2) (w 3) (w 4) = x := projBelt5_3_embedBelt3_5 x
  unfold collarBeltMetric5
  rw [pullbackSym2_5_eq_bilinForm5_colJ5,
      colJ5_collarBeltChart5_horizon_spatial S hw_box hw1 a,
      colJ5_collarBeltChart5_horizon_spatial S hw_box hw1 b, hpr]
  have hΦ : collarBeltChart5 S w = embed4_5 0 (S.chart (x 0) (x 1) (x 2)) := by
    rw [hw_eq]; simp [collarBeltChart5]
  rw [hΦ]
  rfl

lemma sectionChartMetric3_eq_y
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x ∈ beltDomain3) (a b : Fin 3) :
    S.sectionChartMetric3 g x a b = S.sectionChartMetric3 g (mkVec3 (x 0) 0 0) a b := by
  rw [sectionChartMetric3_eq_collarBeltMetric5 S g hx a b]
  obtain ⟨hw_reg, hw1⟩ := embedBelt3_5_mem_collarBeltRegSet5 D hx
  rw [collarBeltMetric5_horizon_spatial_eq_y D hw_reg.1 hw1 a b, embedBelt3_5CLM_eq_mkVec5]
  simp [mkVec5]

lemma contDiffOn_sectionChartMetric3
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂) (a b : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => S.sectionChartMetric3 g x a b) beltDomain3 := by
  have hm : MapsTo (⇑embedBelt3_5CLM) beltDomain3 (collarBeltBox5 S) :=
    fun _ hx => (embedBelt3_5_mem_collarBeltRegSet5 D hx).1.1
  exact ((contDiffOn_collarBeltMetric5 S D.vacuum.smooth (spatialIdx5 a) (spatialIdx5 b)).comp
    embedBelt3_5CLM.contDiff.contDiffOn hm).congr fun x hx =>
      sectionChartMetric3_eq_collarBeltMetric5 S g hx a b

lemma sectionChartMetric3_isSymm
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x ∈ beltDomain3) :
    (S.sectionChartMetric3 g x).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply]
  rw [sectionChartMetric3_eq_collarBeltMetric5 S g hx b a,
      sectionChartMetric3_eq_collarBeltMetric5 S g hx a b]
  have hsym := collarBeltMetric5_isSymm S
    (fun z hz => (D.vacuum.lorentzian z hz).isSymm)
    (embedBelt3_5_mem_collarBeltRegSet5 D hx).1.1
  exact congr_fun (congr_fun hsym (spatialIdx5 a)) (spatialIdx5 b)

lemma collarBeltMetric5_horizon_inv_spatial_eq
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂)
    {z : Vec5} (hz : z ∈ collarBeltRegSet5 S g) (hz1 : z 1 = 0) (a b : Fin 3) :
    (collarBeltMetric5 S g z)⁻¹ (spatialIdx5 a) (spatialIdx5 b) =
      (S.sectionChartMetric3 g (projBelt5_3 z))⁻¹ a b := by
  have hx : projBelt5_3 z ∈ beltDomain3 := by
    simpa [projBelt5_3, beltDomain3, mkVec3] using hz.1.2
  have hγ_eq : (fun c d : Fin 3 => collarBeltMetric5 S g z (spatialIdx5 c) (spatialIdx5 d)) =
      S.sectionChartMetric3 g (projBelt5_3 z) := by
    ext c d
    rw [collarBeltMetric5_horizon_spatial_eq_y D hz.1 hz1 c d,
        sectionChartMetric3_eq_y D hx c d]
    simp [projBelt5_3, mkVec3]
  rw [collarBeltMetric5_inv_eq D hz, hγ_eq]
  fin_cases a <;> fin_cases b <;> rfl

lemma sectionChartMetric3_det_ne_zero
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x ∈ beltDomain3) :
    (S.sectionChartMetric3 g x).det ≠ 0 := by
  obtain ⟨hw_reg, hw1⟩ := embedBelt3_5_mem_collarBeltRegSet5 D hx
  let M := collarBeltMetric5 S g (embedBelt3_5CLM x)
  have hMMi : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hw_reg.2)
  obtain ⟨_, h0a, _⟩ := collarBeltMetric5_horizon_zero_entries D hw_reg.1 hw1
  obtain ⟨_, _, _, h1a⟩ := collarBeltMetric5_one_entries D hw_reg.1
  have hsym := collarBeltMetric5_isSymm S
    (fun z hz => (D.vacuum.lorentzian z hz).isSymm) hw_reg.1
  have hγ_mul : S.sectionChartMetric3 g x * (S.sectionChartMetric3 g x)⁻¹ = 1 := by
    ext a c
    have hm := congr_fun (congr_fun hMMi (spatialIdx5 a)) (spatialIdx5 c)
    rw [Matrix.mul_apply, Fin.sum_univ_five] at hm
    have hM_a0 : M (spatialIdx5 a) 0 = 0 := by
      have hs := congr_fun (congr_fun hsym 0) (spatialIdx5 a)
      simpa [Matrix.transpose_apply, M] using hs.trans (h0a a)
    have hM_a1 : M (spatialIdx5 a) 1 = 0 := h1a.2 a
    rw [hM_a0, hM_a1, zero_mul, zero_mul, zero_add, zero_add] at hm
    have hpr : projBelt5_3 (embedBelt3_5CLM x) = x := projBelt5_3_embedBelt3_5 x
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    have hrew : ∀ b : Fin 3,
        S.sectionChartMetric3 g x a b * (S.sectionChartMetric3 g x)⁻¹ b c =
          M (spatialIdx5 a) (spatialIdx5 b) * M⁻¹ (spatialIdx5 b) (spatialIdx5 c) := fun b => by
      rw [sectionChartMetric3_eq_collarBeltMetric5 S g hx a b,
          collarBeltMetric5_horizon_inv_spatial_eq D hw_reg hw1 b c, hpr]
    rw [hrew 0, hrew 1, hrew 2]
    have h1_eq : (1 : Matrix (Fin 5) (Fin 5) ℝ) (spatialIdx5 a) (spatialIdx5 c) =
        (1 : Matrix (Fin 3) (Fin 3) ℝ) a c := by
      fin_cases a <;> fin_cases c <;> simp [spatialIdx5, Matrix.one_apply]
    simpa [spatialIdx5, h1_eq] using hm
  have hdet1 : (S.sectionChartMetric3 g x).det * (S.sectionChartMetric3 g x)⁻¹.det = 1 := by
    rw [← Matrix.det_mul, hγ_mul, Matrix.det_one]
  exact left_ne_zero_of_mul_eq_one hdet1

lemma horizonTwist3_eq_neg_pderiv1_belt
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x ∈ beltDomain3) (a : Fin 3) :
    horizonTwist3 S g x a =
      - pderiv5 1 (fun w => collarBeltMetric5 S g w 0 (spatialIdx5 a)) (embedBelt3_5CLM x) := by
  obtain ⟨hw_reg, hw1⟩ := embedBelt3_5_mem_collarBeltRegSet5 D hx
  rw [pderiv5_one_collarBeltMetric5_zero_spatial_eq_y D hw_reg.1 hw1 a,
      embedBelt3_5CLM_eq_mkVec5]
  simp [horizonTwist3, mkVec5]

lemma contDiffOn_horizonTwist3
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂) (a : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => horizonTwist3 S g x a) beltDomain3 := by
  have hm : MapsTo (⇑embedBelt3_5CLM) beltDomain3 (collarBeltBox5 S) :=
    fun _ hx => (embedBelt3_5_mem_collarBeltRegSet5 D hx).1.1
  have hp : ContDiffOn ℝ (⊤ : ℕ∞)
      (pderiv5 1 (fun w => collarBeltMetric5 S g w 0 (spatialIdx5 a))) (collarBeltBox5 S) :=
    contDiffOn_pderiv5_of_isOpen (isOpen_collarBeltBox5 S)
      (contDiffOn_collarBeltMetric5 S D.vacuum.smooth 0 (spatialIdx5 a)) 1
  exact (hp.comp embedBelt3_5CLM.contDiff.contDiffOn hm).neg.congr fun x hx =>
    horizonTwist3_eq_neg_pderiv1_belt D hx a

lemma christoffel5_horizon_spatial_eq_christoffel3
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂)
    {z : Vec5} (hz : z ∈ collarBeltRegSet5 S g) (hz1 : z 1 = 0) (e c d : Fin 3) :
    christoffel5 (collarBeltMetric5 S g) z (spatialIdx5 e) (spatialIdx5 c) (spatialIdx5 d) =
      christoffel3 (S.sectionChartMetric3 g) (projBelt5_3 z) e c d := by
  have hOpenReg : IsOpen (collarBeltRegSet5 S g) := isOpen_collarBeltRegSet5 S D.vacuum.smooth
  have hG_sm : ∀ μ ν : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => collarBeltMetric5 S g w μ ν) (collarBeltRegSet5 S g) :=
    fun μ ν => (contDiffOn_collarBeltMetric5 S D.vacuum.smooth μ ν).mono (fun _ h => h.1)
  obtain ⟨_, _, _, hie1, hie0⟩ := collarBeltMetric5_inv_horizon_entries D hz hz1
  have hp_sp : ∀ p q r : Fin 3,
      pderiv5 (spatialIdx5 p)
        (fun w => collarBeltMetric5 S g w (spatialIdx5 q) (spatialIdx5 r)) z =
      pderiv3 p (fun x => S.sectionChartMetric3 g x q r) (projBelt5_3 z) := fun p q r =>
    pderiv5_spatial_of_horizon_eq_projBelt (hG_sm (spatialIdx5 q) (spatialIdx5 r)) hOpenReg
      (contDiffOn_sectionChartMetric3 D q r)
      (fun w hw hw1 => by
        have hxw : projBelt5_3 w ∈ beltDomain3 := by
          simpa [projBelt5_3, beltDomain3, mkVec3] using hw.1.2
        rw [collarBeltMetric5_horizon_spatial_eq_y D hw.1 hw1 q r,
            sectionChartMetric3_eq_y D hxw q r]
        simp [projBelt5_3, mkVec3])
      hz hz1 p
  unfold christoffel5 christoffel3 Coordinate.christoffel
  rw [Fin.sum_univ_five, Fin.sum_univ_three, hie0 e, hie1 e, zero_mul, zero_mul, zero_add, zero_add]
  have hi : ∀ f : Fin 3,
      (collarBeltMetric5 S g z)⁻¹ (spatialIdx5 e) (spatialIdx5 f) =
        (S.sectionChartMetric3 g (projBelt5_3 z))⁻¹ e f :=
    fun f => collarBeltMetric5_horizon_inv_spatial_eq D hz hz1 e f
  simp only [show (2 : Fin 5) = spatialIdx5 0 from rfl,
    show (3 : Fin 5) = spatialIdx5 1 from rfl,
    show (4 : Fin 5) = spatialIdx5 2 from rfl,
    hi 0, hi 1, hi 2, hp_sp]

lemma contDiffOn_christoffel3_section
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂) (e c d : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => christoffel3 (S.sectionChartMetric3 g) x e c d) beltDomain3 :=
  Coordinate.smooth_christoffel basisVec3 isOpen_beltDomain3
    (fun a b => contDiffOn_sectionChartMetric3 D a b)
    (fun _ hx => sectionChartMetric3_det_ne_zero D hx) e c d

lemma pderiv5_one_collarBeltMetric5_spatial_zero_eq
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂)
    {z : Vec5} (hz : z ∈ collarBeltBox5 S) (hz1 : z 1 = 0) (a : Fin 3) :
    pderiv5 1 (fun w => collarBeltMetric5 S g w (spatialIdx5 a) 0) z =
      - horizonTwist3 S g (projBelt5_3 z) a := by
  have hev : (fun w => collarBeltMetric5 S g w (spatialIdx5 a) 0) =ᶠ[𝓝 z]
      fun w => collarBeltMetric5 S g w 0 (spatialIdx5 a) := by
    filter_upwards [(isOpen_collarBeltBox5 S).mem_nhds hz] with w hw
    have hsym := collarBeltMetric5_isSymm S
      (fun x hx => (D.vacuum.lorentzian x hx).isSymm) hw
    exact congr_fun (congr_fun hsym 0) (spatialIdx5 a)
  rw [pderiv5_congr_nhds hev 1, pderiv5_one_collarBeltMetric5_zero_spatial_eq_y D hz hz1 a]
  simp [horizonTwist3, projBelt5_3, mkVec3]

lemma pderiv5_one_inv_one_row_col_horizon
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂)
    {z : Vec5} (hz : z ∈ collarBeltRegSet5 S g) (hz1 : z 1 = 0) :
    pderiv5 1 (fun w => (collarBeltMetric5 S g w)⁻¹ 1 1) z = 0 ∧
    (∀ e : Fin 3,
      pderiv5 1 (fun w => (collarBeltMetric5 S g w)⁻¹ 1 (spatialIdx5 e)) z =
        horizonTwistUpper3 S g (projBelt5_3 z) e) ∧
    (∀ e : Fin 3,
      pderiv5 1 (fun w => (collarBeltMetric5 S g w)⁻¹ (spatialIdx5 e) 1) z =
        horizonTwistUpper3 S g (projBelt5_3 z) e) := by
  let G := collarBeltMetric5 S g
  have hOpenReg : IsOpen (collarBeltRegSet5 S g) := isOpen_collarBeltRegSet5 S D.vacuum.smooth
  have hG_sm : ∀ μ ν : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => G w μ ν) (collarBeltRegSet5 S g) :=
    fun μ ν => (contDiffOn_collarBeltMetric5 S D.vacuum.smooth μ ν).mono (fun _ h => h.1)
  have hinv_sm : ∀ μ ν : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => (G w)⁻¹ μ ν) (collarBeltRegSet5 S g) :=
    fun μ ν => Coordinate.smooth_inv hG_sm (fun _ hw => hw.2) μ ν
  obtain ⟨_, h0a, _⟩ := collarBeltMetric5_horizon_zero_entries D hz.1 hz1
  obtain ⟨_, _, _, hia1, _⟩ := collarBeltMetric5_inv_horizon_entries D hz hz1
  have hx : projBelt5_3 z ∈ beltDomain3 := by
    simpa [projBelt5_3, beltDomain3, mkVec3] using hz.1.2
  have hγ_inv_symm : (S.sectionChartMetric3 g (projBelt5_3 z))⁻¹.IsSymm :=
    (sectionChartMetric3_isSymm D hx).inv
  -- 1. `∂_1 (G⁻¹)_{1 1}(z) = 0`:
  have h11 : pderiv5 1 (fun w => (G w)⁻¹ 1 1) z = 0 := by
    have hev : (fun w => (G w)⁻¹ 1 1) =ᶠ[𝓝 z]
        fun w => - G w 0 0 - ∑ c : Fin 3, G w 0 (spatialIdx5 c) * (G w)⁻¹ (spatialIdx5 c) 1 := by
      filter_upwards [hOpenReg.mem_nhds hz] with w hw
      rw [collarBeltMetric5_inv_eq D hw]
      simp only [Fin.sum_univ_three, gncBlockInvMat5, spatialIdx5, Fin.isValue]
      ring
    have hd00 : DifferentiableAt ℝ (fun w => G w 0 0) z :=
      ((hG_sm 0 0).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp)
    have hdc : ∀ c ∈ (Finset.univ : Finset (Fin 3)),
        DifferentiableAt ℝ (fun w => G w 0 (spatialIdx5 c) * (G w)⁻¹ (spatialIdx5 c) 1) z :=
      fun c _ =>
        (((hG_sm 0 (spatialIdx5 c)).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp)).mul
        (((hinv_sm (spatialIdx5 c) 1).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp))
    have hsum0 : pderiv5 1
        (fun w => ∑ c : Fin 3, G w 0 (spatialIdx5 c) * (G w)⁻¹ (spatialIdx5 c) 1) z = 0 := by
      rw [pderiv5_sum Finset.univ hdc 1]
      refine Finset.sum_eq_zero fun c _ => ?_
      exact pderiv5_mul_eq_zero_of_both_zero
        (((hG_sm 0 (spatialIdx5 c)).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp))
        (((hinv_sm (spatialIdx5 c) 1).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp))
        (h0a c) (hia1 c) 1
    rw [pderiv5_congr_nhds hev 1,
        pderiv5_sub (f₁ := fun w => - G w 0 0)
          (f₂ := fun w => ∑ c : Fin 3, G w 0 (spatialIdx5 c) * (G w)⁻¹ (spatialIdx5 c) 1)
          hd00.neg (DifferentiableAt.fun_sum hdc) 1,
        hsum0]
    have hneg : pderiv5 1 (fun w => - G w 0 0) z = - pderiv5 1 (fun w => G w 0 0) z := by
      simpa using pderiv5_const_mul (-1) hd00 1
    rw [hneg]
    dsimp only [G]
    rw [pderiv5_one_collarBeltMetric5_zero_zero_eq_zero D hz.1 hz1]
    ring
  -- 2. `∂_1 (G⁻¹)_{1, e+2}(z) = b^e`:
  have h1e : ∀ e : Fin 3,
      pderiv5 1 (fun w => (G w)⁻¹ 1 (spatialIdx5 e)) z =
        horizonTwistUpper3 S g (projBelt5_3 z) e := by
    intro e
    have hev : (fun w => (G w)⁻¹ 1 (spatialIdx5 e)) =ᶠ[𝓝 z]
        fun w => ∑ f : Fin 3, (- G w 0 (spatialIdx5 f)) *
          (G w)⁻¹ (spatialIdx5 f) (spatialIdx5 e) := by
      filter_upwards [hOpenReg.mem_nhds hz] with w hw
      dsimp only [G]
      rw [collarBeltMetric5_inv_eq D hw]
      fin_cases e <;>
        (simp only [Fin.sum_univ_three, gncBlockInvMat5, spatialIdx5, Fin.isValue]; ring)
    have hdf : ∀ f ∈ (Finset.univ : Finset (Fin 3)),
        DifferentiableAt ℝ
          (fun w => (- G w 0 (spatialIdx5 f)) * (G w)⁻¹ (spatialIdx5 f) (spatialIdx5 e)) z :=
      fun f _ =>
        ((((hG_sm 0 (spatialIdx5 f)).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt
          (by simp)).neg).mul
        (((hinv_sm (spatialIdx5 f) (spatialIdx5 e)).contDiffAt
          (hOpenReg.mem_nhds hz)).differentiableAt (by simp))
    rw [pderiv5_congr_nhds hev 1, pderiv5_sum Finset.univ hdf 1]
    unfold horizonTwistUpper3
    refine Finset.sum_congr rfl fun f _ => ?_
    have hd1 : DifferentiableAt ℝ (fun w => - G w 0 (spatialIdx5 f)) z :=
      (((hG_sm 0 (spatialIdx5 f)).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp)).neg
    have hd2 : DifferentiableAt ℝ (fun w => (G w)⁻¹ (spatialIdx5 f) (spatialIdx5 e)) z :=
      ((hinv_sm (spatialIdx5 f) (spatialIdx5 e)).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt
        (by simp)
    rw [pderiv5_mul (f₁ := fun w => - G w 0 (spatialIdx5 f))
        (f₂ := fun w => (G w)⁻¹ (spatialIdx5 f) (spatialIdx5 e)) hd1 hd2 1]
    have hz0 : - G z 0 (spatialIdx5 f) = 0 := by dsimp only [G]; rw [h0a f]; ring
    have hp1 : pderiv5 1 (fun w => - G w 0 (spatialIdx5 f)) z =
        horizonTwist3 S g (projBelt5_3 z) f := by
      have hneg := pderiv5_const_mul (-1)
        (((hG_sm 0 (spatialIdx5 f)).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp)) 1
      have hfn : (fun w => (-1 : ℝ) * G w 0 (spatialIdx5 f)) = fun w => - G w 0 (spatialIdx5 f) := by
        ext w; ring
      rw [← hfn, hneg]
      dsimp only [G]
      rw [pderiv5_one_collarBeltMetric5_zero_spatial_eq_y D hz.1 hz1 f]
      simp [horizonTwist3, projBelt5_3, mkVec3]
    rw [hz0, zero_mul, add_zero, hp1]
    dsimp only [G]
    rw [collarBeltMetric5_horizon_inv_spatial_eq D hz hz1 f e]
    have hsym_ef : (S.sectionChartMetric3 g (projBelt5_3 z))⁻¹ f e =
        (S.sectionChartMetric3 g (projBelt5_3 z))⁻¹ e f := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hγ_inv_symm e) f
    rw [hsym_ef]; ring
  -- 3. `∂_1 (G⁻¹)_{e+2, 1}(z) = b^e` by symmetry of `G⁻¹`:
  have he1 : ∀ e : Fin 3,
      pderiv5 1 (fun w => (G w)⁻¹ (spatialIdx5 e) 1) z =
        horizonTwistUpper3 S g (projBelt5_3 z) e := by
    intro e
    have hev : (fun w => (G w)⁻¹ (spatialIdx5 e) 1) =ᶠ[𝓝 z]
        fun w => (G w)⁻¹ 1 (spatialIdx5 e) := by
      filter_upwards [hOpenReg.mem_nhds hz] with w hw
      have hs := (collarBeltMetric5_isSymm S
        (fun x hx => (D.vacuum.lorentzian x hx).isSymm) hw.1).inv
      simpa [Matrix.transpose_apply, G] using congr_fun (congr_fun hs 1) (spatialIdx5 e)
    rw [pderiv5_congr_nhds hev 1, h1e e]
  exact ⟨h11, h1e, he1⟩

/-- **Exact Horizon Evaluation of `Ric_{A, B}|_{r=0}` (`A, B ∈ {2, 3, 4}`)**:
on `{z ∈ collarBeltRegSet5 S g | z 1 = 0}`,
`ricci5 G z (a+2) (b+2) = - ∂_0 ∂_1 G_{b+2, a+2}(z) + E_{ab}(y, θ₁, θ₂)`,
where `E_{ab} = collingHorizonTensor3 S g` is the intrinsic 3D Dunajski–Lucietti–Colling tensor. -/
theorem ricci5_collarBeltMetric5_horizon_spatial_spatial
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂)
    {z : Vec5} (hz : z ∈ collarBeltRegSet5 S g) (hz1 : z 1 = 0) (a b : Fin 3) :
    ricci5 (collarBeltMetric5 S g) z (spatialIdx5 a) (spatialIdx5 b) =
      - pderiv5 0 (pderiv5 1
          (fun w => collarBeltMetric5 S g w (spatialIdx5 b) (spatialIdx5 a))) z +
        collingHorizonTensor3 S g (projBelt5_3 z) a b := by
  let G := collarBeltMetric5 S g
  let A := spatialIdx5 a
  let B := spatialIdx5 b
  let x := projBelt5_3 z
  have hOpenReg : IsOpen (collarBeltRegSet5 S g) := isOpen_collarBeltRegSet5 S D.vacuum.smooth
  have hG_sm : ∀ μ ν : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => G w μ ν) (collarBeltRegSet5 S g) :=
    fun μ ν => (contDiffOn_collarBeltMetric5 S D.vacuum.smooth μ ν).mono (fun _ h => h.1)
  have hdG_sm : ∀ α μ ν : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (pderiv5 α (fun w => G w μ ν)) (collarBeltRegSet5 S g) :=
    fun α μ ν => contDiffOn_pderiv5_of_isOpen hOpenReg (hG_sm μ ν) α
  have hinv_sm : ∀ μ ν : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => (G w)⁻¹ μ ν) (collarBeltRegSet5 S g) :=
    fun μ ν => Coordinate.smooth_inv hG_sm (fun _ hw => hw.2) μ ν
  have hΓ_sm : ∀ σ μ ν : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => christoffel5 G w σ μ ν) (collarBeltRegSet5 S g) :=
    fun σ μ ν => Coordinate.smooth_christoffel basisVec5 hOpenReg hG_sm (fun _ hw => hw.2) σ μ ν
  have hG_symm : ∀ w ∈ collarBeltRegSet5 S g, (G w).IsSymm :=
    fun w hw => collarBeltMetric5_isSymm S (fun u hu => (D.vacuum.lorentzian u hu).isSymm) hw.1
  have hΓ_symm : ∀ w ∈ collarBeltRegSet5 S g, ∀ σ μ ν : Fin 5,
      christoffel5 G w σ μ ν = christoffel5 G w σ ν μ :=
    fun w hw σ μ ν => Coordinate.christoffel_symm basisVec5 hOpenReg hG_symm hw σ μ ν
  obtain ⟨hi10, hi11, hi1c, _, _⟩ := collarBeltMetric5_inv_horizon_entries D hz hz1
  obtain ⟨hc100, hc110_raw, hc1c0, hc1c1, hc1cd, hcc00, hccd0, _⟩ :=
    christoffel5_collarBeltMetric5_horizon_eval D hz hz1
  obtain ⟨hd_inv11, hd_inv1e, _⟩ := pderiv5_one_inv_one_row_col_horizon D hz hz1
  have hp1_00 : pderiv5 1 (fun w => G w 0 0) z = 0 :=
    pderiv5_one_collarBeltMetric5_zero_zero_eq_zero D hz.1 hz1
  have hc110 : christoffel5 G z 1 1 0 = 0 := by rw [hc110_raw, hp1_00, mul_zero]
  have hc000 : christoffel5 G z 0 0 0 = 0 := by
    rw [christoffel5_collarBeltMetric5_zero D hz 0 0, hp1_00, mul_zero]
  -- Tangential derivatives of `∂_1 G_{c+2, 0}` on `{w 1 = 0}`:
  have hp_twist : ∀ c d : Fin 3,
      pderiv5 (spatialIdx5 c) (pderiv5 1 (fun w => G w (spatialIdx5 d) 0)) z =
        - pderiv3 c (fun u => horizonTwist3 S g u d) x := by
    intro c d
    have h1 := pderiv5_spatial_of_horizon_eq_projBelt (hdG_sm 1 (spatialIdx5 d) 0) hOpenReg
      (contDiffOn_horizonTwist3 D d).neg
      (fun w hw hw1 => pderiv5_one_collarBeltMetric5_spatial_zero_eq D hw.1 hw1 d)
      hz hz1 c
    have hd_tw : DifferentiableAt ℝ (fun u => horizonTwist3 S g u d) x :=
      ((contDiffOn_horizonTwist3 D d).contDiffAt
        (isOpen_beltDomain3.mem_nhds (by simpa [x, projBelt5_3, beltDomain3, mkVec3] using hz.1.2))).differentiableAt
        (by simp)
    have hneg3 : pderiv3 c (fun u => - horizonTwist3 S g u d) x =
        - pderiv3 c (fun u => horizonTwist3 S g u d) x := by
      have hfn : (fun u => - horizonTwist3 S g u d) = fun u => (-1 : ℝ) * horizonTwist3 S g u d := by
        ext u; ring
      rw [hfn]
      unfold pderiv3 Coordinate.partialAlong
      rw [(hd_tw.hasFDerivAt.const_mul (-1)).fderiv]; simp
    exact h1.trans hneg3
  -- 1. `σ = 0` derivative terms: `∂_0 Γ^0_{B A}(z) - ∂_B Γ^0_{0 A}(z)`:
  have hd_0_BA : pderiv5 0 (fun w => christoffel5 G w 0 B A) z =
      -(1 / 2 : ℝ) * pderiv5 0 (pderiv5 1 (fun w => G w B A)) z := by
    have hev : (fun w => christoffel5 G w 0 B A) =ᶠ[𝓝 z]
        fun w => (-(1 / 2 : ℝ)) * pderiv5 1 (fun u => G u B A) w := by
      filter_upwards [hOpenReg.mem_nhds hz] with w hw using
        christoffel5_collarBeltMetric5_zero D hw B A
    rw [pderiv5_congr_nhds hev 0,
        pderiv5_const_mul (-(1 / 2 : ℝ))
          (((hdG_sm 1 B A).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp)) 0]
  have hd_B_00A : pderiv5 B (fun w => christoffel5 G w 0 0 A) z =
      (1 / 2 : ℝ) * pderiv3 b (fun u => horizonTwist3 S g u a) x := by
    have hev : (fun w => christoffel5 G w 0 0 A) =ᶠ[𝓝 z]
        fun w => (-(1 / 2 : ℝ)) * pderiv5 1 (fun u => G u A 0) w := by
      filter_upwards [hOpenReg.mem_nhds hz] with w hw
      rw [hΓ_symm w hw 0 0 A, christoffel5_collarBeltMetric5_zero D hw A 0]
    rw [pderiv5_congr_nhds hev B,
        pderiv5_const_mul (-(1 / 2 : ℝ))
          (((hdG_sm 1 A 0).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp)) B,
        hp_twist b a]
    ring
  -- 2. `σ = 1` derivative terms: `∂_1 Γ^1_{B A}(z) - ∂_B Γ^1_{1 A}(z)`:
  have hd_B_11A : pderiv5 B (fun w => christoffel5 G w 1 1 A) z =
      -(1 / 2 : ℝ) * pderiv3 b (fun u => horizonTwist3 S g u a) x := by
    have h1 := pderiv5_spatial_of_horizon_eq_projBelt (hΓ_sm 1 1 A) hOpenReg
      (contDiffOn_const.mul (contDiffOn_horizonTwist3 D a).neg)
      (fun w hw hw1 => by
        rw [hΓ_symm w hw 1 1 A,
            (christoffel5_collarBeltMetric5_horizon_eval D hw hw1).2.2.2.1 a,
            pderiv5_one_collarBeltMetric5_spatial_zero_eq D hw.1 hw1 a])
      hz hz1 b
    have hd_tw : DifferentiableAt ℝ (fun u => horizonTwist3 S g u a) x :=
      ((contDiffOn_horizonTwist3 D a).contDiffAt
        (isOpen_beltDomain3.mem_nhds (by simpa [x, projBelt5_3, beltDomain3, mkVec3] using hz.1.2))).differentiableAt
        (by simp)
    have h3 : pderiv3 b (fun u => (1 / 2 : ℝ) * (- horizonTwist3 S g u a)) x =
        -(1 / 2 : ℝ) * pderiv3 b (fun u => horizonTwist3 S g u a) x := by
      have hfn : (fun u => (1 / 2 : ℝ) * (- horizonTwist3 S g u a)) =
          fun u => (-(1 / 2 : ℝ)) * horizonTwist3 S g u a := by ext u; ring
      rw [hfn]
      unfold pderiv3 Coordinate.partialAlong
      rw [(hd_tw.hasFDerivAt.const_mul (-(1 / 2 : ℝ))).fderiv]; simp
    exact h1.trans h3
  have hd_1_1BA : pderiv5 1 (fun w => christoffel5 G w 1 B A) z =
      -(1 / 2 : ℝ) * pderiv5 0 (pderiv5 1 (fun w => G w B A)) z -
      (1 / 2 : ℝ) * (pderiv3 b (fun u => horizonTwist3 S g u a) x +
        pderiv3 a (fun u => horizonTwist3 S g u b) x) +
      ∑ e : Fin 3, horizonTwist3 S g x e * christoffel3 (S.sectionChartMetric3 g) x e b a := by
    let S3 : Fin 3 → Vec5 → ℝ := fun e w =>
      pderiv5 B (fun u => G u A (spatialIdx5 e)) w +
      pderiv5 A (fun u => G u B (spatialIdx5 e)) w -
      pderiv5 (spatialIdx5 e) (fun u => G u B A) w
    have hS3_sm : ∀ e : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (S3 e) (collarBeltRegSet5 S g) :=
      fun e => ((hdG_sm B A (spatialIdx5 e)).add (hdG_sm A B (spatialIdx5 e))).sub
        (hdG_sm (spatialIdx5 e) B A)
    have hev_Γ : (fun w => christoffel5 G w 1 B A) =ᶠ[𝓝 z]
        fun w =>
          (1 / 2 : ℝ) * (pderiv5 B (fun u => G u A 0) w + pderiv5 A (fun u => G u B 0) w -
            pderiv5 0 (fun u => G u B A) w) -
          (1 / 2 : ℝ) * ((G w)⁻¹ 1 1 * pderiv5 1 (fun u => G u B A) w) +
          (1 / 2 : ℝ) * ∑ e : Fin 3, (G w)⁻¹ 1 (spatialIdx5 e) * S3 e w := by
      filter_upwards [hOpenReg.mem_nhds hz] with w hw
      have hi10_w : (G w)⁻¹ 1 0 = 1 := by rw [collarBeltMetric5_inv_eq D hw]; rfl
      have hp_B1 : pderiv5 B (fun u => G u A 1) w = 0 :=
        (pderiv5_collarBeltMetric5_one_eq_zero D hw.1 B A).2
      have hp_A1 : pderiv5 A (fun u => G u B 1) w = 0 :=
        (pderiv5_collarBeltMetric5_one_eq_zero D hw.1 A B).2
      unfold christoffel5 Coordinate.christoffel
      rw [Fin.sum_univ_five, Fin.sum_univ_three, hi10_w]
      change (1 / 2 : ℝ) * (1 * _ + (G w)⁻¹ 1 1 *
          (pderiv5 B (fun u => G u A 1) w + pderiv5 A (fun u => G u B 1) w -
            pderiv5 1 (fun u => G u B A) w) +
        (G w)⁻¹ 1 2 * _ + (G w)⁻¹ 1 3 * _ + (G w)⁻¹ 1 4 * _) = _
      rw [hp_B1, hp_A1]
      dsimp [S3, spatialIdx5]
      ring
    have hdiff_at : ∀ {F : Vec5 → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) F (collarBeltRegSet5 S g) →
        DifferentiableAt ℝ F z :=
      fun hF => (hF.contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp)
    have hterm1 : pderiv5 1
        (fun w => (1 / 2 : ℝ) * (pderiv5 B (fun u => G u A 0) w + pderiv5 A (fun u => G u B 0) w -
          pderiv5 0 (fun u => G u B A) w)) z =
        -(1 / 2 : ℝ) * pderiv5 0 (pderiv5 1 (fun w => G w B A)) z -
        (1 / 2 : ℝ) * (pderiv3 b (fun u => horizonTwist3 S g u a) x +
          pderiv3 a (fun u => horizonTwist3 S g u b) x) := by
      rw [pderiv5_const_mul (1 / 2 : ℝ)
            (f := fun w => pderiv5 B (fun u => G u A 0) w + pderiv5 A (fun u => G u B 0) w -
              pderiv5 0 (fun u => G u B A) w)
            (((hdiff_at (hdG_sm B A 0)).add (hdiff_at (hdG_sm A B 0))).sub (hdiff_at (hdG_sm 0 B A))) 1,
          pderiv5_sub
            (f₁ := fun w => pderiv5 B (fun u => G u A 0) w + pderiv5 A (fun u => G u B 0) w)
            (f₂ := fun w => pderiv5 0 (fun u => G u B A) w)
            ((hdiff_at (hdG_sm B A 0)).add (hdiff_at (hdG_sm A B 0)))
            (hdiff_at (hdG_sm 0 B A)) 1,
          pderiv5_add
            (f₁ := fun w => pderiv5 B (fun u => G u A 0) w)
            (f₂ := fun w => pderiv5 A (fun u => G u B 0) w)
            (hdiff_at (hdG_sm B A 0)) (hdiff_at (hdG_sm A B 0)) 1]
      change (1 / 2 : ℝ) * ((pderiv5 1 (pderiv5 B (fun u => G u A 0)) z +
          pderiv5 1 (pderiv5 A (fun u => G u B 0)) z) -
          pderiv5 1 (pderiv5 0 (fun u => G u B A)) z) = _
      have hcomm1 : pderiv5 1 (pderiv5 B (fun u => G u A 0)) z =
          pderiv5 B (pderiv5 1 (fun u => G u A 0)) z :=
        Coordinate.partial_comm basisVec5 hOpenReg (hG_sm A 0) hz 1 B
      have hcomm2 : pderiv5 1 (pderiv5 A (fun u => G u B 0)) z =
          pderiv5 A (pderiv5 1 (fun u => G u B 0)) z :=
        Coordinate.partial_comm basisVec5 hOpenReg (hG_sm B 0) hz 1 A
      have hcomm3 : pderiv5 1 (pderiv5 0 (fun u => G u B A)) z =
          pderiv5 0 (pderiv5 1 (fun u => G u B A)) z :=
        Coordinate.partial_comm basisVec5 hOpenReg (hG_sm B A) hz 1 0
      rw [hcomm1, hcomm2, hcomm3, hp_twist b a, hp_twist a b]
      ring
    have hterm2 : pderiv5 1
        (fun w => (1 / 2 : ℝ) * ((G w)⁻¹ 1 1 * pderiv5 1 (fun u => G u B A) w)) z = 0 := by
      rw [pderiv5_const_mul (1 / 2 : ℝ)
            (f := fun w => (G w)⁻¹ 1 1 * pderiv5 1 (fun u => G u B A) w)
            ((hdiff_at (hinv_sm 1 1)).mul (hdiff_at (hdG_sm 1 B A))) 1,
          pderiv5_mul
            (f₁ := fun w => (G w)⁻¹ 1 1)
            (f₂ := fun w => pderiv5 1 (fun u => G u B A) w)
            (hdiff_at (hinv_sm 1 1)) (hdiff_at (hdG_sm 1 B A)) 1]
      dsimp only [G] at hd_inv11 hi11 ⊢
      rw [hd_inv11, hi11]
      ring
    have hS3_eval : ∀ e : Fin 3, S3 e z =
        pderiv3 b (fun u => S.sectionChartMetric3 g u a e) x +
        pderiv3 a (fun u => S.sectionChartMetric3 g u b e) x -
        pderiv3 e (fun u => S.sectionChartMetric3 g u b a) x := by
      intro e
      have hp_sp : ∀ p q r : Fin 3,
          pderiv5 (spatialIdx5 p) (fun w => G w (spatialIdx5 q) (spatialIdx5 r)) z =
          pderiv3 p (fun u => S.sectionChartMetric3 g u q r) x := fun p q r =>
        pderiv5_spatial_of_horizon_eq_projBelt (hG_sm (spatialIdx5 q) (spatialIdx5 r)) hOpenReg
          (contDiffOn_sectionChartMetric3 D q r)
          (fun w hw hw1 => by
            have hxw : projBelt5_3 w ∈ beltDomain3 := by
              simpa [projBelt5_3, beltDomain3, mkVec3] using hw.1.2
            dsimp only [G]
            rw [collarBeltMetric5_horizon_spatial_eq_y D hw.1 hw1 q r,
                sectionChartMetric3_eq_y D hxw q r]
            simp [projBelt5_3, mkVec3])
          hz hz1 p
      dsimp [S3, A, B]
      rw [hp_sp b a e, hp_sp a b e, hp_sp e b a]
    have hterm3 : pderiv5 1
        (fun w => (1 / 2 : ℝ) * ∑ e : Fin 3, (G w)⁻¹ 1 (spatialIdx5 e) * S3 e w) z =
        ∑ f : Fin 3, horizonTwist3 S g x f * christoffel3 (S.sectionChartMetric3 g) x f b a := by
      have hdc : ∀ e ∈ (Finset.univ : Finset (Fin 3)),
          DifferentiableAt ℝ (fun w => (G w)⁻¹ 1 (spatialIdx5 e) * S3 e w) z :=
        fun e _ => (hdiff_at (hinv_sm 1 (spatialIdx5 e))).mul (hdiff_at (hS3_sm e))
      rw [pderiv5_const_mul (1 / 2 : ℝ) (DifferentiableAt.fun_sum hdc) 1,
          pderiv5_sum Finset.univ hdc 1]
      have heach : ∀ e : Fin 3,
          pderiv5 1 (fun w => (G w)⁻¹ 1 (spatialIdx5 e) * S3 e w) z =
            horizonTwistUpper3 S g x e * S3 e z := fun e => by
        rw [pderiv5_mul (f₁ := fun w => (G w)⁻¹ 1 (spatialIdx5 e)) (f₂ := S3 e)
            (hdiff_at (hinv_sm 1 (spatialIdx5 e))) (hdiff_at (hS3_sm e)) 1]
        dsimp only [G, x] at hd_inv1e hi1c ⊢
        rw [hd_inv1e e, hi1c e, zero_mul, add_zero]
      simp_rw [heach, horizonTwistUpper3, hS3_eval, Finset.sum_mul]
      have hx_mem : x ∈ beltDomain3 := by
        simpa [x, projBelt5_3, beltDomain3, mkVec3] using hz.1.2
      have hγ_inv_symm : (S.sectionChartMetric3 g x)⁻¹.IsSymm :=
        (sectionChartMetric3_isSymm D hx_mem).inv
      have hsym_ef : ∀ e f : Fin 3,
          (S.sectionChartMetric3 g x)⁻¹ e f = (S.sectionChartMetric3 g x)⁻¹ f e :=
        fun e f => by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hγ_inv_symm f) e
      unfold christoffel3 Coordinate.christoffel
      simp_rw [Fin.sum_univ_three]
      rw [hsym_ef 0 1, hsym_ef 0 2, hsym_ef 1 2,
          hsym_ef 1 0, hsym_ef 2 0, hsym_ef 2 1]
      ring
    let F1 : Vec5 → ℝ := fun w =>
      (1 / 2 : ℝ) * (pderiv5 B (fun u => G u A 0) w + pderiv5 A (fun u => G u B 0) w -
        pderiv5 0 (fun u => G u B A) w)
    let F2 : Vec5 → ℝ := fun w =>
      (1 / 2 : ℝ) * ((G w)⁻¹ 1 1 * pderiv5 1 (fun u => G u B A) w)
    let F3 : Vec5 → ℝ := fun w =>
      (1 / 2 : ℝ) * ∑ e : Fin 3, (G w)⁻¹ 1 (spatialIdx5 e) * S3 e w
    have hdF1 : DifferentiableAt ℝ F1 z :=
      hdiff_at (contDiffOn_const.mul (((hdG_sm B A 0).add (hdG_sm A B 0)).sub (hdG_sm 0 B A)))
    have hdF2 : DifferentiableAt ℝ F2 z :=
      hdiff_at (contDiffOn_const.mul ((hinv_sm 1 1).mul (hdG_sm 1 B A)))
    have hdF3 : DifferentiableAt ℝ F3 z :=
      hdiff_at (contDiffOn_const.mul (ContDiffOn.sum fun e _ =>
        (hinv_sm 1 (spatialIdx5 e)).mul (hS3_sm e)))
    rw [pderiv5_congr_nhds hev_Γ 1]
    change pderiv5 1 (fun w => (F1 w - F2 w) + F3 w) z = _
    rw [pderiv5_add (f₁ := fun w => F1 w - F2 w) (f₂ := F3) (hdF1.sub hdF2) hdF3 1,
        pderiv5_sub (f₁ := F1) (f₂ := F2) hdF1 hdF2 1,
        hterm1, hterm2, hterm3]
    ring
  -- 3. `σ = E ∈ {2, 3, 4}` derivative terms match 3D `∂_e Γ^{(3)e}_{ba} - ∂_b Γ^{(3)e}_{ea}`:
  have hd_sp_Γ : ∀ f e c d : Fin 3,
      pderiv5 (spatialIdx5 f)
        (fun w => christoffel5 G w (spatialIdx5 e) (spatialIdx5 c) (spatialIdx5 d)) z =
      pderiv3 f (fun u => christoffel3 (S.sectionChartMetric3 g) u e c d) x :=
    fun f e c d =>
      pderiv5_spatial_of_horizon_eq_projBelt (hΓ_sm (spatialIdx5 e) (spatialIdx5 c) (spatialIdx5 d))
        hOpenReg (contDiffOn_christoffel3_section D e c d)
        (fun w hw hw1 => christoffel5_horizon_spatial_eq_christoffel3 D hw hw1 e c d)
        hz hz1 f
  -- 4. Assemble `ricci5 G z A B`:
  have hc0_01 : christoffel5 G z 0 0 1 = 0 := by
    rw [christoffel5_collarBeltMetric5_zero D hz 0 1,
        (pderiv5_collarBeltMetric5_one_eq_zero D hz.1 1 0).2, mul_zero]
  have hc0_1c : ∀ c : Fin 3, christoffel5 G z 0 1 (spatialIdx5 c) = 0 := fun c => by
    rw [christoffel5_collarBeltMetric5_zero D hz 1 (spatialIdx5 c),
        (pderiv5_collarBeltMetric5_one_eq_zero D hz.1 1 (spatialIdx5 c)).1, mul_zero]
  have hc0_c1 : ∀ c : Fin 3, christoffel5 G z 0 (spatialIdx5 c) 1 = 0 := fun c => by
    rw [hΓ_symm z hz 0 (spatialIdx5 c) 1, hc0_1c c]
  have hc0_0c : ∀ c : Fin 3,
      christoffel5 G z 0 0 (spatialIdx5 c) = (1 / 2 : ℝ) * horizonTwist3 S g x c := fun c => by
    rw [christoffel5_collarBeltMetric5_zero D hz 0 (spatialIdx5 c),
        pderiv5_one_collarBeltMetric5_zero_spatial_eq_y D hz.1 hz1 c]
    simp [horizonTwist3, x, projBelt5_3, mkVec3]
  have hc0_c0 : ∀ c : Fin 3,
      christoffel5 G z 0 (spatialIdx5 c) 0 = (1 / 2 : ℝ) * horizonTwist3 S g x c := fun c => by
    rw [hΓ_symm z hz 0 (spatialIdx5 c) 0, hc0_0c c]
  have hc1_1c : ∀ c : Fin 3,
      christoffel5 G z 1 1 (spatialIdx5 c) = -(1 / 2 : ℝ) * horizonTwist3 S g x c := fun c => by
    rw [hΓ_symm z hz 1 1 (spatialIdx5 c), hc1c1 c,
        pderiv5_one_collarBeltMetric5_spatial_zero_eq D hz.1 hz1 c]
    ring
  have hc1_c1 : ∀ c : Fin 3,
      christoffel5 G z 1 (spatialIdx5 c) 1 = -(1 / 2 : ℝ) * horizonTwist3 S g x c := fun c => by
    rw [hΓ_symm z hz 1 (spatialIdx5 c) 1, hc1_1c c]
  have hc1_0c : ∀ c : Fin 3, christoffel5 G z 1 0 (spatialIdx5 c) = 0 := fun c => by
    rw [hΓ_symm z hz 1 0 (spatialIdx5 c), hc1c0 c]
  have hcc_0d : ∀ c d : Fin 3, christoffel5 G z (spatialIdx5 c) 0 (spatialIdx5 d) = 0 :=
    fun c d => by rw [hΓ_symm z hz (spatialIdx5 c) 0 (spatialIdx5 d), hccd0 c d]
  have hc1_11 : christoffel5 G z 1 1 1 = 0 := christoffel5_collarBeltMetric5_one_one D hz 1
  have hx_mem : x ∈ beltDomain3 := by simpa [x, projBelt5_3, beltDomain3, mkVec3] using hz.1.2
  have hΓ3_symm : ∀ e c d : Fin 3,
      christoffel3 (S.sectionChartMetric3 g) x e c d =
        christoffel3 (S.sectionChartMetric3 g) x e d c :=
    fun e c d => Coordinate.christoffel_symm basisVec3 isOpen_beltDomain3
      (fun u hu => sectionChartMetric3_isSymm D hu) hx_mem e c d
  unfold ricci5 Coordinate.ricci riemann5 Coordinate.riemann
  rw [Fin.sum_univ_five]
  simp only [show (2 : Fin 5) = spatialIdx5 0 from rfl,
    show (3 : Fin 5) = spatialIdx5 1 from rfl,
    show (4 : Fin 5) = spatialIdx5 2 from rfl]
  rw [hd_0_BA, hd_B_00A, hd_1_1BA, hd_B_11A]
  simp_rw [Fin.sum_univ_five]
  simp only [show (2 : Fin 5) = spatialIdx5 0 from rfl,
    show (3 : Fin 5) = spatialIdx5 1 from rfl,
    show (4 : Fin 5) = spatialIdx5 2 from rfl]
  dsimp only [G, A, B, x] at *
  rw [hd_sp_Γ 0 0 b a, hd_sp_Γ b 0 0 a,
      hd_sp_Γ 1 1 b a, hd_sp_Γ b 1 1 a,
      hd_sp_Γ 2 2 b a, hd_sp_Γ b 2 2 a]
  simp only [hc000, hc0_01, hc0_0c, hc0_c0, hc0_1c, hc0_c1,
    hc110, hc1_11, hc1_1c, hc1_c1, hc1c0, hc1_0c, hc1cd,
    hccd0, hcc_0d, christoffel5_horizon_spatial_eq_christoffel3 D hz hz1]
  unfold collingHorizonTensor3 ricci3 Coordinate.ricci riemann3 Coordinate.riemann covDerivCovec3
  simp_rw [Fin.sum_univ_three]
  rw [hΓ3_symm 0 b a, hΓ3_symm 1 b a, hΓ3_symm 2 b a]
  ring

/-- `collingHorizonTensor3 S g x a b` depends ONLY on `y = x 0` across `beltDomain3`. -/
lemma collingHorizonTensor3_eq_y
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x ∈ beltDomain3) (a b : Fin 3) :
    collingHorizonTensor3 S g x a b =
      collingHorizonTensor3 S g (mkVec3 (x 0) 0 0) a b := by
  have htr : ∀ {u : Vec3}, u ∈ beltDomain3 → ∀ (f3 : Vec3 → ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) f3 beltDomain3 →
      (∀ v ∈ beltDomain3, f3 v = f3 (mkVec3 (v 0) 0 0)) →
      ∀ c : Fin 3, pderiv3 c f3 u = pderiv3 c f3 (mkVec3 (u 0) 0 0) := by
    intro u hu f3 hf3 hconst_y c
    let u₀ := mkVec3 (u 0) 0 0
    have hu₀ : u₀ ∈ beltDomain3 := by simpa [u₀, beltDomain3, mkVec3] using hu
    have hd_u := hasDerivAt_along_basis3 hf3 hu c
    have hd_u0 := hasDerivAt_along_basis3 hf3 hu₀ c
    have hO1 : IsOpen {t : ℝ | u + t • basisVec3 c ∈ beltDomain3} :=
      isOpen_beltDomain3.preimage (continuous_const.add (continuous_id.smul continuous_const))
    have hO2 : IsOpen {t : ℝ | u₀ + t • basisVec3 c ∈ beltDomain3} :=
      isOpen_beltDomain3.preimage (continuous_const.add (continuous_id.smul continuous_const))
    have hu_in : (0 : ℝ) ∈ {t : ℝ | u + t • basisVec3 c ∈ beltDomain3} := by
      change u + (0 : ℝ) • basisVec3 c ∈ beltDomain3; simpa using hu
    have hu0_in : (0 : ℝ) ∈ {t : ℝ | u₀ + t • basisVec3 c ∈ beltDomain3} := by
      change u₀ + (0 : ℝ) • basisVec3 c ∈ beltDomain3; simpa using hu₀
    have hev : (fun t : ℝ => f3 (u + t • basisVec3 c)) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => f3 (u₀ + t • basisVec3 c) := by
      filter_upwards [hO1.mem_nhds hu_in, hO2.mem_nhds hu0_in] with t ht1 ht2
      rw [hconst_y _ ht1, hconst_y _ ht2]
      have h0_eq : (u + t • basisVec3 c) 0 = (u₀ + t • basisVec3 c) 0 := by
        fin_cases c <;> simp [u₀, mkVec3, basisVec3, EuclideanSpace.single]
      rw [h0_eq]
    exact (hd_u.congr_of_eventuallyEq hev.symm).unique hd_u0
  have hΓ_eq_all : ∀ u ∈ beltDomain3, ∀ e c d : Fin 3,
      christoffel3 (S.sectionChartMetric3 g) u e c d =
        christoffel3 (S.sectionChartMetric3 g) (mkVec3 (u 0) 0 0) e c d := by
    intro u hu e c d
    have hγu : S.sectionChartMetric3 g u = S.sectionChartMetric3 g (mkVec3 (u 0) 0 0) := by
      ext p q; exact sectionChartMetric3_eq_y D hu p q
    have hp_u : ∀ p q r : Fin 3,
        pderiv3 p (fun v => S.sectionChartMetric3 g v q r) u =
          pderiv3 p (fun v => S.sectionChartMetric3 g v q r) (mkVec3 (u 0) 0 0) :=
      fun p q r => htr hu _ (contDiffOn_sectionChartMetric3 D q r)
        (fun v hv => sectionChartMetric3_eq_y D hv q r) p
    unfold christoffel3 Coordinate.christoffel
    rw [hγu]
    refine congr_arg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun f _ => ?_)
    rw [hp_u c d f, hp_u d c f, hp_u f c d]
  have hd_Γ : ∀ f e c d : Fin 3,
      pderiv3 f (fun u => christoffel3 (S.sectionChartMetric3 g) u e c d) x =
        pderiv3 f (fun u => christoffel3 (S.sectionChartMetric3 g) u e c d) (mkVec3 (x 0) 0 0) :=
    fun f e c d => htr hx _ (contDiffOn_christoffel3_section D e c d)
      (fun u hu => hΓ_eq_all u hu e c d) f
  have hd_tw : ∀ c d : Fin 3,
      pderiv3 c (fun u => horizonTwist3 S g u d) x =
        pderiv3 c (fun u => horizonTwist3 S g u d) (mkVec3 (x 0) 0 0) :=
    fun c d => htr hx _ (contDiffOn_horizonTwist3 D d)
      (fun u _ => by simp [horizonTwist3, mkVec3]) c
  have htw_eq : ∀ c : Fin 3, horizonTwist3 S g x c = horizonTwist3 S g (mkVec3 (x 0) 0 0) c :=
    fun c => by simp [horizonTwist3, mkVec3]
  have hΓ_x : ∀ e c d : Fin 3,
      christoffel3 (S.sectionChartMetric3 g) x e c d =
        christoffel3 (S.sectionChartMetric3 g) (mkVec3 (x 0) 0 0) e c d :=
    fun e c d => hΓ_eq_all x hx e c d
  unfold collingHorizonTensor3 ricci3 Coordinate.ricci riemann3 Coordinate.riemann covDerivCovec3
  simp only [hd_Γ, hΓ_x, hd_tw, htw_eq]

/-- **Simultaneous Base Order-1 `IsUFlatUpTo` Closure & 3D Dunajski–Lucietti–Colling Equation**:
without any Diophantine hypothesis on `(Ω₁, Ω₂)`, bounded affinity along `u` applied to
`Ric_{AB}|_{r=0} = 0` simultaneously proves:
1. `collingHorizonTensor3 S g x a b = 0` on `beltDomain3`, and
2. `IsUFlatUpTo (collarBeltRegSet5 S g) 1 (fun w => collarBeltMetric5 S g w μ ν)` for all
   `μ, ν : Fin 5`. -/
theorem collingHorizonTensor3_eq_zero_and_base_uFlat1
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂) :
    (∀ x ∈ beltDomain3, ∀ a b : Fin 3, collingHorizonTensor3 S g x a b = 0) ∧
    (∀ μ ν : Fin 5, IsUFlatUpTo (collarBeltRegSet5 S g) 1
      (fun w => collarBeltMetric5 S g w μ ν)) := by
  let V := collarBeltRegSet5 S g
  let G := collarBeltMetric5 S g
  have hOpen : IsOpen V := isOpen_collarBeltRegSet5 S D.vacuum.smooth
  have hG_sm : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => G w μ ν) V :=
    fun μ ν => (contDiffOn_collarBeltMetric5 S D.vacuum.smooth μ ν).mono (fun _ h => h.1)
  -- Base order 0 `IsUFlatUpTo` for all `(μ, ν)`:
  have hbase0 : ∀ μ ν : Fin 5, IsUFlatUpTo V 0 (fun w => G w μ ν) := by
    intro μ ν
    refine ⟨hG_sm μ ν,
      isHorFlatUpTo_of_replicate5 hOpen (contDiffOn_pderiv5_of_isOpen hOpen (hG_sm μ ν) 0) ?_⟩
    intro k hk z hz hz1
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    exact pderiv5_zero_collarBeltMetric5_horizon D hz.1 hz1 μ ν
  -- Spatial block `(B, A)` upgrades to `IsUFlatUpTo V 1` via `upgrade_of_pderiv0_pderiv1_flat_belt5`:
  have hspatial1 : ∀ a b : Fin 3,
      IsUFlatUpTo V 1 (fun w => G w (spatialIdx5 b) (spatialIdx5 a)) := by
    intro a b
    let B := spatialIdx5 b
    let A := spatialIdx5 a
    have hmix_hor : ∀ w ∈ V, w 1 = 0 →
        pderiv5 0 (pderiv5 1 (fun u => G u B A)) w =
          collingHorizonTensor3 S g (mkVec3 (w 2) 0 0) a b := by
      intro w hw hw1
      have hric0 := ricci5_collarBeltMetric5_eq_zero D hw A B
      rw [ricci5_collarBeltMetric5_horizon_spatial_spatial D hw hw1 a b] at hric0
      have hxw : projBelt5_3 w ∈ beltDomain3 := by
        simpa [projBelt5_3, beltDomain3, mkVec3] using hw.1.2
      rw [collingHorizonTensor3_eq_y D hxw a b] at hric0
      have hpr0 : (projBelt5_3 w) 0 = w 2 := by simp [projBelt5_3, mkVec3]
      rw [hpr0] at hric0
      dsimp only [G, A, B]
      linarith
    have hmix_sm : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv5 0 (pderiv5 1 (fun u => G u B A))) V :=
      contDiffOn_pderiv5_of_isOpen hOpen
        (contDiffOn_pderiv5_of_isOpen hOpen (hG_sm B A) 1) 0
    have hmix0 : IsUFlatUpTo V 0 (pderiv5 0 (pderiv5 1 (fun u => G u B A))) := by
      refine ⟨hmix_sm,
        isHorFlatUpTo_of_replicate5 hOpen (contDiffOn_pderiv5_of_isOpen hOpen hmix_sm 0) ?_⟩
      intro k hk z hz hz1
      have hk0 : k = 0 := Nat.le_zero.mp hk
      subst hk0
      exact pderiv5_eq_zero_of_horizon_fn_y hOpen hmix_sm
        (φ := fun y => collingHorizonTensor3 S g (mkVec3 y 0 0) a b)
        hmix_hor hz hz1 (by decide) (by decide)
    exact upgrade_of_pderiv0_pderiv1_flat_belt5 D
      (fun w hw s => congr_fun (congr_fun (collarBeltMetric5_helixShift5 D s hw.1) B) A)
      (fun w hw => congr_fun (congr_fun (collarBeltMetric5_periodShift1 S g hw.1) B) A)
      (fun w hw => congr_fun (congr_fun (collarBeltMetric5_periodShift2 S g hw.1) B) A)
      (hbase0 B A) hmix0
  -- Deduce `collingHorizonTensor3 S g x a b = 0` on `beltDomain3`:
  have hcolling0 : ∀ x ∈ beltDomain3, ∀ a b : Fin 3, collingHorizonTensor3 S g x a b = 0 := by
    intro x hx a b
    obtain ⟨hw_reg, hw1⟩ := embedBelt3_5_mem_collarBeltRegSet5 D hx
    have hric0 := ricci5_collarBeltMetric5_eq_zero D hw_reg (spatialIdx5 a) (spatialIdx5 b)
    rw [ricci5_collarBeltMetric5_horizon_spatial_spatial D hw_reg hw1 a b,
        projBelt5_3_embedBelt3_5] at hric0
    have hmix_zero : pderiv5 0 (pderiv5 1
        (fun w => collarBeltMetric5 S g w (spatialIdx5 b) (spatialIdx5 a)))
        (embedBelt3_5CLM x) = 0 := by
      rw [pderiv5_comm hOpen (hG_sm (spatialIdx5 b) (spatialIdx5 a)) hw_reg 0 1]
      exact (hspatial1 a b).2.2 [1] (by simp) (embedBelt3_5CLM x) hw_reg hw1
    linarith
  -- Order-1 `IsUFlatUpTo` for `(0, 0)`, `(0, A)`, `(A, 0)`, and `(1, ·)` / `(·, 1)`:
  have h00_1 : IsUFlatUpTo V 1 (fun w => G w 0 0) := by
    refine ⟨hG_sm 0 0,
      isHorFlatUpTo_of_replicate5 hOpen (contDiffOn_pderiv5_of_isOpen hOpen (hG_sm 0 0) 0) ?_⟩
    intro k hk z hz hz1
    interval_cases k
    · exact pderiv5_zero_collarBeltMetric5_horizon D hz.1 hz1 0 0
    · change pderiv5 1 (pderiv5 0 (fun w => G w 0 0)) z = 0
      rw [pderiv5_comm hOpen (hG_sm 0 0) hz 1 0]
      exact pderiv5_eq_zero_of_horizon_const hOpen
        (contDiffOn_pderiv5_of_isOpen hOpen (hG_sm 0 0) 1)
        (fun w hw hw1 => pderiv5_one_collarBeltMetric5_zero_zero_eq_zero D hw.1 hw1)
        hz hz1 (by decide)
  have h0A_1 : ∀ a : Fin 3, IsUFlatUpTo V 1 (fun w => G w 0 (spatialIdx5 a)) := by
    intro a
    let A := spatialIdx5 a
    refine ⟨hG_sm 0 A,
      isHorFlatUpTo_of_replicate5 hOpen (contDiffOn_pderiv5_of_isOpen hOpen (hG_sm 0 A) 0) ?_⟩
    intro k hk z hz hz1
    interval_cases k
    · exact pderiv5_zero_collarBeltMetric5_horizon D hz.1 hz1 0 A
    · change pderiv5 1 (pderiv5 0 (fun w => G w 0 A)) z = 0
      rw [pderiv5_comm hOpen (hG_sm 0 A) hz 1 0]
      exact pderiv5_eq_zero_of_horizon_fn_y hOpen
        (contDiffOn_pderiv5_of_isOpen hOpen (hG_sm 0 A) 1)
        (φ := fun y => beltTwist1Jet S g y a)
        (fun w hw hw1 => pderiv5_one_collarBeltMetric5_zero_spatial_eq_y D hw.1 hw1 a)
        hz hz1 (by decide) (by decide)
  have hA0_1 : ∀ a : Fin 3, IsUFlatUpTo V 1 (fun w => G w (spatialIdx5 a) 0) := by
    intro a
    refine (h0A_1 a).congr_on hOpen fun w hw => ?_
    have hsym := collarBeltMetric5_isSymm S
      (fun u hu => (D.vacuum.lorentzian u hu).isSymm) hw.1
    exact congr_fun (congr_fun hsym (spatialIdx5 a)) 0
  have hone_row : ∀ ν : Fin 5, IsUFlatUpTo V 1 (fun w => G w 1 ν) := by
    intro ν
    fin_cases ν
    · exact (isUFlatUpTo_const hOpen 1 1).congr_on hOpen fun w hw =>
        (collarBeltMetric5_one_entries D hw.1).1.symm
    · exact (isUFlatUpTo_const hOpen 1 0).congr_on hOpen fun w hw =>
        (collarBeltMetric5_one_entries D hw.1).2.2.1.symm
    · exact (isUFlatUpTo_const hOpen 1 0).congr_on hOpen fun w hw =>
        ((collarBeltMetric5_one_entries D hw.1).2.2.2.1 0).symm
    · exact (isUFlatUpTo_const hOpen 1 0).congr_on hOpen fun w hw =>
        ((collarBeltMetric5_one_entries D hw.1).2.2.2.1 1).symm
    · exact (isUFlatUpTo_const hOpen 1 0).congr_on hOpen fun w hw =>
        ((collarBeltMetric5_one_entries D hw.1).2.2.2.1 2).symm
  have hone_col : ∀ μ : Fin 5, IsUFlatUpTo V 1 (fun w => G w μ 1) := by
    intro μ
    refine (hone_row μ).congr_on hOpen fun w hw => ?_
    have hsym := collarBeltMetric5_isSymm S
      (fun u hu => (D.vacuum.lorentzian u hu).isSymm) hw.1
    exact congr_fun (congr_fun hsym μ) 1
  refine ⟨hcolling0, fun μ ν => ?_⟩
  fin_cases μ
  · fin_cases ν
    · exact h00_1
    · exact hone_col 0
    · exact h0A_1 0
    · exact h0A_1 1
    · exact h0A_1 2
  · exact hone_row ν
  · fin_cases ν
    · exact hA0_1 0
    · exact hone_col 2
    · exact hspatial1 0 0
    · exact hspatial1 1 0
    · exact hspatial1 2 0
  · fin_cases ν
    · exact hA0_1 1
    · exact hone_col 3
    · exact hspatial1 0 1
    · exact hspatial1 1 1
    · exact hspatial1 2 1
  · fin_cases ν
    · exact hA0_1 2
    · exact hone_col 4
    · exact hspatial1 0 2
    · exact hspatial1 1 2
    · exact hspatial1 2 2

/-- **Exact Horizon Evaluation of `Ric_{0, 1}|_{r=0}` & Radial 2-Jet `∂_1² G_{00}|_{r=0}`**:
using `Ric_{0, 1} = 0` and `∂_0 ∂_1 G_{CD}|_{r=0} = 0` (from `collingHorizonTensor3_eq_zero_and_base_uFlat1`),
`∂_1² G_{00}(z) = div_{γ₃}(b^♯)(x) + |b|_{γ₃}²(x)` at every horizon belt point `z` (`z 1 = 0`). -/
theorem pderiv5_one_sq_collarBeltMetric5_zero_zero_horizon
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂)
    {z : Vec5} (hz : z ∈ collarBeltRegSet5 S g) (hz1 : z 1 = 0) :
    pderiv5 1 (pderiv5 1 (fun w => collarBeltMetric5 S g w 0 0)) z =
      divVec3 (S.sectionChartMetric3 g) (horizonTwistUpper3 S g) (projBelt5_3 z) +
      ∑ c : Fin 3, horizonTwist3 S g (projBelt5_3 z) c *
        horizonTwistUpper3 S g (projBelt5_3 z) c := by
  let G := collarBeltMetric5 S g
  let x := projBelt5_3 z
  have hOpenReg : IsOpen (collarBeltRegSet5 S g) := isOpen_collarBeltRegSet5 S D.vacuum.smooth
  have hG_sm : ∀ μ ν : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => G w μ ν) (collarBeltRegSet5 S g) :=
    fun μ ν => (contDiffOn_collarBeltMetric5 S D.vacuum.smooth μ ν).mono (fun _ h => h.1)
  have hdG_sm : ∀ α μ ν : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (pderiv5 α (fun w => G w μ ν)) (collarBeltRegSet5 S g) :=
    fun α μ ν => contDiffOn_pderiv5_of_isOpen hOpenReg (hG_sm μ ν) α
  have hinv_sm : ∀ μ ν : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => (G w)⁻¹ μ ν) (collarBeltRegSet5 S g) :=
    fun μ ν => Coordinate.smooth_inv hG_sm (fun _ hw => hw.2) μ ν
  have hΓ_sm : ∀ σ μ ν : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => christoffel5 G w σ μ ν) (collarBeltRegSet5 S g) :=
    fun σ μ ν => Coordinate.smooth_christoffel basisVec5 hOpenReg hG_sm (fun _ hw => hw.2) σ μ ν
  have hG_symm : ∀ w ∈ collarBeltRegSet5 S g, (G w).IsSymm :=
    fun w hw => collarBeltMetric5_isSymm S (fun u hu => (D.vacuum.lorentzian u hu).isSymm) hw.1
  have hΓ_symm : ∀ w ∈ collarBeltRegSet5 S g, ∀ σ μ ν : Fin 5,
      christoffel5 G w σ μ ν = christoffel5 G w σ ν μ :=
    fun w hw σ μ ν => Coordinate.christoffel_symm basisVec5 hOpenReg hG_symm hw σ μ ν
  have hdiff_at : ∀ {F : Vec5 → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) F (collarBeltRegSet5 S g) →
      DifferentiableAt ℝ F z :=
    fun hF => (hF.contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp)
  have hx_mem : x ∈ beltDomain3 := by simpa [x, projBelt5_3, beltDomain3, mkVec3] using hz.1.2
  obtain ⟨_, hbase1⟩ := collingHorizonTensor3_eq_zero_and_base_uFlat1 D
  obtain ⟨_, _, _, hic1, _⟩ := collarBeltMetric5_inv_horizon_entries D hz hz1
  obtain ⟨_, hc110_raw, _, hc1c1, _, _, hccd0, _⟩ :=
    christoffel5_collarBeltMetric5_horizon_eval D hz hz1
  obtain ⟨_, _, hd_invc1⟩ := pderiv5_one_inv_one_row_col_horizon D hz hz1
  have hp1_00 : pderiv5 1 (fun w => G w 0 0) z = 0 :=
    pderiv5_one_collarBeltMetric5_zero_zero_eq_zero D hz.1 hz1
  have hc110 : christoffel5 G z 1 1 0 = 0 := by rw [hc110_raw, hp1_00, mul_zero]
  have hc000 : christoffel5 G z 0 0 0 = 0 := by
    rw [christoffel5_collarBeltMetric5_zero D hz 0 0, hp1_00, mul_zero]
  -- Evaluate `Γ^C_{1 0}(w)` on `{w 1 = 0}`:
  have hΓ_c10_hor : ∀ w ∈ collarBeltRegSet5 S g, w 1 = 0 → ∀ c : Fin 3,
      christoffel5 G w (spatialIdx5 c) 1 0 =
        -(1 / 2 : ℝ) * horizonTwistUpper3 S g (projBelt5_3 w) c := by
    intro w hw hw1 c
    obtain ⟨_, _, _, hwc1, hwc0⟩ := collarBeltMetric5_inv_horizon_entries D hw hw1
    unfold christoffel5 Coordinate.christoffel
    rw [Fin.sum_univ_five, hwc0 c, hwc1 c, zero_mul, zero_mul, zero_add, zero_add]
    have hp01 : ∀ d : Fin 3,
        pderiv5 0 (fun u => collarBeltMetric5 S g u 1 (spatialIdx5 d)) w = 0 :=
      fun d => (pderiv5_collarBeltMetric5_one_eq_zero D hw.1 0 (spatialIdx5 d)).1
    have hpD10 : ∀ d : Fin 3,
        pderiv5 (spatialIdx5 d) (fun u => collarBeltMetric5 S g u 1 0) w = 0 :=
      fun d => (pderiv5_collarBeltMetric5_one_eq_zero D hw.1 (spatialIdx5 d) 0).1
    have hp10d : ∀ d : Fin 3,
        pderiv5 1 (fun u => collarBeltMetric5 S g u 0 (spatialIdx5 d)) w =
          - horizonTwist3 S g (projBelt5_3 w) d := by
      intro d
      rw [pderiv5_one_collarBeltMetric5_zero_spatial_eq_y D hw.1 hw1 d]
      simp [horizonTwist3, projBelt5_3, mkVec3]
    have hi : ∀ d : Fin 3,
        (collarBeltMetric5 S g w)⁻¹ (spatialIdx5 c) (spatialIdx5 d) =
          (S.sectionChartMetric3 g (projBelt5_3 w))⁻¹ c d :=
      fun d => collarBeltMetric5_horizon_inv_spatial_eq D hw hw1 c d
    simp only [show (2 : Fin 5) = spatialIdx5 0 from rfl,
      show (3 : Fin 5) = spatialIdx5 1 from rfl,
      show (4 : Fin 5) = spatialIdx5 2 from rfl]
    dsimp only [G]
    rw [hi 0, hi 1, hi 2, hp10d 0, hp10d 1, hp10d 2,
        hp01 0, hp01 1, hp01 2, hpD10 0, hpD10 1, hpD10 2]
    unfold horizonTwistUpper3
    rw [Fin.sum_univ_three]; ring
  have htwUp_sm : ∀ c : Fin 3,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun u => horizonTwistUpper3 S g u c) beltDomain3 := by
    intro c
    unfold horizonTwistUpper3
    refine ContDiffOn.sum fun d _ => ?_
    have hi_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => (S.sectionChartMetric3 g u)⁻¹ c d) beltDomain3 :=
      Coordinate.smooth_inv (fun p q => contDiffOn_sectionChartMetric3 D p q)
        (fun _ hu => sectionChartMetric3_det_ne_zero D hu) c d
    exact hi_sm.mul (contDiffOn_horizonTwist3 D d)
  -- 1. `∂_C Γ^C_{1 0}(z) = -(1/2) ∂_c b^c(x)`:
  have hd_C_c10 : ∀ c : Fin 3,
      pderiv5 (spatialIdx5 c) (fun w => christoffel5 G w (spatialIdx5 c) 1 0) z =
        -(1 / 2 : ℝ) * pderiv3 c (fun u => horizonTwistUpper3 S g u c) x := by
    intro c
    have h1 := pderiv5_spatial_of_horizon_eq_projBelt
      (hΓ_sm (spatialIdx5 c) 1 0) hOpenReg (contDiffOn_const.mul (htwUp_sm c))
      (fun w hw hw1 => hΓ_c10_hor w hw hw1 c) hz hz1 c
    have hd_u : DifferentiableAt ℝ (fun u => horizonTwistUpper3 S g u c) x :=
      ((htwUp_sm c).contDiffAt (isOpen_beltDomain3.mem_nhds hx_mem)).differentiableAt (by simp)
    have h3 : pderiv3 c (fun u => (-(1 / 2 : ℝ)) * horizonTwistUpper3 S g u c) x =
        -(1 / 2 : ℝ) * pderiv3 c (fun u => horizonTwistUpper3 S g u c) x := by
      unfold pderiv3 Coordinate.partialAlong
      rw [(hd_u.hasFDerivAt.const_mul (-(1 / 2 : ℝ))).fderiv]; simp
    exact h1.trans h3
  -- 2. `∂_0 Γ^0_{1 0}(z) = 0` and `∂_1 Γ^0_{0 0}(z) = -(1/2) ∂_1² G_{00}(z)`:
  have hd_0_010 : pderiv5 0 (fun w => christoffel5 G w 0 1 0) z = 0 := by
    have hev : (fun w => christoffel5 G w 0 1 0) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [hOpenReg.mem_nhds hz] with w hw
      rw [christoffel5_collarBeltMetric5_zero D hw 1 0,
          (pderiv5_collarBeltMetric5_one_eq_zero D hw.1 1 0).1, mul_zero]
    rw [pderiv5_congr_nhds hev 0, pderiv5_const]
  have hd_1_000 : pderiv5 1 (fun w => christoffel5 G w 0 0 0) z =
      -(1 / 2 : ℝ) * pderiv5 1 (pderiv5 1 (fun w => G w 0 0)) z := by
    have hev : (fun w => christoffel5 G w 0 0 0) =ᶠ[𝓝 z]
        fun w => (-(1 / 2 : ℝ)) * pderiv5 1 (fun u => G u 0 0) w := by
      filter_upwards [hOpenReg.mem_nhds hz] with w hw using
        christoffel5_collarBeltMetric5_zero D hw 0 0
    rw [pderiv5_congr_nhds hev 1,
        pderiv5_const_mul (-(1 / 2 : ℝ)) (hdiff_at (hdG_sm 1 0 0)) 1]
  -- 3. `∑ c : Fin 3, ∂_1 Γ^C_{C 0}(z) = (1/2) ∑ c, b_c b^c`:
  have hp_twist : ∀ c d : Fin 3,
      pderiv5 (spatialIdx5 c) (pderiv5 1 (fun w => G w 0 (spatialIdx5 d))) z =
        - pderiv3 c (fun u => horizonTwist3 S g u d) x := by
    intro c d
    have h1 := pderiv5_spatial_of_horizon_eq_projBelt (hdG_sm 1 0 (spatialIdx5 d)) hOpenReg
      (contDiffOn_horizonTwist3 D d).neg
      (fun w hw hw1 => by
        dsimp only [G]
        rw [pderiv5_one_collarBeltMetric5_zero_spatial_eq_y D hw.1 hw1 d]
        simp [horizonTwist3, projBelt5_3, mkVec3])
      hz hz1 c
    have hd_tw : DifferentiableAt ℝ (fun u => horizonTwist3 S g u d) x :=
      ((contDiffOn_horizonTwist3 D d).contDiffAt (isOpen_beltDomain3.mem_nhds hx_mem)).differentiableAt
        (by simp)
    have h3 : pderiv3 c (fun u => - horizonTwist3 S g u d) x =
        - pderiv3 c (fun u => horizonTwist3 S g u d) x := by
      have hfn : (fun u => - horizonTwist3 S g u d) = fun u => (-1 : ℝ) * horizonTwist3 S g u d := by
        ext u; ring
      rw [hfn]; unfold pderiv3 Coordinate.partialAlong
      rw [(hd_tw.hasFDerivAt.const_mul (-1)).fderiv]; simp
    exact h1.trans h3
  have hd_1_cc0 : ∀ c : Fin 3,
      pderiv5 1 (fun w => christoffel5 G w (spatialIdx5 c) (spatialIdx5 c) 0) z =
        (1 / 2 : ℝ) * (horizonTwist3 S g x c * horizonTwistUpper3 S g x c) +
        (1 / 2 : ℝ) * ∑ d : Fin 3, (S.sectionChartMetric3 g x)⁻¹ c d *
          (- pderiv3 c (fun u => horizonTwist3 S g u d) x +
            pderiv3 d (fun u => horizonTwist3 S g u c) x) := by
    intro c
    let C := spatialIdx5 c
    let T3 : Fin 3 → Vec5 → ℝ := fun d w =>
      pderiv5 C (fun u => G u 0 (spatialIdx5 d)) w +
      pderiv5 0 (fun u => G u C (spatialIdx5 d)) w -
      pderiv5 (spatialIdx5 d) (fun u => G u C 0) w
    have hT3_sm : ∀ d : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (T3 d) (collarBeltRegSet5 S g) :=
      fun d => ((hdG_sm C 0 (spatialIdx5 d)).add (hdG_sm 0 C (spatialIdx5 d))).sub
        (hdG_sm (spatialIdx5 d) C 0)
    have hT3_zero : ∀ d : Fin 3, T3 d z = 0 := by
      intro d
      dsimp [T3, C, G]
      rw [(pderiv5_tangential_collarBeltMetric5_zero_row_col D hz.1 hz1
            (by fin_cases c <;> decide) (spatialIdx5 d)).1,
          pderiv5_zero_collarBeltMetric5_horizon D hz.1 hz1 (spatialIdx5 c) (spatialIdx5 d),
          (pderiv5_tangential_collarBeltMetric5_zero_row_col D hz.1 hz1
            (by fin_cases d <;> decide) (spatialIdx5 c)).2]
      ring
    have hev_Γ : (fun w => christoffel5 G w C C 0) =ᶠ[𝓝 z]
        fun w => (-(1 / 2 : ℝ)) * ((G w)⁻¹ C 1 * pderiv5 1 (fun u => G u C 0) w) +
          (1 / 2 : ℝ) * ∑ d : Fin 3, (G w)⁻¹ C (spatialIdx5 d) * T3 d w := by
      filter_upwards [hOpenReg.mem_nhds hz] with w hw
      have hiC0 : (G w)⁻¹ C 0 = 0 := by
        dsimp only [G, C]; rw [collarBeltMetric5_inv_eq D hw]
        fin_cases c <;> simp [gncBlockInvMat5, spatialIdx5]
      have hpC01 : pderiv5 C (fun u => G u 0 1) w = 0 :=
        (pderiv5_collarBeltMetric5_one_eq_zero D hw.1 C 0).2
      have hp0C1 : pderiv5 0 (fun u => G u C 1) w = 0 :=
        (pderiv5_collarBeltMetric5_one_eq_zero D hw.1 0 C).2
      unfold christoffel5 Coordinate.christoffel
      rw [Fin.sum_univ_five, Fin.sum_univ_three, hiC0]
      change (1 / 2 : ℝ) * (0 * _ + (G w)⁻¹ C 1 *
          (pderiv5 C (fun u => G u 0 1) w + pderiv5 0 (fun u => G u C 1) w -
            pderiv5 1 (fun u => G u C 0) w) +
        (G w)⁻¹ C 2 * _ + (G w)⁻¹ C 3 * _ + (G w)⁻¹ C 4 * _) = _
      rw [hpC01, hp0C1]
      dsimp [T3, spatialIdx5]; ring
    let P1 : Vec5 → ℝ := fun w => (-(1 / 2 : ℝ)) * ((G w)⁻¹ C 1 * pderiv5 1 (fun u => G u C 0) w)
    let P2 : Vec5 → ℝ := fun w => (1 / 2 : ℝ) * ∑ d : Fin 3, (G w)⁻¹ C (spatialIdx5 d) * T3 d w
    have hdP1 : DifferentiableAt ℝ P1 z :=
      hdiff_at (contDiffOn_const.mul ((hinv_sm C 1).mul (hdG_sm 1 C 0)))
    have hdP2 : DifferentiableAt ℝ P2 z :=
      hdiff_at (contDiffOn_const.mul (ContDiffOn.sum fun d _ =>
        (hinv_sm C (spatialIdx5 d)).mul (hT3_sm d)))
    have hP1 : pderiv5 1 P1 z =
        (1 / 2 : ℝ) * (horizonTwist3 S g x c * horizonTwistUpper3 S g x c) := by
      dsimp only [P1]
      rw [pderiv5_const_mul (-(1 / 2 : ℝ))
            (f := fun w => (G w)⁻¹ C 1 * pderiv5 1 (fun u => G u C 0) w)
            ((hdiff_at (hinv_sm C 1)).mul (hdiff_at (hdG_sm 1 C 0))) 1,
          pderiv5_mul (f₁ := fun w => (G w)⁻¹ C 1) (f₂ := fun w => pderiv5 1 (fun u => G u C 0) w)
            (hdiff_at (hinv_sm C 1)) (hdiff_at (hdG_sm 1 C 0)) 1]
      dsimp only [G, C, x] at hd_invc1 hic1 ⊢
      rw [hd_invc1 c, hic1 c, pderiv5_one_collarBeltMetric5_spatial_zero_eq D hz.1 hz1 c]
      ring
    have hp1_T3 : ∀ d : Fin 3,
        pderiv5 1 (T3 d) z =
          - pderiv3 c (fun u => horizonTwist3 S g u d) x +
            pderiv3 d (fun u => horizonTwist3 S g u c) x := by
      intro d
      let Dd := spatialIdx5 d
      dsimp only [T3]
      rw [pderiv5_sub
            (f₁ := fun w => pderiv5 C (fun u => G u 0 Dd) w + pderiv5 0 (fun u => G u C Dd) w)
            (f₂ := fun w => pderiv5 Dd (fun u => G u C 0) w)
            ((hdiff_at (hdG_sm C 0 Dd)).add (hdiff_at (hdG_sm 0 C Dd)))
            (hdiff_at (hdG_sm Dd C 0)) 1,
          pderiv5_add
            (f₁ := fun w => pderiv5 C (fun u => G u 0 Dd) w)
            (f₂ := fun w => pderiv5 0 (fun u => G u C Dd) w)
            (hdiff_at (hdG_sm C 0 Dd)) (hdiff_at (hdG_sm 0 C Dd)) 1]
      have hc1 : pderiv5 1 (pderiv5 C (fun u => G u 0 Dd)) z =
          pderiv5 C (pderiv5 1 (fun u => G u 0 Dd)) z :=
        Coordinate.partial_comm basisVec5 hOpenReg (hG_sm 0 Dd) hz 1 C
      have hc2 : pderiv5 1 (pderiv5 0 (fun u => G u C Dd)) z = 0 :=
        (hbase1 C Dd).2.2 [1] (by simp) z hz hz1
      have hc3 : pderiv5 1 (pderiv5 Dd (fun u => G u C 0)) z =
          pderiv5 Dd (pderiv5 1 (fun u => G u 0 C)) z := by
        rw [pderiv5_comm hOpenReg (hG_sm C 0) hz 1 Dd]
        refine pderiv5_congr_nhds ?_ Dd
        filter_upwards [hOpenReg.mem_nhds hz] with w hw
        refine pderiv5_congr_nhds ?_ 1
        filter_upwards [hOpenReg.mem_nhds hw] with u hu
        exact congr_fun (congr_fun (hG_symm u hu) 0) C
      change (pderiv5 1 (pderiv5 C (fun u => G u 0 Dd)) z +
          pderiv5 1 (pderiv5 0 (fun u => G u C Dd)) z) -
          pderiv5 1 (pderiv5 Dd (fun u => G u C 0)) z = _
      rw [hc1, hc2, hc3, hp_twist c d, hp_twist d c]
      ring
    have hP2 : pderiv5 1 P2 z =
        (1 / 2 : ℝ) * ∑ d : Fin 3, (S.sectionChartMetric3 g x)⁻¹ c d *
          (- pderiv3 c (fun u => horizonTwist3 S g u d) x +
            pderiv3 d (fun u => horizonTwist3 S g u c) x) := by
      dsimp only [P2]
      have hdd : ∀ d ∈ (Finset.univ : Finset (Fin 3)),
          DifferentiableAt ℝ (fun w => (G w)⁻¹ C (spatialIdx5 d) * T3 d w) z :=
        fun d _ => (hdiff_at (hinv_sm C (spatialIdx5 d))).mul (hdiff_at (hT3_sm d))
      rw [pderiv5_const_mul (1 / 2 : ℝ) (DifferentiableAt.fun_sum hdd) 1,
          pderiv5_sum Finset.univ hdd 1]
      refine congr_arg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun d _ => ?_)
      rw [pderiv5_mul (f₁ := fun w => (G w)⁻¹ C (spatialIdx5 d)) (f₂ := T3 d)
          (hdiff_at (hinv_sm C (spatialIdx5 d))) (hdiff_at (hT3_sm d)) 1,
          hT3_zero d, mul_zero, zero_add, hp1_T3 d]
      dsimp only [G, C, x]
      rw [collarBeltMetric5_horizon_inv_spatial_eq D hz hz1 c d]
    rw [pderiv5_congr_nhds hev_Γ 1]
    change pderiv5 1 (fun w => P1 w + P2 w) z = _
    rw [pderiv5_add (f₁ := P1) (f₂ := P2) hdP1 hdP2 1, hP1, hP2]
  -- Assemble `0 = ricci5 G z 0 1`:
  have hric0 := ricci5_collarBeltMetric5_eq_zero D hz 0 1
  have hc0_01 : christoffel5 G z 0 0 1 = 0 := by
    rw [christoffel5_collarBeltMetric5_zero D hz 0 1,
        (pderiv5_collarBeltMetric5_one_eq_zero D hz.1 1 0).2, mul_zero]
  have hc0_10 : christoffel5 G z 0 1 0 = 0 := by rw [hΓ_symm z hz 0 1 0, hc0_01]
  have hc0_11 : christoffel5 G z 0 1 1 = 0 := christoffel5_collarBeltMetric5_one_one D hz 0
  have hc0_1c : ∀ c : Fin 3, christoffel5 G z 0 1 (spatialIdx5 c) = 0 := fun c => by
    rw [christoffel5_collarBeltMetric5_zero D hz 1 (spatialIdx5 c),
        (pderiv5_collarBeltMetric5_one_eq_zero D hz.1 1 (spatialIdx5 c)).1, mul_zero]
  have hc0_0c : ∀ c : Fin 3,
      christoffel5 G z 0 0 (spatialIdx5 c) = (1 / 2 : ℝ) * horizonTwist3 S g x c := fun c => by
    rw [christoffel5_collarBeltMetric5_zero D hz 0 (spatialIdx5 c),
        pderiv5_one_collarBeltMetric5_zero_spatial_eq_y D hz.1 hz1 c]
    simp [horizonTwist3, x, projBelt5_3, mkVec3]
  have hc0_c0 : ∀ c : Fin 3,
      christoffel5 G z 0 (spatialIdx5 c) 0 = (1 / 2 : ℝ) * horizonTwist3 S g x c := fun c => by
    rw [hΓ_symm z hz 0 (spatialIdx5 c) 0, hc0_0c c]
  have hcc_11 : ∀ c : Fin 3, christoffel5 G z (spatialIdx5 c) 1 1 = 0 :=
    fun c => christoffel5_collarBeltMetric5_one_one D hz (spatialIdx5 c)
  have hcc_10 : ∀ c : Fin 3,
      christoffel5 G z (spatialIdx5 c) 1 0 = -(1 / 2 : ℝ) * horizonTwistUpper3 S g x c :=
    fun c => hΓ_c10_hor z hz hz1 c
  have hγ_inv_symm : (S.sectionChartMetric3 g x)⁻¹.IsSymm :=
    (sectionChartMetric3_isSymm D hx_mem).inv
  have hsym_ef : ∀ e f : Fin 3,
      (S.sectionChartMetric3 g x)⁻¹ e f = (S.sectionChartMetric3 g x)⁻¹ f e :=
    fun e f => by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hγ_inv_symm f) e
  unfold ricci5 Coordinate.ricci riemann5 Coordinate.riemann at hric0
  rw [Fin.sum_univ_five] at hric0
  simp only [show (2 : Fin 5) = spatialIdx5 0 from rfl,
    show (3 : Fin 5) = spatialIdx5 1 from rfl,
    show (4 : Fin 5) = spatialIdx5 2 from rfl] at hric0
  dsimp only [G, x] at *
  rw [hd_0_010, hd_1_000,
      hd_C_c10 0, hd_C_c10 1, hd_C_c10 2,
      hd_1_cc0 0, hd_1_cc0 1, hd_1_cc0 2] at hric0
  simp_rw [Fin.sum_univ_five] at hric0
  simp only [show (2 : Fin 5) = spatialIdx5 0 from rfl,
    show (3 : Fin 5) = spatialIdx5 1 from rfl,
    show (4 : Fin 5) = spatialIdx5 2 from rfl,
    hc000, hc0_01, hc0_10, hc0_11, hc0_1c, hc0_0c, hc0_c0,
    hc110, hcc_11, hcc_10, hccd0,
    christoffel5_horizon_spatial_eq_christoffel3 D hz hz1] at hric0
  unfold divVec3
  simp_rw [Fin.sum_univ_three] at hric0 ⊢
  rw [hsym_ef 1 0, hsym_ef 2 0, hsym_ef 2 1] at hric0
  linarith

/-! ### 3. All-Order Inductive Closure (`m' + 1 → m' + 2`) & Ambient/Kronecker Horizon Jet Promotion -/

lemma christoffel5_isUFlatUpTo_pred
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂) {m' : ℕ}
    (hG : ∀ μ ν : Fin 5, IsUFlatUpTo (collarBeltRegSet5 S g) (m' + 1)
      (fun w => collarBeltMetric5 S g w μ ν)) :
    ∀ σ μ ν : Fin 5, IsUFlatUpTo (collarBeltRegSet5 S g) m'
      (fun w => christoffel5 (collarBeltMetric5 S g) w σ μ ν) := by
  let V := collarBeltRegSet5 S g
  have hOpen : IsOpen V := isOpen_collarBeltRegSet5 S D.vacuum.smooth
  have hinv : ∀ σ ρ : Fin 5, IsUFlatUpTo V m'
      (fun w => (collarBeltMetric5 S g w)⁻¹ σ ρ) :=
    fun σ ρ => (isUFlatUpTo_matrix_inv_entry hOpen (fun _ hw => hw.2) hG σ ρ).mono_nat
      (Nat.le_succ m')
  have hdG : ∀ α μ ν : Fin 5, IsUFlatUpTo V m'
      (pderiv5 α (fun w => collarBeltMetric5 S g w μ ν)) := by
    intro α μ ν
    by_cases hα : α = 1
    · subst hα; exact (hG μ ν).pderiv_one hOpen
    · exact ((hG μ ν).pderiv_tangential hOpen hα).mono_nat (Nat.le_succ m')
  intro σ μ ν
  unfold christoffel5 Coordinate.christoffel
  exact (IsUFlatUpTo.sum Finset.univ hOpen fun ρ _ =>
    (hinv σ ρ).mul hOpen
      (((hdG μ ν ρ).add hOpen (hdG ν μ ρ)).sub hOpen (hdG ρ μ ν))).const_mul hOpen (1 / 2 : ℝ)

lemma collarBelt_uFlat_step1_zero_spatial
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂) {m' : ℕ}
    (hG : ∀ μ ν : Fin 5, IsUFlatUpTo (collarBeltRegSet5 S g) (m' + 1)
      (fun w => collarBeltMetric5 S g w μ ν)) :
    ∀ b : Fin 3,
      IsUFlatUpTo (collarBeltRegSet5 S g) (m' + 2)
        (fun w => collarBeltMetric5 S g w 0 (spatialIdx5 b)) ∧
      IsUFlatUpTo (collarBeltRegSet5 S g) (m' + 2)
        (fun w => collarBeltMetric5 S g w (spatialIdx5 b) 0) := by
  let V := collarBeltRegSet5 S g
  let G := collarBeltMetric5 S g
  have hOpen : IsOpen V := isOpen_collarBeltRegSet5 S D.vacuum.smooth
  have hΓ := christoffel5_isUFlatUpTo_pred D hG
  have hinv_m1 : ∀ σ ρ : Fin 5, IsUFlatUpTo V (m' + 1) (fun w => (G w)⁻¹ σ ρ) :=
    isUFlatUpTo_matrix_inv_entry hOpen (fun _ hw => hw.2) hG
  intro b
  let B := spatialIdx5 b
  have hB_ne1 : B ≠ 1 := by fin_cases b <;> decide
  -- Show `pderiv5 1 (christoffel5 G · 1 B 1)` is `IsUFlatUpTo V m'` from `Ric_{1, B} = 0`:
  have hd1_Γ1B1 : IsUFlatUpTo V m' (pderiv5 1 (fun w => christoffel5 G w 1 B 1)) := by
    have hrest : IsUFlatUpTo V m'
        (fun w =>
          (pderiv5 0 (fun u => christoffel5 G u 0 B 1) w +
            ∑ c : Fin 3, pderiv5 (spatialIdx5 c)
              (fun u => christoffel5 G u (spatialIdx5 c) B 1) w) -
          (∑ σ : Fin 5, pderiv5 B (fun u => christoffel5 G u σ σ 1) w) +
          (∑ σ : Fin 5, ∑ κ : Fin 5,
            (christoffel5 G w σ σ κ * christoffel5 G w κ B 1 -
             christoffel5 G w σ B κ * christoffel5 G w κ σ 1))) := by
      have ht1 : IsUFlatUpTo V m' (pderiv5 0 (fun u => christoffel5 G u 0 B 1)) :=
        (hΓ 0 B 1).pderiv_tangential hOpen (by decide)
      have ht2 : IsUFlatUpTo V m'
          (fun w => ∑ c : Fin 3, pderiv5 (spatialIdx5 c)
            (fun u => christoffel5 G u (spatialIdx5 c) B 1) w) :=
        IsUFlatUpTo.sum Finset.univ hOpen fun c _ =>
          (hΓ (spatialIdx5 c) B 1).pderiv_tangential hOpen (by fin_cases c <;> decide)
      have ht3 : IsUFlatUpTo V m'
          (fun w => ∑ σ : Fin 5, pderiv5 B (fun u => christoffel5 G u σ σ 1) w) :=
        IsUFlatUpTo.sum Finset.univ hOpen fun σ _ =>
          (hΓ σ σ 1).pderiv_tangential hOpen hB_ne1
      have ht4 : IsUFlatUpTo V m'
          (fun w => ∑ σ : Fin 5, ∑ κ : Fin 5,
            (christoffel5 G w σ σ κ * christoffel5 G w κ B 1 -
             christoffel5 G w σ B κ * christoffel5 G w κ σ 1)) :=
        IsUFlatUpTo.sum Finset.univ hOpen fun σ _ =>
          IsUFlatUpTo.sum Finset.univ hOpen fun κ _ =>
            ((hΓ σ σ κ).mul hOpen (hΓ κ B 1)).sub hOpen ((hΓ σ B κ).mul hOpen (hΓ κ σ 1))
      exact ((ht1.add hOpen ht2).sub hOpen ht3).add hOpen ht4
    refine (hrest.neg hOpen).congr_on hOpen fun w hw => ?_
    dsimp only
    have hric0 := ricci5_collarBeltMetric5_eq_zero D hw 1 B
    unfold ricci5 Coordinate.ricci riemann5 Coordinate.riemann at hric0
    rw [Fin.sum_univ_five] at hric0
    dsimp only [G] at *
    rw [Fin.sum_univ_three, Fin.sum_univ_five, Fin.sum_univ_five]
    have hs0 : spatialIdx5 0 = 2 := rfl
    have hs1 : spatialIdx5 1 = 3 := rfl
    have hs2 : spatialIdx5 2 = 4 := rfl
    rw [hs0, hs1, hs2]
    linarith
  -- Expand `christoffel5 G w 1 B 1 = (1/2) ∂_1 G_{B 0}(w) + (1/2) ∑_c (G w)⁻¹ 1 C * ∂_1 G_{B C}(w)`:
  have hsum_tail : IsUFlatUpTo V m'
      (pderiv5 1 (fun w => (1 / 2 : ℝ) * ∑ c : Fin 3,
        (G w)⁻¹ 1 (spatialIdx5 c) * pderiv5 1 (fun u => G u B (spatialIdx5 c)) w)) := by
    refine ((IsUFlatUpTo.sum Finset.univ hOpen fun c _ => ?_).const_mul hOpen (1 / 2 : ℝ)).pderiv_one hOpen
    exact (hinv_m1 1 (spatialIdx5 c)).mul_of_flat_succ_and_zero_hor hOpen
      (fun z hz hz1 => (collarBeltMetric5_inv_horizon_entries D hz hz1).2.2.1 c)
      ((hG B (spatialIdx5 c)).pderiv_one hOpen)
  have hdd_B0 : IsUFlatUpTo V m' (pderiv5 1 (pderiv5 1 (fun w => G w B 0))) := by
    have hlin := (hd1_Γ1B1.sub hOpen hsum_tail).const_mul hOpen 2
    refine hlin.congr_on hOpen fun w hw => ?_
    have hev : (fun u => christoffel5 G u 1 B 1) =ᶠ[𝓝 w]
        fun u => (1 / 2 : ℝ) * pderiv5 1 (fun v => G v B 0) u +
          (1 / 2 : ℝ) * ∑ c : Fin 3, (G u)⁻¹ 1 (spatialIdx5 c) *
            pderiv5 1 (fun v => G v B (spatialIdx5 c)) u := by
      filter_upwards [hOpen.mem_nhds hw] with u hu
      have hi10 : (G u)⁻¹ 1 0 = 1 := by dsimp [G]; rw [collarBeltMetric5_inv_eq D hu]; rfl
      have hp_B10 : pderiv5 B (fun v => G v 1 0) u = 0 :=
        (pderiv5_collarBeltMetric5_one_eq_zero D hu.1 B 0).1
      have hp_0B1 : pderiv5 0 (fun v => G v B 1) u = 0 :=
        (pderiv5_collarBeltMetric5_one_eq_zero D hu.1 0 B).2
      have hp_B11 : pderiv5 B (fun v => G v 1 1) u = 0 :=
        (pderiv5_collarBeltMetric5_one_eq_zero D hu.1 B 1).1
      have hp_1B1 : pderiv5 1 (fun v => G v B 1) u = 0 :=
        (pderiv5_collarBeltMetric5_one_eq_zero D hu.1 1 B).2
      have hp_B1c : ∀ c : Fin 3, pderiv5 B (fun v => G v 1 (spatialIdx5 c)) u = 0 :=
        fun c => (pderiv5_collarBeltMetric5_one_eq_zero D hu.1 B (spatialIdx5 c)).1
      have hp_cB1 : ∀ c : Fin 3, pderiv5 (spatialIdx5 c) (fun v => G v B 1) u = 0 :=
        fun c => (pderiv5_collarBeltMetric5_one_eq_zero D hu.1 (spatialIdx5 c) B).2
      unfold christoffel5 Coordinate.christoffel
      rw [Fin.sum_univ_five, Fin.sum_univ_three, hi10, hp_B10, hp_0B1, hp_B11, hp_1B1]
      simp only [show (2 : Fin 5) = spatialIdx5 0 from rfl,
        show (3 : Fin 5) = spatialIdx5 1 from rfl,
        show (4 : Fin 5) = spatialIdx5 2 from rfl,
        hp_B1c, hp_cB1]
      ring
    have hd_lhs : DifferentiableAt ℝ (fun u => (1 / 2 : ℝ) * pderiv5 1 (fun v => G v B 0) u) w :=
      ((contDiffOn_const.mul (contDiffOn_pderiv5_of_isOpen hOpen (hG B 0).1 1)).contDiffAt
        (hOpen.mem_nhds hw)).differentiableAt (by simp)
    have hd_rhs : DifferentiableAt ℝ
        (fun u => (1 / 2 : ℝ) * ∑ c : Fin 3, (G u)⁻¹ 1 (spatialIdx5 c) *
          pderiv5 1 (fun v => G v B (spatialIdx5 c)) u) w :=
      ((contDiffOn_const.mul (ContDiffOn.sum fun c _ =>
        (hinv_m1 1 (spatialIdx5 c)).1.mul
          (contDiffOn_pderiv5_of_isOpen hOpen (hG B (spatialIdx5 c)).1 1))).contDiffAt
        (hOpen.mem_nhds hw)).differentiableAt (by simp)
    have h1 := pderiv5_congr_nhds hev 1
    have h2 := pderiv5_add
      (f₁ := fun u => (1 / 2 : ℝ) * pderiv5 1 (fun v => G v B 0) u)
      (f₂ := fun u => (1 / 2 : ℝ) * ∑ c : Fin 3, (G u)⁻¹ 1 (spatialIdx5 c) *
        pderiv5 1 (fun v => G v B (spatialIdx5 c)) u)
      hd_lhs hd_rhs 1
    have h3 := pderiv5_const_mul (1 / 2 : ℝ)
      (((contDiffOn_pderiv5_of_isOpen hOpen (hG B 0).1 1).contDiffAt (hOpen.mem_nhds hw)).differentiableAt
        (by simp)) 1
    dsimp only at h1 h2 h3 ⊢
    linarith
  have hB0_2 : IsUFlatUpTo V (m' + 2) (fun w => G w B 0) :=
    upgrade_of_pderiv1_sq_flat5 hOpen (hG B 0) hdd_B0
  have h0B_2 : IsUFlatUpTo V (m' + 2) (fun w => G w 0 B) :=
    hB0_2.congr_on hOpen fun w hw => by
      have hsym := collarBeltMetric5_isSymm S
        (fun x hx => (D.vacuum.lorentzian x hx).isSymm) hw.1
      exact congr_fun (congr_fun hsym 0) B
  exact ⟨h0B_2, hB0_2⟩

lemma collarBelt_uFlat_step2_zero_zero
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂) {m' : ℕ}
    (hG : ∀ μ ν : Fin 5, IsUFlatUpTo (collarBeltRegSet5 S g) (m' + 1)
      (fun w => collarBeltMetric5 S g w μ ν))
    (h0B : ∀ b : Fin 3,
      IsUFlatUpTo (collarBeltRegSet5 S g) (m' + 2)
        (fun w => collarBeltMetric5 S g w 0 (spatialIdx5 b)) ∧
      IsUFlatUpTo (collarBeltRegSet5 S g) (m' + 2)
        (fun w => collarBeltMetric5 S g w (spatialIdx5 b) 0)) :
    IsUFlatUpTo (collarBeltRegSet5 S g) (m' + 2)
      (fun w => collarBeltMetric5 S g w 0 0) := by
  let V := collarBeltRegSet5 S g
  let G := collarBeltMetric5 S g
  have hOpen : IsOpen V := isOpen_collarBeltRegSet5 S D.vacuum.smooth
  have hΓ := christoffel5_isUFlatUpTo_pred D hG
  have hinv_m1 : ∀ σ ρ : Fin 5, IsUFlatUpTo V (m' + 1) (fun w => (G w)⁻¹ σ ρ) :=
    isUFlatUpTo_matrix_inv_entry hOpen (fun _ hw => hw.2) hG
  -- Show `Γ^C_{C 0}` is `IsUFlatUpTo V (m' + 1)` using `h0B`:
  have hΓ_cc0_m1 : ∀ c : Fin 3,
      IsUFlatUpTo V (m' + 1) (fun w => christoffel5 G w (spatialIdx5 c) (spatialIdx5 c) 0) := by
    intro c
    let C := spatialIdx5 c
    have hc_ne1 : C ≠ 1 := by fin_cases c <;> decide
    have hform : IsUFlatUpTo V (m' + 1)
        (fun w => (-(1 / 2 : ℝ)) * ((G w)⁻¹ C 1 * pderiv5 1 (fun u => G u C 0) w) +
          (1 / 2 : ℝ) * ∑ d : Fin 3, (G w)⁻¹ C (spatialIdx5 d) *
            (pderiv5 C (fun u => G u 0 (spatialIdx5 d)) w +
             pderiv5 0 (fun u => G u C (spatialIdx5 d)) w -
             pderiv5 (spatialIdx5 d) (fun u => G u C 0) w)) := by
      have hp1 : IsUFlatUpTo V (m' + 1)
          (fun w => (-(1 / 2 : ℝ)) * ((G w)⁻¹ C 1 * pderiv5 1 (fun u => G u C 0) w)) :=
        ((hinv_m1 C 1).mul hOpen ((h0B c).2.pderiv_one hOpen)).const_mul hOpen (-(1 / 2 : ℝ))
      have hp2 : IsUFlatUpTo V (m' + 1)
          (fun w => (1 / 2 : ℝ) * ∑ d : Fin 3, (G w)⁻¹ C (spatialIdx5 d) *
            (pderiv5 C (fun u => G u 0 (spatialIdx5 d)) w +
             pderiv5 0 (fun u => G u C (spatialIdx5 d)) w -
             pderiv5 (spatialIdx5 d) (fun u => G u C 0) w)) :=
        (IsUFlatUpTo.sum Finset.univ hOpen fun d _ =>
          (hinv_m1 C (spatialIdx5 d)).mul hOpen
            ((((hG 0 (spatialIdx5 d)).pderiv_tangential hOpen hc_ne1).add hOpen
              ((hG C (spatialIdx5 d)).pderiv_tangential hOpen (by decide))).sub hOpen
              ((hG C 0).pderiv_tangential hOpen (by fin_cases d <;> decide)))).const_mul hOpen (1 / 2 : ℝ)
      exact hp1.add hOpen hp2
    refine hform.congr_on hOpen fun w hw => ?_
    dsimp only
    have hiC0 : (G w)⁻¹ C 0 = 0 := by
      dsimp only [G, C]; rw [collarBeltMetric5_inv_eq D hw]
      fin_cases c <;> simp [gncBlockInvMat5, spatialIdx5]
    have hpC01 : pderiv5 C (fun u => G u 0 1) w = 0 :=
      (pderiv5_collarBeltMetric5_one_eq_zero D hw.1 C 0).2
    have hp0C1 : pderiv5 0 (fun u => G u C 1) w = 0 :=
      (pderiv5_collarBeltMetric5_one_eq_zero D hw.1 0 C).2
    unfold christoffel5 Coordinate.christoffel
    rw [Fin.sum_univ_five, Fin.sum_univ_three, hiC0, hpC01, hp0C1]
    have hs0 : spatialIdx5 0 = 2 := rfl
    have hs1 : spatialIdx5 1 = 3 := rfl
    have hs2 : spatialIdx5 2 = 4 := rfl
    rw [hs0, hs1, hs2]
    ring
  -- Deduce `pderiv5 1 (pderiv5 1 (G · 0 0))` is `IsUFlatUpTo V m'` from `Ric_{0, 1} = 0`:
  have hdd_00 : IsUFlatUpTo V m' (pderiv5 1 (pderiv5 1 (fun w => G w 0 0))) := by
    have hrest : IsUFlatUpTo V m'
        (fun w =>
          (pderiv5 0 (fun u => christoffel5 G u 0 1 0) w +
            ∑ c : Fin 3, pderiv5 (spatialIdx5 c)
              (fun u => christoffel5 G u (spatialIdx5 c) 1 0) w) -
          (∑ c : Fin 3, pderiv5 1
            (fun u => christoffel5 G u (spatialIdx5 c) (spatialIdx5 c) 0) w) +
          (∑ σ : Fin 5, ∑ κ : Fin 5,
            (christoffel5 G w σ σ κ * christoffel5 G w κ 1 0 -
             christoffel5 G w σ 1 κ * christoffel5 G w κ σ 0))) := by
      have ht1 : IsUFlatUpTo V m' (pderiv5 0 (fun u => christoffel5 G u 0 1 0)) :=
        (hΓ 0 1 0).pderiv_tangential hOpen (by decide)
      have ht2 : IsUFlatUpTo V m'
          (fun w => ∑ c : Fin 3, pderiv5 (spatialIdx5 c)
            (fun u => christoffel5 G u (spatialIdx5 c) 1 0) w) :=
        IsUFlatUpTo.sum Finset.univ hOpen fun c _ =>
          (hΓ (spatialIdx5 c) 1 0).pderiv_tangential hOpen (by fin_cases c <;> decide)
      have ht3 : IsUFlatUpTo V m'
          (fun w => ∑ c : Fin 3, pderiv5 1
            (fun u => christoffel5 G u (spatialIdx5 c) (spatialIdx5 c) 0) w) :=
        IsUFlatUpTo.sum Finset.univ hOpen fun c _ => (hΓ_cc0_m1 c).pderiv_one hOpen
      have ht4 : IsUFlatUpTo V m'
          (fun w => ∑ σ : Fin 5, ∑ κ : Fin 5,
            (christoffel5 G w σ σ κ * christoffel5 G w κ 1 0 -
             christoffel5 G w σ 1 κ * christoffel5 G w κ σ 0)) :=
        IsUFlatUpTo.sum Finset.univ hOpen fun σ _ =>
          IsUFlatUpTo.sum Finset.univ hOpen fun κ _ =>
            ((hΓ σ σ κ).mul hOpen (hΓ κ 1 0)).sub hOpen ((hΓ σ 1 κ).mul hOpen (hΓ κ σ 0))
      exact ((ht1.add hOpen ht2).sub hOpen ht3).add hOpen ht4
    refine (hrest.const_mul hOpen (-2 : ℝ)).congr_on hOpen fun w hw => ?_
    dsimp only
    have hric0 := ricci5_collarBeltMetric5_eq_zero D hw 0 1
    have hd_1_000 : pderiv5 1 (fun u => christoffel5 G u 0 0 0) w =
        -(1 / 2 : ℝ) * pderiv5 1 (pderiv5 1 (fun u => G u 0 0)) w := by
      have hev : (fun u => christoffel5 G u 0 0 0) =ᶠ[𝓝 w]
          fun u => (-(1 / 2 : ℝ)) * pderiv5 1 (fun v => G v 0 0) u := by
        filter_upwards [hOpen.mem_nhds hw] with u hu using
          christoffel5_collarBeltMetric5_zero D hu 0 0
      rw [pderiv5_congr_nhds hev 1]
      exact pderiv5_const_mul (-(1 / 2 : ℝ))
        (((contDiffOn_pderiv5_of_isOpen hOpen (hG 0 0).1 1).contDiffAt
          (hOpen.mem_nhds hw)).differentiableAt (by simp)) 1
    unfold ricci5 Coordinate.ricci riemann5 Coordinate.riemann at hric0
    rw [Fin.sum_univ_five] at hric0
    dsimp only [G] at hd_1_000 hric0 ⊢
    rw [hd_1_000] at hric0
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_five]
    have hs0 : spatialIdx5 0 = 2 := rfl
    have hs1 : spatialIdx5 1 = 3 := rfl
    have hs2 : spatialIdx5 2 = 4 := rfl
    rw [hs0, hs1, hs2]
    linarith
  exact upgrade_of_pderiv1_sq_flat5 hOpen (hG 0 0) hdd_00

lemma collarBelt_uFlat_step3_spatial_spatial
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂) {m' : ℕ}
    (hG : ∀ μ ν : Fin 5, IsUFlatUpTo (collarBeltRegSet5 S g) (m' + 1)
      (fun w => collarBeltMetric5 S g w μ ν))
    (h0B : ∀ b : Fin 3,
      IsUFlatUpTo (collarBeltRegSet5 S g) (m' + 2)
        (fun w => collarBeltMetric5 S g w 0 (spatialIdx5 b)) ∧
      IsUFlatUpTo (collarBeltRegSet5 S g) (m' + 2)
        (fun w => collarBeltMetric5 S g w (spatialIdx5 b) 0))
    (h00 : IsUFlatUpTo (collarBeltRegSet5 S g) (m' + 2)
      (fun w => collarBeltMetric5 S g w 0 0)) :
    ∀ a b : Fin 3, IsUFlatUpTo (collarBeltRegSet5 S g) (m' + 2)
      (fun w => collarBeltMetric5 S g w (spatialIdx5 b) (spatialIdx5 a)) := by
  let V := collarBeltRegSet5 S g
  let G := collarBeltMetric5 S g
  have hOpen : IsOpen V := isOpen_collarBeltRegSet5 S D.vacuum.smooth
  have hΓ_m := christoffel5_isUFlatUpTo_pred D hG
  have hinv_m1 : ∀ σ ρ : Fin 5, IsUFlatUpTo V (m' + 1) (fun w => (G w)⁻¹ σ ρ) :=
    isUFlatUpTo_matrix_inv_entry hOpen (fun _ hw => hw.2) hG
  -- Upgrade `(G ·)⁻¹ 1 C`, `(G ·)⁻¹ C 1`, and `(G ·)⁻¹ 1 1` to `m' + 2`:
  have hinv_1c_m2 : ∀ c : Fin 3,
      IsUFlatUpTo V (m' + 2) (fun w => (G w)⁻¹ 1 (spatialIdx5 c)) := by
    intro c
    have hsum : IsUFlatUpTo V (m' + 2)
        (fun w => - ∑ d : Fin 3, G w 0 (spatialIdx5 d) *
          (G w)⁻¹ (spatialIdx5 d) (spatialIdx5 c)) :=
      (IsUFlatUpTo.sum Finset.univ hOpen fun d _ =>
        (h0B d).1.mul_of_flat_succ_and_zero_hor hOpen
          (fun z hz hz1 => (collarBeltMetric5_horizon_zero_entries D hz.1 hz1).2.1 d)
          (hinv_m1 (spatialIdx5 d) (spatialIdx5 c))).neg hOpen
    refine hsum.congr_on hOpen fun w hw => ?_
    dsimp only [G]; rw [collarBeltMetric5_inv_eq D hw]
    fin_cases c <;>
      simp only [Fin.sum_univ_three, gncBlockInvMat5, spatialIdx5, Fin.isValue]
  have hinv_c1_m2 : ∀ c : Fin 3,
      IsUFlatUpTo V (m' + 2) (fun w => (G w)⁻¹ (spatialIdx5 c) 1) := by
    intro c
    refine (hinv_1c_m2 c).congr_on hOpen fun w hw => ?_
    have hs := (collarBeltMetric5_isSymm S
      (fun x hx => (D.vacuum.lorentzian x hx).isSymm) hw.1).inv
    simpa [Matrix.transpose_apply, G] using congr_fun (congr_fun hs (spatialIdx5 c)) 1
  have hinv_11_m2 : IsUFlatUpTo V (m' + 2) (fun w => (G w)⁻¹ 1 1) := by
    have hsum : IsUFlatUpTo V (m' + 2)
        (fun w => - G w 0 0 - ∑ c : Fin 3, G w 0 (spatialIdx5 c) *
          (G w)⁻¹ (spatialIdx5 c) 1) :=
      (h00.neg hOpen).sub hOpen (IsUFlatUpTo.sum Finset.univ hOpen fun c _ =>
        (h0B c).1.mul hOpen (hinv_c1_m2 c))
    refine hsum.congr_on hOpen fun w hw => ?_
    dsimp only [G]; rw [collarBeltMetric5_inv_eq D hw]
    simp only [Fin.sum_univ_three, gncBlockInvMat5, spatialIdx5, Fin.isValue]; ring
  -- Helper: any `pderiv5 α (G · μ ν)` has order `m' + 1` whenever `(μ, ν)` is NOT `(C, D)` with `α = 1`:
  have hG_m2_nonsp : ∀ μ ν : Fin 5,
      (¬ ∃ c d : Fin 3, μ = spatialIdx5 c ∧ ν = spatialIdx5 d) →
      IsUFlatUpTo V (m' + 2) (fun w => G w μ ν) := by
    intro μ ν hnot
    fin_cases μ <;> fin_cases ν
    · exact h00
    · exact (isUFlatUpTo_const hOpen (m' + 2) 1).congr_on hOpen fun w hw =>
        (collarBeltMetric5_one_entries D hw.1).2.1.symm
    · exact (h0B 0).1
    · exact (h0B 1).1
    · exact (h0B 2).1
    · exact (isUFlatUpTo_const hOpen (m' + 2) 1).congr_on hOpen fun w hw =>
        (collarBeltMetric5_one_entries D hw.1).1.symm
    · exact (isUFlatUpTo_const hOpen (m' + 2) 0).congr_on hOpen fun w hw =>
        (collarBeltMetric5_one_entries D hw.1).2.2.1.symm
    · exact (isUFlatUpTo_const hOpen (m' + 2) 0).congr_on hOpen fun w hw =>
        ((collarBeltMetric5_one_entries D hw.1).2.2.2.1 0).symm
    · exact (isUFlatUpTo_const hOpen (m' + 2) 0).congr_on hOpen fun w hw =>
        ((collarBeltMetric5_one_entries D hw.1).2.2.2.1 1).symm
    · exact (isUFlatUpTo_const hOpen (m' + 2) 0).congr_on hOpen fun w hw =>
        ((collarBeltMetric5_one_entries D hw.1).2.2.2.1 2).symm
    · exact (h0B 0).2
    · exact (isUFlatUpTo_const hOpen (m' + 2) 0).congr_on hOpen fun w hw =>
        ((collarBeltMetric5_one_entries D hw.1).2.2.2.2 0).symm
    · exact absurd ⟨0, 0, rfl, rfl⟩ hnot
    · exact absurd ⟨0, 1, rfl, rfl⟩ hnot
    · exact absurd ⟨0, 2, rfl, rfl⟩ hnot
    · exact (h0B 1).2
    · exact (isUFlatUpTo_const hOpen (m' + 2) 0).congr_on hOpen fun w hw =>
        ((collarBeltMetric5_one_entries D hw.1).2.2.2.2 1).symm
    · exact absurd ⟨1, 0, rfl, rfl⟩ hnot
    · exact absurd ⟨1, 1, rfl, rfl⟩ hnot
    · exact absurd ⟨1, 2, rfl, rfl⟩ hnot
    · exact (h0B 2).2
    · exact (isUFlatUpTo_const hOpen (m' + 2) 0).congr_on hOpen fun w hw =>
        ((collarBeltMetric5_one_entries D hw.1).2.2.2.2 2).symm
    · exact absurd ⟨2, 0, rfl, rfl⟩ hnot
    · exact absurd ⟨2, 1, rfl, rfl⟩ hnot
    · exact absurd ⟨2, 2, rfl, rfl⟩ hnot
  have hdG_m1 : ∀ α μ ν : Fin 5,
      (α = 1 → ¬ ∃ c d : Fin 3, μ = spatialIdx5 c ∧ ν = spatialIdx5 d) →
      IsUFlatUpTo V (m' + 1) (pderiv5 α (fun w => G w μ ν)) := by
    intro α μ ν hcond
    by_cases hα : α = 1
    · subst hα; exact (hG_m2_nonsp μ ν (hcond rfl)).pderiv_one hOpen
    · exact (hG μ ν).pderiv_tangential hOpen hα
  -- Every Christoffel symbol `Γ^σ_{μ ν}` with `μ ≠ 1 ∧ ν ≠ 1` (except `σ = 0, μ = C, ν = D`) is `m' + 1`,
  -- AND `Γ^0_{μ ν}` (when `(μ, ν) ∉ {2,3,4}²`) and `Γ^1_{C 1} = Γ^1_{1 C}` and `Γ^σ_{1 0} = Γ^σ_{0 1}` and `Γ^σ_{1 1}` are `m' + 1`:
  have hΓ_symm : ∀ w ∈ V, ∀ σ μ ν : Fin 5,
      christoffel5 G w σ μ ν = christoffel5 G w σ ν μ :=
    fun w hw σ μ ν => Coordinate.christoffel_symm basisVec5 hOpen
      (fun u hu => collarBeltMetric5_isSymm S (fun x hx => (D.vacuum.lorentzian x hx).isSymm) hu.1)
      hw σ μ ν
  have hΓ_m1_when_nonsp_pair : ∀ σ μ ν : Fin 5,
      (¬ ∃ c d : Fin 3, μ = spatialIdx5 c ∧ ν = spatialIdx5 d) →
      (¬ ∃ c : Fin 3, (μ = 1 ∧ ν = spatialIdx5 c) ∨ (μ = spatialIdx5 c ∧ ν = 1)) →
      IsUFlatUpTo V (m' + 1) (fun w => christoffel5 G w σ μ ν) := by
    intro σ μ ν hnot_cd hnot_1c
    have hnot_μ1_c : ∀ ρ : Fin 5,
        (μ = 1 → ¬ ∃ c d : Fin 3, ν = spatialIdx5 c ∧ ρ = spatialIdx5 d) := by
      intro ρ hμ1 ⟨c, _, hν, _⟩
      exact hnot_1c ⟨c, Or.inl ⟨hμ1, hν⟩⟩
    have hnot_ν1_c : ∀ ρ : Fin 5,
        (ν = 1 → ¬ ∃ c d : Fin 3, μ = spatialIdx5 c ∧ ρ = spatialIdx5 d) := by
      intro ρ hν1 ⟨c, _, hμ, _⟩
      exact hnot_1c ⟨c, Or.inr ⟨hμ, hν1⟩⟩
    have hnot_ρ1 : ∀ ρ : Fin 5,
        (ρ = 1 → ¬ ∃ c d : Fin 3, μ = spatialIdx5 c ∧ ν = spatialIdx5 d) :=
      fun _ _ => hnot_cd
    unfold christoffel5 Coordinate.christoffel
    exact (IsUFlatUpTo.sum Finset.univ hOpen fun ρ _ =>
      (hinv_m1 σ ρ).mul hOpen
        (((hdG_m1 μ ν ρ (hnot_μ1_c ρ)).add hOpen (hdG_m1 ν μ ρ (hnot_ν1_c ρ))).sub hOpen
          (hdG_m1 ρ μ ν (hnot_ρ1 ρ)))).const_mul hOpen (1 / 2 : ℝ)
  -- Also `Γ^0_{C 1}`, `Γ^0_{1 C}`, `Γ^1_{C 1}`, `Γ^1_{1 C}` have order `m' + 1`:
  have hΓ_0_1c_m1 : ∀ c : Fin 3,
      IsUFlatUpTo V (m' + 1) (fun w => christoffel5 G w 0 1 (spatialIdx5 c)) ∧
      IsUFlatUpTo V (m' + 1) (fun w => christoffel5 G w 0 (spatialIdx5 c) 1) := by
    intro c
    have h1 : IsUFlatUpTo V (m' + 1) (fun w => christoffel5 G w 0 1 (spatialIdx5 c)) :=
      (isUFlatUpTo_const hOpen (m' + 1) 0).congr_on hOpen fun w hw => by
        rw [christoffel5_collarBeltMetric5_zero D hw 1 (spatialIdx5 c),
            (pderiv5_collarBeltMetric5_one_eq_zero D hw.1 1 (spatialIdx5 c)).1, mul_zero]
    exact ⟨h1, h1.congr_on hOpen fun w hw => hΓ_symm w hw 0 1 (spatialIdx5 c)⟩
  have hΓ_1_c1_m1 : ∀ c : Fin 3,
      IsUFlatUpTo V (m' + 1) (fun w => christoffel5 G w 1 (spatialIdx5 c) 1) ∧
      IsUFlatUpTo V (m' + 1) (fun w => christoffel5 G w 1 1 (spatialIdx5 c)) := by
    intro c
    let C := spatialIdx5 c
    have hform : IsUFlatUpTo V (m' + 1)
        (fun w => (1 / 2 : ℝ) * pderiv5 1 (fun u => G u C 0) w +
          (1 / 2 : ℝ) * ∑ d : Fin 3, (G w)⁻¹ 1 (spatialIdx5 d) *
            pderiv5 1 (fun u => G u C (spatialIdx5 d)) w) := by
      have hp1 := ((h0B c).2.pderiv_one hOpen).const_mul hOpen (1 / 2 : ℝ)
      have hp2 := (IsUFlatUpTo.sum Finset.univ hOpen fun d _ =>
        ((hinv_1c_m2 d).mono_nat (Nat.le_succ (m' + 1))).mul_of_flat_succ_and_zero_hor hOpen
          (fun z hz hz1 => (collarBeltMetric5_inv_horizon_entries D hz hz1).2.2.1 d)
          ((hG C (spatialIdx5 d)).pderiv_one hOpen)).const_mul hOpen (1 / 2 : ℝ)
      exact hp1.add hOpen hp2
    have h1 : IsUFlatUpTo V (m' + 1) (fun w => christoffel5 G w 1 C 1) := by
      refine hform.congr_on hOpen fun w hw => ?_
      dsimp only
      have hi10 : (G w)⁻¹ 1 0 = 1 := by dsimp [G]; rw [collarBeltMetric5_inv_eq D hw]; rfl
      have hp1 : pderiv5 C (fun v => G v 1 0) w = 0 :=
        (pderiv5_collarBeltMetric5_one_eq_zero D hw.1 C 0).1
      have hp2 : pderiv5 0 (fun v => G v C 1) w = 0 :=
        (pderiv5_collarBeltMetric5_one_eq_zero D hw.1 0 C).2
      have hp3 : pderiv5 C (fun v => G v 1 1) w = 0 :=
        (pderiv5_collarBeltMetric5_one_eq_zero D hw.1 C 1).1
      have hp4 : pderiv5 1 (fun v => G v C 1) w = 0 :=
        (pderiv5_collarBeltMetric5_one_eq_zero D hw.1 1 C).2
      have hp5 : ∀ d : Fin 3, pderiv5 C (fun v => G v 1 (spatialIdx5 d)) w = 0 :=
        fun d => (pderiv5_collarBeltMetric5_one_eq_zero D hw.1 C (spatialIdx5 d)).1
      have hp6 : ∀ d : Fin 3, pderiv5 (spatialIdx5 d) (fun v => G v C 1) w = 0 :=
        fun d => (pderiv5_collarBeltMetric5_one_eq_zero D hw.1 (spatialIdx5 d) C).2
      unfold christoffel5 Coordinate.christoffel
      rw [Fin.sum_univ_five, Fin.sum_univ_three, hi10, hp1, hp2, hp3, hp4]
      simp only [show (2 : Fin 5) = spatialIdx5 0 from rfl,
        show (3 : Fin 5) = spatialIdx5 1 from rfl,
        show (4 : Fin 5) = spatialIdx5 2 from rfl, hp5, hp6]
      ring
    exact ⟨h1, h1.congr_on hOpen fun w hw => hΓ_symm w hw 1 C 1⟩
  -- Also `Γ^1_{C D}` and `Γ^E_{C D}` have order `m' + 1`:
  have hΓ_1_cd_m1 : ∀ c d : Fin 3,
      IsUFlatUpTo V (m' + 1) (fun w => christoffel5 G w 1 (spatialIdx5 c) (spatialIdx5 d)) := by
    intro c d
    let C := spatialIdx5 c
    let Dd := spatialIdx5 d
    have hc_ne1 : C ≠ 1 := by fin_cases c <;> decide
    have hd_ne1 : Dd ≠ 1 := by fin_cases d <;> decide
    have hform : IsUFlatUpTo V (m' + 1)
        (fun w =>
          (1 / 2 : ℝ) * (pderiv5 C (fun u => G u Dd 0) w + pderiv5 Dd (fun u => G u C 0) w -
            pderiv5 0 (fun u => G u C Dd) w) -
          (1 / 2 : ℝ) * ((G w)⁻¹ 1 1 * pderiv5 1 (fun u => G u C Dd) w) +
          (1 / 2 : ℝ) * ∑ e : Fin 3, (G w)⁻¹ 1 (spatialIdx5 e) *
            (pderiv5 C (fun u => G u Dd (spatialIdx5 e)) w +
             pderiv5 Dd (fun u => G u C (spatialIdx5 e)) w -
             pderiv5 (spatialIdx5 e) (fun u => G u C Dd) w)) := by
      have hp1 := ((((hG Dd 0).pderiv_tangential hOpen hc_ne1).add hOpen
        ((hG C 0).pderiv_tangential hOpen hd_ne1)).sub hOpen
        ((hG C Dd).pderiv_tangential hOpen (D := 0) (by decide))).const_mul hOpen (1 / 2 : ℝ)
      have hp2 := ((hinv_m1 1 1).mul_of_flat_succ_and_zero_hor hOpen
        (fun z hz hz1 => (collarBeltMetric5_inv_horizon_entries D hz hz1).2.1)
        ((hG C Dd).pderiv_one hOpen)).const_mul hOpen (1 / 2 : ℝ)
      have hp3 := (IsUFlatUpTo.sum Finset.univ hOpen fun e _ =>
        (hinv_m1 1 (spatialIdx5 e)).mul hOpen
          ((((hG Dd (spatialIdx5 e)).pderiv_tangential hOpen hc_ne1).add hOpen
            ((hG C (spatialIdx5 e)).pderiv_tangential hOpen hd_ne1)).sub hOpen
            ((hG C Dd).pderiv_tangential hOpen (D := spatialIdx5 e) (by fin_cases e <;> decide)))).const_mul
          hOpen (1 / 2 : ℝ)
      exact (hp1.sub hOpen hp2).add hOpen hp3
    refine hform.congr_on hOpen fun w hw => ?_
    dsimp only
    have hi10 : (G w)⁻¹ 1 0 = 1 := by dsimp [G]; rw [collarBeltMetric5_inv_eq D hw]; rfl
    have hp1 : pderiv5 C (fun u => G u Dd 1) w = 0 :=
      (pderiv5_collarBeltMetric5_one_eq_zero D hw.1 C Dd).2
    have hp2 : pderiv5 Dd (fun u => G u C 1) w = 0 :=
      (pderiv5_collarBeltMetric5_one_eq_zero D hw.1 Dd C).2
    unfold christoffel5 Coordinate.christoffel
    rw [Fin.sum_univ_five, Fin.sum_univ_three, hi10, hp1, hp2]
    have hs0 : spatialIdx5 0 = 2 := rfl
    have hs1 : spatialIdx5 1 = 3 := rfl
    have hs2 : spatialIdx5 2 = 4 := rfl
    rw [hs0, hs1, hs2]
    ring
  have hΓ_e_cd_m1 : ∀ e c d : Fin 3,
      IsUFlatUpTo V (m' + 1)
        (fun w => christoffel5 G w (spatialIdx5 e) (spatialIdx5 c) (spatialIdx5 d)) := by
    intro e c d
    let E := spatialIdx5 e
    let C := spatialIdx5 c
    let Dd := spatialIdx5 d
    have hc_ne1 : C ≠ 1 := by fin_cases c <;> decide
    have hd_ne1 : Dd ≠ 1 := by fin_cases d <;> decide
    have hform : IsUFlatUpTo V (m' + 1)
        (fun w =>
          (-(1 / 2 : ℝ)) * ((G w)⁻¹ E 1 * pderiv5 1 (fun u => G u C Dd) w) +
          (1 / 2 : ℝ) * ∑ f : Fin 3, (G w)⁻¹ E (spatialIdx5 f) *
            (pderiv5 C (fun u => G u Dd (spatialIdx5 f)) w +
             pderiv5 Dd (fun u => G u C (spatialIdx5 f)) w -
             pderiv5 (spatialIdx5 f) (fun u => G u C Dd) w)) := by
      have hp1 := ((hinv_m1 E 1).mul_of_flat_succ_and_zero_hor hOpen
        (fun z hz hz1 => (collarBeltMetric5_inv_horizon_entries D hz hz1).2.2.2.1 e)
        ((hG C Dd).pderiv_one hOpen)).const_mul hOpen (-(1 / 2 : ℝ))
      have hp2 := (IsUFlatUpTo.sum Finset.univ hOpen fun f _ =>
        (hinv_m1 E (spatialIdx5 f)).mul hOpen
          ((((hG Dd (spatialIdx5 f)).pderiv_tangential hOpen hc_ne1).add hOpen
            ((hG C (spatialIdx5 f)).pderiv_tangential hOpen hd_ne1)).sub hOpen
            ((hG C Dd).pderiv_tangential hOpen (D := spatialIdx5 f) (by fin_cases f <;> decide)))).const_mul
          hOpen (1 / 2 : ℝ)
      exact hp1.add hOpen hp2
    refine hform.congr_on hOpen fun w hw => ?_
    dsimp only
    have hiE0 : (G w)⁻¹ E 0 = 0 := by
      dsimp only [G, E]; rw [collarBeltMetric5_inv_eq D hw]
      fin_cases e <;> simp [gncBlockInvMat5, spatialIdx5]
    have hp1 : pderiv5 C (fun u => G u Dd 1) w = 0 :=
      (pderiv5_collarBeltMetric5_one_eq_zero D hw.1 C Dd).2
    have hp2 : pderiv5 Dd (fun u => G u C 1) w = 0 :=
      (pderiv5_collarBeltMetric5_one_eq_zero D hw.1 Dd C).2
    unfold christoffel5 Coordinate.christoffel
    rw [Fin.sum_univ_five, Fin.sum_univ_three, hiE0, hp1, hp2]
    have hs0 : spatialIdx5 0 = 2 := rfl
    have hs1 : spatialIdx5 1 = 3 := rfl
    have hs2 : spatialIdx5 2 = 4 := rfl
    rw [hs0, hs1, hs2]
    ring
  -- Now fix `a, b : Fin 3` and prove `IsUFlatUpTo V (m' + 1) (pderiv5 0 (pderiv5 1 (G · B A)))`:
  intro a b
  let A := spatialIdx5 a
  let B := spatialIdx5 b
  have hA_ne1 : A ≠ 1 := by fin_cases a <;> decide
  have hB_ne1 : B ≠ 1 := by fin_cases b <;> decide
  -- 1. `pderiv5 1 (christoffel5 G · 1 B A) + (1/2) pderiv5 0 (pderiv5 1 (G · B A))` has order `m' + 1`:
  have hd1_Γ1BA_rem : IsUFlatUpTo V (m' + 1)
      (fun w => pderiv5 1 (fun u => christoffel5 G u 1 B A) w +
        (1 / 2 : ℝ) * pderiv5 0 (pderiv5 1 (fun u => G u B A)) w) := by
    have h1_part : IsUFlatUpTo V (m' + 1)
        (pderiv5 1 (fun w => (1 / 2 : ℝ) *
          (pderiv5 B (fun u => G u A 0) w + pderiv5 A (fun u => G u B 0) w))) :=
      ((((h0B a).2.pderiv_tangential hOpen hB_ne1).add hOpen
        ((h0B b).2.pderiv_tangential hOpen hA_ne1)).const_mul hOpen (1 / 2 : ℝ)).pderiv_one hOpen
    have h2_part : IsUFlatUpTo V (m' + 1)
        (fun w => pderiv5 1 (fun u => (G u)⁻¹ 1 1) w * pderiv5 1 (fun u => G u B A) w +
          (G w)⁻¹ 1 1 * pderiv5 1 (pderiv5 1 (fun u => G u B A)) w) := by
      have h2a := (hinv_11_m2.pderiv_one hOpen).mul_of_flat_succ_and_zero_hor hOpen
        (fun z hz hz1 => (pderiv5_one_inv_one_row_col_horizon D hz hz1).1)
        ((hG B A).pderiv_one hOpen)
      have h2b := (hinv_m1 1 1).mul_second_deriv_of_double_zero_hor hOpen
        (Nat.le_add_left 1 m')
        (fun z hz hz1 => (collarBeltMetric5_inv_horizon_entries D hz hz1).2.1)
        (fun z hz hz1 => (pderiv5_one_inv_one_row_col_horizon D hz hz1).1)
        (hG B A)
      exact h2a.add hOpen h2b
    have h3_part : IsUFlatUpTo V (m' + 1)
        (pderiv5 1 (fun w => (1 / 2 : ℝ) * ∑ e : Fin 3, (G w)⁻¹ 1 (spatialIdx5 e) *
          (pderiv5 B (fun u => G u A (spatialIdx5 e)) w +
           pderiv5 A (fun u => G u B (spatialIdx5 e)) w -
           pderiv5 (spatialIdx5 e) (fun u => G u B A) w))) := by
      refine ((IsUFlatUpTo.sum Finset.univ hOpen fun e _ => ?_).const_mul hOpen (1 / 2 : ℝ)).pderiv_one hOpen
      exact (hinv_1c_m2 e).mul_of_flat_succ_and_zero_hor hOpen
        (fun z hz hz1 => (collarBeltMetric5_inv_horizon_entries D hz hz1).2.2.1 e)
        ((((hG A (spatialIdx5 e)).pderiv_tangential hOpen hB_ne1).add hOpen
          ((hG B (spatialIdx5 e)).pderiv_tangential hOpen hA_ne1)).sub hOpen
          ((hG B A).pderiv_tangential hOpen (by fin_cases e <;> decide)))
    refine ((h1_part.sub hOpen (h2_part.const_mul hOpen (1 / 2 : ℝ))).add hOpen h3_part).congr_on
        hOpen fun w hw => ?_
    have hev : (fun u => christoffel5 G u 1 B A) =ᶠ[𝓝 w]
        fun u =>
          (1 / 2 : ℝ) * (pderiv5 B (fun v => G v A 0) u + pderiv5 A (fun v => G v B 0) u) -
          (1 / 2 : ℝ) * pderiv5 0 (fun v => G v B A) u -
          (1 / 2 : ℝ) * ((G u)⁻¹ 1 1 * pderiv5 1 (fun v => G v B A) u) +
          (1 / 2 : ℝ) * ∑ e : Fin 3, (G u)⁻¹ 1 (spatialIdx5 e) *
            (pderiv5 B (fun v => G v A (spatialIdx5 e)) u +
             pderiv5 A (fun v => G v B (spatialIdx5 e)) u -
             pderiv5 (spatialIdx5 e) (fun v => G v B A) u) := by
      filter_upwards [hOpen.mem_nhds hw] with u hu
      have hi10 : (G u)⁻¹ 1 0 = 1 := by dsimp [G]; rw [collarBeltMetric5_inv_eq D hu]; rfl
      have hp1 : pderiv5 B (fun v => G v A 1) u = 0 :=
        (pderiv5_collarBeltMetric5_one_eq_zero D hu.1 B A).2
      have hp2 : pderiv5 A (fun v => G v B 1) u = 0 :=
        (pderiv5_collarBeltMetric5_one_eq_zero D hu.1 A B).2
      unfold christoffel5 Coordinate.christoffel
      rw [Fin.sum_univ_five, Fin.sum_univ_three, hi10, hp1, hp2]
      dsimp [spatialIdx5]; ring
    have hdat : ∀ {F : Vec5 → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) F V → DifferentiableAt ℝ F w :=
      fun hF => (hF.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp)
    let Q1 : Vec5 → ℝ := fun u =>
      (1 / 2 : ℝ) * (pderiv5 B (fun v => G v A 0) u + pderiv5 A (fun v => G v B 0) u)
    let Q0 : Vec5 → ℝ := fun u => (1 / 2 : ℝ) * pderiv5 0 (fun v => G v B A) u
    let Q2 : Vec5 → ℝ := fun u => (1 / 2 : ℝ) * ((G u)⁻¹ 1 1 * pderiv5 1 (fun v => G v B A) u)
    let Q3 : Vec5 → ℝ := fun u => (1 / 2 : ℝ) * ∑ e : Fin 3, (G u)⁻¹ 1 (spatialIdx5 e) *
      (pderiv5 B (fun v => G v A (spatialIdx5 e)) u +
       pderiv5 A (fun v => G v B (spatialIdx5 e)) u -
       pderiv5 (spatialIdx5 e) (fun v => G v B A) u)
    have hQ1 : DifferentiableAt ℝ Q1 w := hdat (contDiffOn_const.mul
      ((contDiffOn_pderiv5_of_isOpen hOpen (hG A 0).1 B).add
        (contDiffOn_pderiv5_of_isOpen hOpen (hG B 0).1 A)))
    have hQ0 : DifferentiableAt ℝ Q0 w := hdat (contDiffOn_const.mul
      (contDiffOn_pderiv5_of_isOpen hOpen (hG B A).1 0))
    have hQ2 : DifferentiableAt ℝ Q2 w := hdat (contDiffOn_const.mul
      ((hinv_m1 1 1).1.mul (contDiffOn_pderiv5_of_isOpen hOpen (hG B A).1 1)))
    have hQ3 : DifferentiableAt ℝ Q3 w := hdat (contDiffOn_const.mul
      (ContDiffOn.sum fun e _ => (hinv_m1 1 (spatialIdx5 e)).1.mul
        (((contDiffOn_pderiv5_of_isOpen hOpen (hG A (spatialIdx5 e)).1 B).add
          (contDiffOn_pderiv5_of_isOpen hOpen (hG B (spatialIdx5 e)).1 A)).sub
          (contDiffOn_pderiv5_of_isOpen hOpen (hG B A).1 (spatialIdx5 e)))))
    have hcongr := pderiv5_congr_nhds hev 1
    change pderiv5 1 (fun u => christoffel5 G u 1 B A) w =
      pderiv5 1 (fun u => ((Q1 u - Q0 u) - Q2 u) + Q3 u) w at hcongr
    rw [pderiv5_add (f₁ := fun u => (Q1 u - Q0 u) - Q2 u) (f₂ := Q3)
          ((hQ1.sub hQ0).sub hQ2) hQ3 1,
        pderiv5_sub (f₁ := fun u => Q1 u - Q0 u) (f₂ := Q2) (hQ1.sub hQ0) hQ2 1,
        pderiv5_sub (f₁ := Q1) (f₂ := Q0) hQ1 hQ0 1] at hcongr
    have hdQ0 : pderiv5 1 Q0 w = (1 / 2 : ℝ) * pderiv5 0 (pderiv5 1 (fun u => G u B A)) w := by
      dsimp only [Q0]
      rw [pderiv5_const_mul (1 / 2 : ℝ) (hdat (contDiffOn_pderiv5_of_isOpen hOpen (hG B A).1 0)) 1,
          pderiv5_comm hOpen (hG B A).1 hw 1 0]
    have hdQ2 : pderiv5 1 Q2 w =
        (1 / 2 : ℝ) * (pderiv5 1 (fun u => (G u)⁻¹ 1 1) w * pderiv5 1 (fun u => G u B A) w +
          (G w)⁻¹ 1 1 * pderiv5 1 (pderiv5 1 (fun u => G u B A)) w) := by
      dsimp only [Q2]
      rw [pderiv5_const_mul (1 / 2 : ℝ)
            (f := fun u => (G u)⁻¹ 1 1 * pderiv5 1 (fun v => G v B A) u)
            ((hdat (hinv_m1 1 1).1).mul (hdat (contDiffOn_pderiv5_of_isOpen hOpen (hG B A).1 1))) 1,
          pderiv5_mul (f₁ := fun u => (G u)⁻¹ 1 1) (f₂ := pderiv5 1 (fun u => G u B A))
            (hdat (hinv_m1 1 1).1) (hdat (contDiffOn_pderiv5_of_isOpen hOpen (hG B A).1 1)) 1]
    dsimp only [Q1, Q3] at hcongr
    dsimp only
    rw [hcongr, hdQ0, hdQ2]
    ring
  -- 2. Every quadratic product `Γ^σ_{σ κ} Γ^κ_{B A}` and `Γ^σ_{B κ} Γ^κ_{σ A}` has order `m' + 1`:
  have hΓ_trace_m1 : ∀ σ : Fin 5,
      IsUFlatUpTo V (m' + 1) (fun w => christoffel5 G w σ σ 0) ∧
      (∀ z ∈ V, z 1 = 0 → christoffel5 G z σ σ 0 = 0) := by
    intro σ
    have hflat : IsUFlatUpTo V (m' + 1) (fun w => christoffel5 G w σ σ 0) := by
      refine hΓ_m1_when_nonsp_pair σ σ 0 ?_ ?_
      · rintro ⟨_, d, _, h0⟩; fin_cases d <;> simp [spatialIdx5] at h0
      · rintro ⟨c, ⟨_, h0⟩ | ⟨_, h0⟩⟩
        · fin_cases c <;> simp [spatialIdx5] at h0
        · exact absurd h0 (by decide)
    refine ⟨hflat, fun z hz hz1 => ?_⟩
    obtain ⟨_, hc110_raw, _, _, _, _, hccd0, _⟩ := christoffel5_collarBeltMetric5_horizon_eval D hz hz1
    have hp1_00 := pderiv5_one_collarBeltMetric5_zero_zero_eq_zero D hz.1 hz1
    dsimp only [G]
    fin_cases σ
    · change christoffel5 (collarBeltMetric5 S g) z 0 0 0 = 0
      rw [christoffel5_collarBeltMetric5_zero D hz 0 0, hp1_00, mul_zero]
    · change christoffel5 (collarBeltMetric5 S g) z 1 1 0 = 0
      rw [hc110_raw, hp1_00, mul_zero]
    · exact hccd0 0 0
    · exact hccd0 1 1
    · exact hccd0 2 2
  have hquad1 : ∀ σ κ : Fin 5,
      IsUFlatUpTo V (m' + 1) (fun w => christoffel5 G w σ σ κ * christoffel5 G w κ B A) := by
    intro σ κ
    fin_cases κ
    · exact (hΓ_trace_m1 σ).1.mul_of_flat_succ_and_zero_hor hOpen (hΓ_trace_m1 σ).2 (hΓ_m 0 B A)
    · have hswap := ((hΓ_1_cd_m1 b a).mul_of_flat_succ_and_zero_hor hOpen
        (fun z hz hz1 => (christoffel5_collarBeltMetric5_horizon_eval D hz hz1).2.2.2.2.1 b a)
        (hΓ_m σ σ 1))
      exact hswap.congr_on hOpen fun w _ => mul_comm _ _
    · have hσ : IsUFlatUpTo V (m' + 1) (fun w => christoffel5 G w σ σ 2) := by
        fin_cases σ
        · exact hΓ_m1_when_nonsp_pair 0 0 2
            (by rintro ⟨c, _, h0, _⟩; fin_cases c <;> simp [spatialIdx5] at h0)
            (by rintro ⟨c, ⟨h0, _⟩ | ⟨h0, _⟩⟩ <;> [exact absurd h0 (by decide); (fin_cases c <;> simp [spatialIdx5] at h0)])
        · exact (hΓ_1_c1_m1 0).2
        · exact hΓ_e_cd_m1 0 0 0
        · exact hΓ_e_cd_m1 1 1 0
        · exact hΓ_e_cd_m1 2 2 0
      exact hσ.mul hOpen (hΓ_e_cd_m1 0 b a)
    · have hσ : IsUFlatUpTo V (m' + 1) (fun w => christoffel5 G w σ σ 3) := by
        fin_cases σ
        · exact hΓ_m1_when_nonsp_pair 0 0 3
            (by rintro ⟨c, _, h0, _⟩; fin_cases c <;> simp [spatialIdx5] at h0)
            (by rintro ⟨c, ⟨h0, _⟩ | ⟨h0, _⟩⟩ <;> [exact absurd h0 (by decide); (fin_cases c <;> simp [spatialIdx5] at h0)])
        · exact (hΓ_1_c1_m1 1).2
        · exact hΓ_e_cd_m1 0 0 1
        · exact hΓ_e_cd_m1 1 1 1
        · exact hΓ_e_cd_m1 2 2 1
      exact hσ.mul hOpen (hΓ_e_cd_m1 1 b a)
    · have hσ : IsUFlatUpTo V (m' + 1) (fun w => christoffel5 G w σ σ 4) := by
        fin_cases σ
        · exact hΓ_m1_when_nonsp_pair 0 0 4
            (by rintro ⟨c, _, h0, _⟩; fin_cases c <;> simp [spatialIdx5] at h0)
            (by rintro ⟨c, ⟨h0, _⟩ | ⟨h0, _⟩⟩ <;> [exact absurd h0 (by decide); (fin_cases c <;> simp [spatialIdx5] at h0)])
        · exact (hΓ_1_c1_m1 2).2
        · exact hΓ_e_cd_m1 0 0 2
        · exact hΓ_e_cd_m1 1 1 2
        · exact hΓ_e_cd_m1 2 2 2
      exact hσ.mul hOpen (hΓ_e_cd_m1 2 b a)
  have hΓ_c0_m1_zero : ∀ e c : Fin 3,
      IsUFlatUpTo V (m' + 1) (fun w => christoffel5 G w (spatialIdx5 e) (spatialIdx5 c) 0) ∧
      IsUFlatUpTo V (m' + 1) (fun w => christoffel5 G w (spatialIdx5 e) 0 (spatialIdx5 c)) ∧
      (∀ z ∈ V, z 1 = 0 → christoffel5 G z (spatialIdx5 e) (spatialIdx5 c) 0 = 0) ∧
      (∀ z ∈ V, z 1 = 0 → christoffel5 G z (spatialIdx5 e) 0 (spatialIdx5 c) = 0) := by
    intro e c
    have hf1 : IsUFlatUpTo V (m' + 1)
        (fun w => christoffel5 G w (spatialIdx5 e) (spatialIdx5 c) 0) :=
      hΓ_m1_when_nonsp_pair (spatialIdx5 e) (spatialIdx5 c) 0
        (by rintro ⟨_, d, _, h0⟩; fin_cases d <;> simp [spatialIdx5] at h0)
        (by rintro ⟨_, ⟨hc1, _⟩ | ⟨_, h0⟩⟩
            · fin_cases c <;> simp [spatialIdx5] at hc1
            · exact absurd h0 (by decide))
    have hf2 := hf1.congr_on hOpen fun w hw => hΓ_symm w hw (spatialIdx5 e) (spatialIdx5 c) 0
    have hz1_fn : ∀ z ∈ V, z 1 = 0 →
        christoffel5 G z (spatialIdx5 e) (spatialIdx5 c) 0 = 0 :=
      fun z hz hz1 => (christoffel5_collarBeltMetric5_horizon_eval D hz hz1).2.2.2.2.2.2.1 e c
    refine ⟨hf1, hf2, hz1_fn, fun z hz hz1 => ?_⟩
    rw [hΓ_symm z hz (spatialIdx5 e) 0 (spatialIdx5 c), hz1_fn z hz hz1]
  have hΓ_0_c0_m1 : ∀ c : Fin 3,
      IsUFlatUpTo V (m' + 1) (fun w => christoffel5 G w 0 (spatialIdx5 c) 0) ∧
      IsUFlatUpTo V (m' + 1) (fun w => christoffel5 G w 0 0 (spatialIdx5 c)) := by
    intro c
    have hf1 : IsUFlatUpTo V (m' + 1) (fun w => christoffel5 G w 0 (spatialIdx5 c) 0) :=
      hΓ_m1_when_nonsp_pair 0 (spatialIdx5 c) 0
        (by rintro ⟨_, d, _, h0⟩; fin_cases d <;> simp [spatialIdx5] at h0)
        (by rintro ⟨_, ⟨hc1, _⟩ | ⟨_, h0⟩⟩
            · fin_cases c <;> simp [spatialIdx5] at hc1
            · exact absurd h0 (by decide))
    exact ⟨hf1, hf1.congr_on hOpen fun w hw => hΓ_symm w hw 0 (spatialIdx5 c) 0⟩
  have hΓ_1_c0_m1 : ∀ c : Fin 3,
      IsUFlatUpTo V (m' + 1) (fun w => christoffel5 G w 1 (spatialIdx5 c) 0) ∧
      IsUFlatUpTo V (m' + 1) (fun w => christoffel5 G w 1 0 (spatialIdx5 c)) := by
    intro c
    have hf1 : IsUFlatUpTo V (m' + 1) (fun w => christoffel5 G w 1 (spatialIdx5 c) 0) :=
      hΓ_m1_when_nonsp_pair 1 (spatialIdx5 c) 0
        (by rintro ⟨_, d, _, h0⟩; fin_cases d <;> simp [spatialIdx5] at h0)
        (by rintro ⟨_, ⟨hc1, _⟩ | ⟨_, h0⟩⟩
            · fin_cases c <;> simp [spatialIdx5] at hc1
            · exact absurd h0 (by decide))
    exact ⟨hf1, hf1.congr_on hOpen fun w hw => hΓ_symm w hw 1 (spatialIdx5 c) 0⟩
  have hquad2 : ∀ σ κ : Fin 5,
      IsUFlatUpTo V (m' + 1) (fun w => christoffel5 G w σ B κ * christoffel5 G w κ σ A) := by
    intro σ κ
    fin_cases σ
    · fin_cases κ
      · exact (hΓ_0_c0_m1 b).1.mul hOpen (hΓ_0_c0_m1 a).2
      · exact (hΓ_0_1c_m1 b).2.mul hOpen (hΓ_1_c0_m1 a).2
      · exact ((hΓ_c0_m1_zero 0 a).2.1.mul_of_flat_succ_and_zero_hor hOpen
          (hΓ_c0_m1_zero 0 a).2.2.2 (hΓ_m 0 B 2)).congr_on hOpen fun _ _ => mul_comm _ _
      · exact ((hΓ_c0_m1_zero 1 a).2.1.mul_of_flat_succ_and_zero_hor hOpen
          (hΓ_c0_m1_zero 1 a).2.2.2 (hΓ_m 0 B 3)).congr_on hOpen fun _ _ => mul_comm _ _
      · exact ((hΓ_c0_m1_zero 2 a).2.1.mul_of_flat_succ_and_zero_hor hOpen
          (hΓ_c0_m1_zero 2 a).2.2.2 (hΓ_m 0 B 4)).congr_on hOpen fun _ _ => mul_comm _ _
    · fin_cases κ
      · exact (hΓ_1_c0_m1 b).1.mul hOpen (hΓ_0_1c_m1 a).1
      · exact (hΓ_1_c1_m1 b).1.mul hOpen (hΓ_1_c1_m1 a).2
      · exact (hΓ_1_cd_m1 b 0).mul_of_flat_succ_and_zero_hor hOpen
          (fun z hz hz1 => (christoffel5_collarBeltMetric5_horizon_eval D hz hz1).2.2.2.2.1 b 0)
          (hΓ_m 2 1 A)
      · exact (hΓ_1_cd_m1 b 1).mul_of_flat_succ_and_zero_hor hOpen
          (fun z hz hz1 => (christoffel5_collarBeltMetric5_horizon_eval D hz hz1).2.2.2.2.1 b 1)
          (hΓ_m 3 1 A)
      · exact (hΓ_1_cd_m1 b 2).mul_of_flat_succ_and_zero_hor hOpen
          (fun z hz hz1 => (christoffel5_collarBeltMetric5_horizon_eval D hz hz1).2.2.2.2.1 b 2)
          (hΓ_m 4 1 A)
    · fin_cases κ
      · exact (hΓ_c0_m1_zero 0 b).1.mul_of_flat_succ_and_zero_hor hOpen
          (hΓ_c0_m1_zero 0 b).2.2.1 (hΓ_m 0 2 A)
      · exact ((hΓ_1_cd_m1 0 a).mul_of_flat_succ_and_zero_hor hOpen
          (fun z hz hz1 => (christoffel5_collarBeltMetric5_horizon_eval D hz hz1).2.2.2.2.1 0 a)
          (hΓ_m 2 B 1)).congr_on hOpen fun _ _ => mul_comm _ _
      · exact (hΓ_e_cd_m1 0 b 0).mul hOpen (hΓ_e_cd_m1 0 0 a)
      · exact (hΓ_e_cd_m1 0 b 1).mul hOpen (hΓ_e_cd_m1 1 0 a)
      · exact (hΓ_e_cd_m1 0 b 2).mul hOpen (hΓ_e_cd_m1 2 0 a)
    · fin_cases κ
      · exact (hΓ_c0_m1_zero 1 b).1.mul_of_flat_succ_and_zero_hor hOpen
          (hΓ_c0_m1_zero 1 b).2.2.1 (hΓ_m 0 3 A)
      · exact ((hΓ_1_cd_m1 1 a).mul_of_flat_succ_and_zero_hor hOpen
          (fun z hz hz1 => (christoffel5_collarBeltMetric5_horizon_eval D hz hz1).2.2.2.2.1 1 a)
          (hΓ_m 3 B 1)).congr_on hOpen fun _ _ => mul_comm _ _
      · exact (hΓ_e_cd_m1 1 b 0).mul hOpen (hΓ_e_cd_m1 0 1 a)
      · exact (hΓ_e_cd_m1 1 b 1).mul hOpen (hΓ_e_cd_m1 1 1 a)
      · exact (hΓ_e_cd_m1 1 b 2).mul hOpen (hΓ_e_cd_m1 2 1 a)
    · fin_cases κ
      · exact (hΓ_c0_m1_zero 2 b).1.mul_of_flat_succ_and_zero_hor hOpen
          (hΓ_c0_m1_zero 2 b).2.2.1 (hΓ_m 0 4 A)
      · exact ((hΓ_1_cd_m1 2 a).mul_of_flat_succ_and_zero_hor hOpen
          (fun z hz hz1 => (christoffel5_collarBeltMetric5_horizon_eval D hz hz1).2.2.2.2.1 2 a)
          (hΓ_m 4 B 1)).congr_on hOpen fun _ _ => mul_comm _ _
      · exact (hΓ_e_cd_m1 2 b 0).mul hOpen (hΓ_e_cd_m1 0 2 a)
      · exact (hΓ_e_cd_m1 2 b 1).mul hOpen (hΓ_e_cd_m1 1 2 a)
      · exact (hΓ_e_cd_m1 2 b 2).mul hOpen (hΓ_e_cd_m1 2 2 a)
  -- 3. Combine with `Ric_{A, B} = 0` to get `IsUFlatUpTo V (m' + 1) (pderiv5 0 (pderiv5 1 (G · B A)))`:
  have hmix_m1 : IsUFlatUpTo V (m' + 1) (pderiv5 0 (pderiv5 1 (fun w => G w B A))) := by
    have hrest : IsUFlatUpTo V (m' + 1)
        (fun w =>
          - pderiv5 B (fun u => christoffel5 G u 0 0 A) w +
          (pderiv5 1 (fun u => christoffel5 G u 1 B A) w +
            (1 / 2 : ℝ) * pderiv5 0 (pderiv5 1 (fun u => G u B A)) w) -
          pderiv5 B (fun u => christoffel5 G u 1 1 A) w +
          (∑ e : Fin 3, (pderiv5 (spatialIdx5 e)
            (fun u => christoffel5 G u (spatialIdx5 e) B A) w -
            pderiv5 B (fun u => christoffel5 G u (spatialIdx5 e) (spatialIdx5 e) A) w)) +
          (∑ σ : Fin 5, ∑ κ : Fin 5,
            (christoffel5 G w σ σ κ * christoffel5 G w κ B A -
             christoffel5 G w σ B κ * christoffel5 G w κ σ A))) := by
      have ht1 := ((hΓ_0_c0_m1 a).2.pderiv_tangential hOpen hB_ne1).neg hOpen
      have ht3 := (hΓ_1_c1_m1 a).2.pderiv_tangential hOpen hB_ne1
      have ht4 := IsUFlatUpTo.sum Finset.univ hOpen fun e _ =>
        ((hΓ_e_cd_m1 e b a).pderiv_tangential hOpen (D := spatialIdx5 e)
          (by fin_cases e <;> decide)).sub hOpen
          ((hΓ_e_cd_m1 e e a).pderiv_tangential hOpen hB_ne1)
      have ht5 := IsUFlatUpTo.sum Finset.univ hOpen fun σ _ =>
        IsUFlatUpTo.sum Finset.univ hOpen fun κ _ =>
          (hquad1 σ κ).sub hOpen (hquad2 σ κ)
      exact (((ht1.add hOpen hd1_Γ1BA_rem).sub hOpen ht3).add hOpen ht4).add hOpen ht5
    refine hrest.congr_on hOpen fun w hw => ?_
    dsimp only
    have hric0 := ricci5_collarBeltMetric5_eq_zero D hw A B
    have hd_0_BA : pderiv5 0 (fun u => christoffel5 G u 0 B A) w =
        -(1 / 2 : ℝ) * pderiv5 0 (pderiv5 1 (fun u => G u B A)) w := by
      have hev : (fun u => christoffel5 G u 0 B A) =ᶠ[𝓝 w]
          fun u => (-(1 / 2 : ℝ)) * pderiv5 1 (fun v => G v B A) u := by
        filter_upwards [hOpen.mem_nhds hw] with u hu using
          christoffel5_collarBeltMetric5_zero D hu B A
      rw [pderiv5_congr_nhds hev 0]
      exact pderiv5_const_mul (-(1 / 2 : ℝ))
        (((contDiffOn_pderiv5_of_isOpen hOpen (hG B A).1 1).contDiffAt
          (hOpen.mem_nhds hw)).differentiableAt (by simp)) 0
    unfold ricci5 Coordinate.ricci riemann5 Coordinate.riemann at hric0
    rw [Fin.sum_univ_five] at hric0
    dsimp only [G] at hd_0_BA hric0 ⊢
    rw [hd_0_BA] at hric0
    rw [Fin.sum_univ_three, Fin.sum_univ_five]
    have hs0 : spatialIdx5 0 = 2 := rfl
    have hs1 : spatialIdx5 1 = 3 := rfl
    have hs2 : spatialIdx5 2 = 4 := rfl
    rw [hs0, hs1, hs2]
    linarith
  exact upgrade_of_pderiv0_pderiv1_flat_belt5 D
    (fun w hw s => congr_fun (congr_fun (collarBeltMetric5_helixShift5 D s hw.1) B) A)
    (fun w hw => congr_fun (congr_fun (collarBeltMetric5_periodShift1 S g hw.1) B) A)
    (fun w hw => congr_fun (congr_fun (collarBeltMetric5_periodShift2 S g hw.1) B) A)
    (hG B A) hmix_m1

/-- **All-Order Diophantine-Free Belt Metric `u`-Jet Vanishing**:
for every `(Ω₁, Ω₂) ∈ ℝ² \ {(0, 0)}` and every transverse order `m : ℕ`, every component of
`collarBeltMetric5 S g` satisfies `IsUFlatUpTo (collarBeltRegSet5 S g) m`. -/
theorem collarBeltMetric5_isUFlatUpTo_all
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂) :
    ∀ (m : ℕ) (μ ν : Fin 5),
      IsUFlatUpTo (collarBeltRegSet5 S g) m (fun w => collarBeltMetric5 S g w μ ν) := by
  have hbase1 := (collingHorizonTensor3_eq_zero_and_base_uFlat1 D).2
  have hpos : ∀ m' : ℕ, ∀ μ ν : Fin 5,
      IsUFlatUpTo (collarBeltRegSet5 S g) (m' + 1)
        (fun w => collarBeltMetric5 S g w μ ν) := by
    intro m'
    induction m' with
    | zero => exact hbase1
    | succ k ih =>
      have hOpen : IsOpen (collarBeltRegSet5 S g) :=
        isOpen_collarBeltRegSet5 S D.vacuum.smooth
      have h0B := collarBelt_uFlat_step1_zero_spatial D ih
      have h00 := collarBelt_uFlat_step2_zero_zero D ih h0B
      have hAB := collarBelt_uFlat_step3_spatial_spatial D ih h0B h00
      have hone_row : ∀ ν : Fin 5,
          IsUFlatUpTo (collarBeltRegSet5 S g) (k + 2)
            (fun w => collarBeltMetric5 S g w 1 ν) := by
        intro ν
        fin_cases ν
        · exact (isUFlatUpTo_const hOpen (k + 2) 1).congr_on hOpen fun w hw =>
            (collarBeltMetric5_one_entries D hw.1).1.symm
        · exact (isUFlatUpTo_const hOpen (k + 2) 0).congr_on hOpen fun w hw =>
            (collarBeltMetric5_one_entries D hw.1).2.2.1.symm
        · exact (isUFlatUpTo_const hOpen (k + 2) 0).congr_on hOpen fun w hw =>
            ((collarBeltMetric5_one_entries D hw.1).2.2.2.1 0).symm
        · exact (isUFlatUpTo_const hOpen (k + 2) 0).congr_on hOpen fun w hw =>
            ((collarBeltMetric5_one_entries D hw.1).2.2.2.1 1).symm
        · exact (isUFlatUpTo_const hOpen (k + 2) 0).congr_on hOpen fun w hw =>
            ((collarBeltMetric5_one_entries D hw.1).2.2.2.1 2).symm
      have hone_col : ∀ μ : Fin 5,
          IsUFlatUpTo (collarBeltRegSet5 S g) (k + 2)
            (fun w => collarBeltMetric5 S g w μ 1) := by
        intro μ
        refine (hone_row μ).congr_on hOpen fun w hw => ?_
        have hsym := collarBeltMetric5_isSymm S
          (fun u hu => (D.vacuum.lorentzian u hu).isSymm) hw.1
        exact congr_fun (congr_fun hsym μ) 1
      intro μ ν
      fin_cases μ
      · fin_cases ν
        · exact h00
        · exact hone_col 0
        · exact (h0B 0).1
        · exact (h0B 1).1
        · exact (h0B 2).1
      · exact hone_row ν
      · fin_cases ν
        · exact (h0B 0).2
        · exact hone_col 2
        · exact hAB 0 0
        · exact hAB 1 0
        · exact hAB 2 0
      · fin_cases ν
        · exact (h0B 1).2
        · exact hone_col 3
        · exact hAB 0 1
        · exact hAB 1 1
        · exact hAB 2 1
      · fin_cases ν
        · exact (h0B 2).2
        · exact hone_col 4
        · exact hAB 0 2
        · exact hAB 1 2
        · exact hAB 2 2
  intro m μ ν
  cases m with
  | zero => exact (hbase1 μ ν).mono_nat (Nat.zero_le 1)
  | succ m' => exact hpos m' μ ν

/-! ### 4. Ambient All-Order `K`-Jet Vanishing and Kronecker `(Z₁, Z₂)` Jet Promotion on `H` -/

lemma lieDerivMetric5_horizonNullGen5_eq (g : Sym2Field5) (x : Vec5) (μ ν : Fin 5) :
    lieDerivMetric5 horizonNullGen5 g x μ ν = pderiv5 0 (fun z => g z μ ν) x := by
  unfold lieDerivMetric5 horizonNullGen5
  simp_rw [Fin.sum_univ_five, pderiv5_const]
  simp [basisVec5, EuclideanSpace.single]

lemma collarBeltChart5_add_u (S : CompactT2HorizonShell3) (w : Vec5) (s : ℝ) :
    collarBeltChart5 S (w + s • basisVec5 0) = collarBeltChart5 S w + s • basisVec5 0 := by
  ext μ
  fin_cases μ <;> simp [collarBeltChart5, embed4_5, mkVec5, basisVec5, EuclideanSpace.single]

lemma pderiv5_zero_comp_collarBeltChart5 (S : CompactT2HorizonShell3)
    {f : Vec5 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f S.collarDomain5)
    {w : Vec5} (hw : w ∈ collarBeltBox5 S) :
    pderiv5 0 (fun u => f (collarBeltChart5 S u)) w =
      pderiv5 0 f (collarBeltChart5 S w) := by
  have hd1 : HasDerivAt (fun t : ℝ => f (collarBeltChart5 S (w + t • basisVec5 0)))
      (pderiv5 0 (fun u => f (collarBeltChart5 S u)) w) 0 :=
    hasDerivAt_along_basis5 (isOpen_collarBeltBox5 S)
      (hf.comp (contDiffOn_collarBeltChart5 S) (mapsTo_collarBeltChart5 S)) hw 0
  have hd2 : HasDerivAt (fun t : ℝ => f (collarBeltChart5 S w + t • basisVec5 0))
      (pderiv5 0 f (collarBeltChart5 S w)) 0 :=
    hasDerivAt_along_basis5 S.isOpen_collarDomain5 hf (mapsTo_collarBeltChart5 S hw) 0
  have hfn : (fun t : ℝ => f (collarBeltChart5 S (w + t • basisVec5 0))) =
      fun t : ℝ => f (collarBeltChart5 S w + t • basisVec5 0) := by
    ext t; rw [collarBeltChart5_add_u]
  rw [hfn] at hd1
  exact hd1.unique hd2

lemma contDiffOn_jacobianMat5_entry {U : Set Vec5} (hOpen : IsOpen U) {Φ : Vec5 → Vec5}
    (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ U) (μ α : Fin 5) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun u => jacobianMat5 Φ u μ α) U :=
  contDiffOn_pderiv5_of_isOpen hOpen ((proj5CLM μ).contDiff.comp_contDiffOn hΦ) α

lemma jacobianMat5_collarBeltChart5_det_ne_zero_of_reg {S : CompactT2HorizonShell3} {g : Sym2Field5}
    {w : Vec5} (hw : w ∈ collarBeltRegSet5 S g) :
    (jacobianMat5 (collarBeltChart5 S) w).det ≠ 0 := by
  have hdet : ((jacobianMat5 (collarBeltChart5 S) w).transpose *
      g (collarBeltChart5 S w) * jacobianMat5 (collarBeltChart5 S) w).det ≠ 0 := hw.2
  rw [Matrix.det_mul] at hdet
  exact right_ne_zero_of_mul hdet

lemma proj4_rotT2_5 (θ₁ θ₂ : ℝ) (z : Vec5) :
    proj4 (rotT2_5 θ₁ θ₂ z) = rotT2_4 θ₁ θ₂ (proj4 z) := by
  ext i; fin_cases i <;> simp [rotT2_5, proj4, embed4_5, mkVec4, mkVec5]

lemma mapsTo_rotT2_5_collarDomain5 (S : CompactT2HorizonShell3) (θ₁ θ₂ : ℝ) :
    MapsTo (rotT2_5 θ₁ θ₂) S.collarDomain5 S.collarDomain5 := by
  intro z hz
  change proj4 (rotT2_5 θ₁ θ₂ z) ∈ S.U_shell
  rw [proj4_rotT2_5]
  exact S.rot_invariant_shell θ₁ θ₂ hz

lemma pderiv5_zero_jacobianMat5_collarBeltChart5 (S : CompactT2HorizonShell3)
    {w : Vec5} (hw : w ∈ collarBeltBox5 S) (μ α : Fin 5) :
    pderiv5 0 (fun u => jacobianMat5 (collarBeltChart5 S) u μ α) w = 0 := by
  have hJ_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u => jacobianMat5 (collarBeltChart5 S) u μ α) (collarBeltBox5 S) :=
    contDiffOn_jacobianMat5_entry (isOpen_collarBeltBox5 S) (contDiffOn_collarBeltChart5 S) μ α
  have hd1 : HasDerivAt
      (fun t : ℝ => jacobianMat5 (collarBeltChart5 S) (w + t • basisVec5 0) μ α)
      (pderiv5 0 (fun u => jacobianMat5 (collarBeltChart5 S) u μ α) w) 0 :=
    hasDerivAt_along_basis5 (isOpen_collarBeltBox5 S) hJ_sm hw 0
  have hconst_fn : (fun t : ℝ => jacobianMat5 (collarBeltChart5 S) (w + t • basisVec5 0) μ α) =
      fun _ : ℝ => jacobianMat5 (collarBeltChart5 S) w μ α := by
    ext t
    have hwt : w + t • basisVec5 0 ∈ collarBeltBox5 S :=
      (collarBeltBox5_add_shift
        (by simp [basisVec5, EuclideanSpace.single])
        (by simp [basisVec5, EuclideanSpace.single])).mpr hw
    rw [← jacobianMat5_comp_translate (isOpen_collarBeltBox5 S) (t • basisVec5 0)
      (contDiffOn_collarBeltChart5 S) hwt]
    change pderiv5 α (fun u => proj5CLM μ (collarBeltChart5 S (u + t • basisVec5 0))) w =
      pderiv5 α (fun u => proj5CLM μ (collarBeltChart5 S u)) w
    have hfn : (fun u => proj5CLM μ (collarBeltChart5 S (u + t • basisVec5 0))) =
        fun u => proj5CLM μ (collarBeltChart5 S u) + proj5CLM μ (t • basisVec5 0) := by
      ext u; rw [collarBeltChart5_add_u, map_add]
    have hd_u : DifferentiableAt ℝ (fun u => proj5CLM μ (collarBeltChart5 S u)) w :=
      (((proj5CLM μ).contDiff.comp_contDiffOn (contDiffOn_collarBeltChart5 S)).contDiffAt
        ((isOpen_collarBeltBox5 S).mem_nhds hw)).differentiableAt (by simp)
    rw [hfn, pderiv5_add hd_u (differentiableAt_const _) α, pderiv5_const, add_zero]
  rw [hconst_fn] at hd1
  exact hd1.unique (hasDerivAt_const (0 : ℝ) _)

lemma isHorFlatUpTo_all_pderiv5_zero_metric_comp_belt
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂) :
    ∀ (m : ℕ) (μ ν : Fin 5),
      IsHorFlatUpTo (collarBeltRegSet5 S g) m
        (fun w => pderiv5 0 (fun z => g z μ ν) (collarBeltChart5 S w)) := by
  let V := collarBeltRegSet5 S g
  let Φ := collarBeltChart5 S
  have hOpen : IsOpen V := isOpen_collarBeltRegSet5 S D.vacuum.smooth
  intro m μ ν
  have hJ_uflat : ∀ σ α : Fin 5,
      IsUFlatUpTo V m (fun w => jacobianMat5 Φ w σ α) := by
    intro σ α
    have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => jacobianMat5 Φ w σ α) V :=
      (contDiffOn_jacobianMat5_entry (isOpen_collarBeltBox5 S)
        (contDiffOn_collarBeltChart5 S) σ α).mono (fun _ h => h.1)
    exact ⟨hsm, (isHorFlatUpTo_zero V m).congr_on hOpen fun w hw =>
      (pderiv5_zero_jacobianMat5_collarBeltChart5 S hw.1 σ α).symm⟩
  have hJinv_uflat : ∀ α σ : Fin 5,
      IsUFlatUpTo V m (fun w => (jacobianMat5 Φ w)⁻¹ α σ) :=
    isUFlatUpTo_matrix_inv_entry hOpen
      (fun _ hw => jacobianMat5_collarBeltChart5_det_ne_zero_of_reg hw) hJ_uflat
  have hgΦ_uflat : IsUFlatUpTo V m (fun w => g (Φ w) μ ν) := by
    have hsum : IsUFlatUpTo V m
        (fun w => ∑ α : Fin 5, ∑ β : Fin 5,
          (jacobianMat5 Φ w)⁻¹ α μ * collarBeltMetric5 S g w α β *
            (jacobianMat5 Φ w)⁻¹ β ν) :=
      IsUFlatUpTo.sum Finset.univ hOpen fun α _ =>
        IsUFlatUpTo.sum Finset.univ hOpen fun β _ =>
          ((hJinv_uflat α μ).mul hOpen (collarBeltMetric5_isUFlatUpTo_all D m α β)).mul hOpen
            (hJinv_uflat β ν)
    refine hsum.congr_on hOpen fun w hw => ?_
    let J := jacobianMat5 Φ w
    have hJu : IsUnit J.det :=
      isUnit_iff_ne_zero.mpr (jacobianMat5_collarBeltChart5_det_ne_zero_of_reg hw)
    have hJ_mul : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hJu
    have hmat : J⁻¹.transpose * collarBeltMetric5 S g w * J⁻¹ = g (Φ w) := by
      unfold collarBeltMetric5 pullbackSym2_5
      change J⁻¹.transpose * (J.transpose * g (Φ w) * J) * J⁻¹ = g (Φ w)
      have h1 : J⁻¹.transpose * (J.transpose * g (Φ w) * J) * J⁻¹ =
          (J⁻¹.transpose * J.transpose) * g (Φ w) * (J * J⁻¹) := by
        simp only [Matrix.mul_assoc]
      rw [h1, ← Matrix.transpose_mul, hJ_mul, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    have hentry := congr_fun (congr_fun hmat μ) ν
    rw [← hentry, Coordinate.pullback_entry]
    exact Finset.sum_congr rfl fun α _ =>
      Finset.sum_congr rfl fun β _ => by ring
  exact hgΦ_uflat.2.congr_on hOpen fun w hw =>
    pderiv5_zero_comp_collarBeltChart5 S (D.vacuum.smooth μ ν) hw.1

lemma pderiv5_comp_collarBeltChart5_eq (S : CompactT2HorizonShell3)
    {f : Vec5 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f S.collarDomain5)
    {w : Vec5} (hw : w ∈ collarBeltBox5 S) (α : Fin 5) :
    pderiv5 α (fun u => f (collarBeltChart5 S u)) w =
      ∑ σ : Fin 5, jacobianMat5 (collarBeltChart5 S) w σ α *
        pderiv5 σ f (collarBeltChart5 S w) := by
  let Φ := collarBeltChart5 S
  have hdf : DifferentiableAt ℝ f (Φ w) :=
    (hf.contDiffAt (S.isOpen_collarDomain5.mem_nhds (mapsTo_collarBeltChart5 S hw))).differentiableAt
      (by simp)
  have hdΦ : DifferentiableAt ℝ Φ w :=
    ((contDiffOn_collarBeltChart5 S).contDiffAt
      ((isOpen_collarBeltBox5 S).mem_nhds hw)).differentiableAt (by simp)
  have hcomp : pderiv5 α (fun u => f (Φ u)) w =
      (fderiv ℝ f (Φ w)) ((fderiv ℝ Φ w) (basisVec5 α)) := by
    unfold pderiv5 Coordinate.partialAlong
    change (fderiv ℝ (f ∘ Φ) w) (basisVec5 α) = _
    rw [(hdf.hasFDerivAt.comp w hdΦ.hasFDerivAt).fderiv]
    rfl
  have hv_coord : ∀ σ : Fin 5,
      ((fderiv ℝ Φ w) (basisVec5 α)) σ = jacobianMat5 Φ w σ α := by
    intro σ
    unfold jacobianMat5 Coordinate.jacobian Coordinate.partialAlong
    change ((fderiv ℝ Φ w) (basisVec5 α)) σ =
      (fderiv ℝ (proj5CLM σ ∘ Φ) w) (basisVec5 α)
    rw [((proj5CLM σ).hasFDerivAt.comp w hdΦ.hasFDerivAt).fderiv]
    rfl
  rw [hcomp, vec5_eq_sum_basis ((fderiv ℝ Φ w) (basisVec5 α)), map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_smul, smul_eq_mul, hv_coord σ]
  rfl

lemma matrix_inv_cancel_linear_sum (J : Matrix (Fin 5) (Fin 5) ℝ) (hdet : J.det ≠ 0)
    (v : Fin 5 → ℝ) (τ : Fin 5) :
    (∑ α : Fin 5, J⁻¹ α τ * ∑ σ : Fin 5, J σ α * v σ) = v τ := by
  have hJ_mul : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.mpr hdet)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  trans (∑ σ : Fin 5, (J * J⁻¹) σ τ * v σ)
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun α _ => by ring
  · rw [hJ_mul]
    simp [Matrix.one_apply]

lemma isHorFlatUpTo_all_pderiv5_comp_belt
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂)
    {f : Vec5 → ℝ} (hf_sm : ContDiffOn ℝ (⊤ : ℕ∞) f S.collarDomain5)
    (hf_flat : ∀ m : ℕ, IsHorFlatUpTo (collarBeltRegSet5 S g) m
      (fun w => f (collarBeltChart5 S w)))
    (τ : Fin 5) :
    ∀ m : ℕ, IsHorFlatUpTo (collarBeltRegSet5 S g) m
      (fun w => pderiv5 τ f (collarBeltChart5 S w)) := by
  let V := collarBeltRegSet5 S g
  let Φ := collarBeltChart5 S
  have hOpen : IsOpen V := isOpen_collarBeltRegSet5 S D.vacuum.smooth
  have hJ_sm : ∀ σ α : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => jacobianMat5 Φ w σ α) V :=
    fun σ α => (contDiffOn_jacobianMat5_entry (isOpen_collarBeltBox5 S)
      (contDiffOn_collarBeltChart5 S) σ α).mono (fun _ h => h.1)
  have hJinv_sm : ∀ α σ : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => (jacobianMat5 Φ w)⁻¹ α σ) V :=
    fun α σ => Coordinate.smooth_inv hJ_sm
      (fun _ hw => jacobianMat5_collarBeltChart5_det_ne_zero_of_reg hw) α σ
  intro m
  have hd_flat : ∀ α : Fin 5, IsHorFlatUpTo V m (pderiv5 α (fun u => f (Φ u))) := by
    intro α
    by_cases hα : α = 1
    · subst hα; exact (hf_flat (m + 1)).pderiv_one hOpen
    · exact (hf_flat m).pderiv_tangential hOpen hα
  have hsum : IsHorFlatUpTo V m
      (fun w => ∑ α : Fin 5, (jacobianMat5 Φ w)⁻¹ α τ * pderiv5 α (fun u => f (Φ u)) w) :=
    IsHorFlatUpTo.sum Finset.univ hOpen fun α _ =>
      (hd_flat α).mul_smooth_left hOpen (hJinv_sm α τ)
  refine hsum.congr_on hOpen fun w hw => ?_
  refine (Finset.sum_congr rfl fun α _ => by
    rw [pderiv5_comp_collarBeltChart5_eq S hf_sm hw.1]).trans ?_
  exact matrix_inv_cancel_linear_sum (jacobianMat5 Φ w)
    (jacobianMat5_collarBeltChart5_det_ne_zero_of_reg hw)
    (fun σ => pderiv5 σ f (Φ w)) τ

/-- **All-Order Diophantine-Free Ambient `ℒ_K g` Horizon Jet Vanishing**:
without real analyticity or any Diophantine hypothesis on `(Ω₁, Ω₂)`, every ambient partial
derivative `iterPderiv5 L (lieDerivMetric5 horizonNullGen5 g · μ ν)` vanishes identically on the
entire compact-section horizon `S.horizonSet5` (including the axis poles `y = ±1`). -/
theorem ambient_lieDeriv_K_jet_zero_on_horizon
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂) :
    ∀ x ∈ S.horizonSet5, ∀ μ ν : Fin 5, ∀ L : List (Fin 5),
      iterPderiv5 L (fun z => lieDerivMetric5 horizonNullGen5 g z μ ν) x = 0 := by
  have hOpenDom : IsOpen S.collarDomain5 := S.isOpen_collarDomain5
  have hbelt_all : ∀ (μ ν : Fin 5) (L : List (Fin 5)) (m : ℕ),
      IsHorFlatUpTo (collarBeltRegSet5 S g) m
        (fun w => iterPderiv5 L (pderiv5 0 (fun z => g z μ ν)) (collarBeltChart5 S w)) := by
    intro μ ν L
    induction L with
    | nil => exact fun m => isHorFlatUpTo_all_pderiv5_zero_metric_comp_belt D m μ ν
    | cons τ L' ih =>
      have hsm_L' : ContDiffOn ℝ (⊤ : ℕ∞)
          (iterPderiv5 L' (pderiv5 0 (fun z => g z μ ν))) S.collarDomain5 :=
        contDiffOn_iterPderiv5 hOpenDom
          (contDiffOn_pderiv5_of_isOpen hOpenDom (D.vacuum.smooth μ ν) 0) L'
      exact isHorFlatUpTo_all_pderiv5_comp_belt D hsm_L' ih τ
  intro x ⟨hx_shell, hxr0⟩ μ ν L
  have hfn_eq : (fun z => lieDerivMetric5 horizonNullGen5 g z μ ν) =
      pderiv5 0 (fun z => g z μ ν) := by
    ext z; exact lieDerivMetric5_horizonNullGen5_eq g z μ ν
  rw [hfn_eq]
  let F : Vec5 → ℝ := iterPderiv5 L (pderiv5 0 (fun z => g z μ ν))
  have hF_cont : ContinuousOn F S.collarDomain5 :=
    (contDiffOn_iterPderiv5 hOpenDom
      (contDiffOn_pderiv5_of_isOpen hOpenDom (D.vacuum.smooth μ ν) 0) L).continuousOn
  obtain ⟨y, hy_Icc, θ₁, _, θ₂, _, hch_q⟩ := S.chart_surj_section (proj4 x) hx_shell hxr0
  let γ_t : ℝ → Vec5 := fun t => embed4_5 (x 0) (S.chart ((1 - t) * y) θ₁ θ₂)
  have hγ0 : γ_t 0 = x := by
    dsimp [γ_t]; rw [sub_zero, one_mul, hch_q, embed4_5_proj4]
  have hγ_cont : Continuous γ_t :=
    contDiff_embed4_5.continuous.comp
      (continuous_const.prodMk
        (S.cont_chart.comp
          (((continuous_const.sub continuous_id).mul continuous_const).prodMk
            (continuous_const.prodMk continuous_const))))
  have hlim : Tendsto (F ∘ γ_t) (𝓝[>] (0 : ℝ)) (𝓝 (F x)) := by
    have hx_dom : x ∈ S.collarDomain5 := hx_shell
    have hcAt : ContinuousAt F (γ_t 0) := by
      rw [hγ0]; exact hF_cont.continuousAt (hOpenDom.mem_nhds hx_dom)
    simpa [hγ0] using (hcAt.comp hγ_cont.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have hr0_bounds : (0 : ℝ) ∈ Ioo (-S.r₀) S.r₀ := ⟨neg_lt_zero.mpr S.hr₀, S.hr₀⟩
  have hev_zero : (F ∘ γ_t) =ᶠ[𝓝[>] (0 : ℝ)] fun _ => (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    have hy_t : (1 - t) * y ∈ Ioo (-1 : ℝ) 1 := by
      have habs : |y| ≤ 1 := abs_le.mpr hy_Icc
      refine abs_lt.mp ?_
      rw [abs_mul, abs_of_pos (by linarith [ht.2] : 0 < 1 - t)]
      calc
        (1 - t) * |y| ≤ (1 - t) * 1 := mul_le_mul_of_nonneg_left habs (by linarith [ht.2])
        _ < 1 := by linarith [ht.1]
    let z_t := mkVec5 (x 0) 0 ((1 - t) * y) θ₁ θ₂
    have hz_box : z_t ∈ collarBeltBox5 S :=
      ⟨by simpa [z_t] using hr0_bounds, hy_t⟩
    have hz1 : z_t 1 = 0 := by simp [z_t, mkVec5]
    have hz_reg : z_t ∈ collarBeltRegSet5 S g := horizon_mem_collarBeltRegSet5 D hz_box hz1
    have hΦ_t : collarBeltChart5 S z_t = γ_t t := by simp [collarBeltChart5, z_t, γ_t]
    rw [Function.comp_apply, ← hΦ_t]
    exact (hbelt_all μ ν L 0).2 [] (by simp) z_t hz_reg hz1
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev_zero.symm)

/-- All-order ambient jet constancy of `g` along `u` on `S.horizonSet5`. -/
lemma iterPderiv5_metric_add_u_on_horizon
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂)
    {y₀ : Vec5} (hy₀ : y₀ ∈ S.horizonSet5) (s : ℝ) (ρ τ : Fin 5) (N : List (Fin 5)) :
    iterPderiv5 N (fun z => g z ρ τ) (y₀ + s • basisVec5 0) =
      iterPderiv5 N (fun z => g z ρ τ) y₀ := by
  have hOpenDom : IsOpen S.collarDomain5 := S.isOpen_collarDomain5
  have hN_sm : ContDiffOn ℝ (⊤ : ℕ∞) (iterPderiv5 N (fun z => g z ρ τ)) S.collarDomain5 :=
    contDiffOn_iterPderiv5 hOpenDom (D.vacuum.smooth ρ τ) N
  have hy_t : ∀ t : ℝ, y₀ + t • basisVec5 0 ∈ S.horizonSet5 := fun t => by
    have hpr : proj4 (y₀ + t • basisVec5 0) = proj4 y₀ := by
      ext i; fin_cases i <;> simp [proj4, mkVec4, basisVec5, EuclideanSpace.single]
    simpa [CompactT2HorizonShell3.horizonSet5, hpr] using hy₀
  let φ : ℝ → ℝ := fun t => iterPderiv5 N (fun z => g z ρ τ) (y₀ + t • basisVec5 0)
  have hd0 : ∀ t : ℝ, HasDerivAt φ 0 t := by
    intro t
    have hdf : DifferentiableAt ℝ (iterPderiv5 N (fun z => g z ρ τ)) (y₀ + t • basisVec5 0) :=
      (hN_sm.contDiffAt (hOpenDom.mem_nhds (hy_t t).1)).differentiableAt (by simp)
    have hγ : HasDerivAt (fun r : ℝ => y₀ + r • basisVec5 0) (basisVec5 0) t := by
      have h1 := (hasDerivAt_id t).smul_const (basisVec5 0)
      rw [one_smul] at h1
      simpa using h1.const_add y₀
    have hc : HasDerivAt φ (pderiv5 0 (iterPderiv5 N (fun z => g z ρ τ)) (y₀ + t • basisVec5 0)) t :=
      hdf.hasFDerivAt.comp_hasDerivAt t hγ
    have hz : pderiv5 0 (iterPderiv5 N (fun z => g z ρ τ)) (y₀ + t • basisVec5 0) = 0 := by
      change iterPderiv5 (0 :: N) (fun z => g z ρ τ) (y₀ + t • basisVec5 0) = 0
      rw [iterPderiv5_perm hOpenDom (D.vacuum.smooth ρ τ)
        (List.perm_append_singleton 0 N).symm (hy_t t).1,
        iterPderiv5_append]
      have hK := ambient_lieDeriv_K_jet_zero_on_horizon D (y₀ + t • basisVec5 0) (hy_t t) ρ τ N
      have hfn : (fun z => lieDerivMetric5 horizonNullGen5 g z ρ τ) =
          pderiv5 0 (fun z => g z ρ τ) := by
        ext z; exact lieDerivMetric5_horizonNullGen5_eq g z ρ τ
      rwa [hfn] at hK
    rwa [hz] at hc
  have hconst := is_const_of_deriv_eq_zero
    (fun t => (hd0 t).differentiableAt) (fun t => (hd0 t).deriv) s 0
  simpa [φ] using hconst

/-- Explicit constant `5 × 5` rotation matrix of `rotT2_5 θ₁ θ₂` on `ℝ⁵`. -/
def rotT2Matrix5 (θ₁ θ₂ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, 0, 0, 0, 0;
     0, Real.cos θ₁, -Real.sin θ₁, 0, 0;
     0, Real.sin θ₁, Real.cos θ₁, 0, 0;
     0, 0, 0, Real.cos θ₂, -Real.sin θ₂;
     0, 0, 0, Real.sin θ₂, Real.cos θ₂]

lemma jacobianMat5_rotT2_5_eq_matrix (θ₁ θ₂ : ℝ) (x : Vec5) :
    jacobianMat5 (rotT2_5 θ₁ θ₂) x = rotT2Matrix5 θ₁ θ₂ := by
  simpa [rotT2Matrix5, mul_one] using jacobianMat5_rotT2_5_eq θ₁ θ₂ 1 x

/-- Recursive jet pushforward of a scalar field under the constant linear orthogonal map
`rotT2_5 θ₁ θ₂`. -/
def rotJetSum5 (θ₁ θ₂ : ℝ) : List (Fin 5) → (Vec5 → ℝ) → Vec5 → ℝ
  | [], h, y => h y
  | α :: L, h, y => ∑ σ : Fin 5, rotT2Matrix5 θ₁ θ₂ σ α * pderiv5 σ (rotJetSum5 θ₁ θ₂ L h) y

lemma contDiff_rotT2Matrix5_entry (ρ α : Fin 5) :
    ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ × ℝ => rotT2Matrix5 θ.1 θ.2 ρ α) := by
  fin_cases ρ <;> fin_cases α <;>
    simp only [rotT2Matrix5, Matrix.of_apply, Matrix.vecCons]
  all_goals
    first
    | exact contDiff_const
    | exact Real.contDiff_cos.comp contDiff_fst
    | exact Real.contDiff_sin.comp contDiff_fst
    | exact (Real.contDiff_sin.comp contDiff_fst).neg
    | exact Real.contDiff_cos.comp contDiff_snd
    | exact Real.contDiff_sin.comp contDiff_snd
    | exact (Real.contDiff_sin.comp contDiff_snd).neg

lemma contDiffOn_rotJetSum5 (S : CompactT2HorizonShell3) (θ₁ θ₂ : ℝ) :
    ∀ (L : List (Fin 5)) {h : Vec5 → ℝ},
      ContDiffOn ℝ (⊤ : ℕ∞) h S.collarDomain5 →
      ContDiffOn ℝ (⊤ : ℕ∞) (rotJetSum5 θ₁ θ₂ L h) S.collarDomain5
  | [], _, hh => hh
  | _α :: L, _, hh =>
    ContDiffOn.sum fun σ _ =>
      contDiffOn_const.mul
        (contDiffOn_pderiv5_of_isOpen S.isOpen_collarDomain5
          (contDiffOn_rotJetSum5 S θ₁ θ₂ L hh) σ)

lemma iterPderiv5_comp_rotT2_5_eq (S : CompactT2HorizonShell3) (θ₁ θ₂ : ℝ)
    {h : Vec5 → ℝ} (hh : ContDiffOn ℝ (⊤ : ℕ∞) h S.collarDomain5) :
    ∀ (L : List (Fin 5)) {x : Vec5}, x ∈ S.collarDomain5 →
      iterPderiv5 L (fun z => h (rotT2_5 θ₁ θ₂ z)) x =
        rotJetSum5 θ₁ θ₂ L h (rotT2_5 θ₁ θ₂ x)
  | [], _, _ => rfl
  | α :: L, x, hx => by
    have hOpen : IsOpen S.collarDomain5 := S.isOpen_collarDomain5
    have hmaps : MapsTo (rotT2_5 θ₁ θ₂) S.collarDomain5 S.collarDomain5 :=
      mapsTo_rotT2_5_collarDomain5 S θ₁ θ₂
    have hev : iterPderiv5 L (fun z => h (rotT2_5 θ₁ θ₂ z)) =ᶠ[𝓝 x]
        fun z => rotJetSum5 θ₁ θ₂ L h (rotT2_5 θ₁ θ₂ z) := by
      filter_upwards [hOpen.mem_nhds hx] with z hz using
        iterPderiv5_comp_rotT2_5_eq S θ₁ θ₂ hh L hz
    simp only [iterPderiv5]
    rw [pderiv5_congr_nhds hev α]
    let F := rotJetSum5 θ₁ θ₂ L h
    have hF_sm : ContDiffOn ℝ (⊤ : ℕ∞) F S.collarDomain5 :=
      contDiffOn_rotJetSum5 S θ₁ θ₂ L hh
    have hdF : DifferentiableAt ℝ F (rotT2_5 θ₁ θ₂ x) :=
      (hF_sm.contDiffAt (hOpen.mem_nhds (hmaps hx))).differentiableAt (by simp)
    have hdr : DifferentiableAt ℝ (rotT2_5 θ₁ θ₂) x :=
      ((contDiff_rotT2_5.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).contDiffAt).differentiableAt
        (by simp)
    have hcomp : pderiv5 α (fun z => F (rotT2_5 θ₁ θ₂ z)) x =
        (fderiv ℝ F (rotT2_5 θ₁ θ₂ x)) ((fderiv ℝ (rotT2_5 θ₁ θ₂) x) (basisVec5 α)) := by
      unfold pderiv5 Coordinate.partialAlong
      change (fderiv ℝ (F ∘ rotT2_5 θ₁ θ₂) x) (basisVec5 α) = _
      rw [(hdF.hasFDerivAt.comp x hdr.hasFDerivAt).fderiv]
      rfl
    have hv_coord : ∀ σ : Fin 5,
        ((fderiv ℝ (rotT2_5 θ₁ θ₂) x) (basisVec5 α)) σ = rotT2Matrix5 θ₁ θ₂ σ α := by
      intro σ
      rw [← jacobianMat5_rotT2_5_eq_matrix θ₁ θ₂ x]
      unfold jacobianMat5 Coordinate.jacobian Coordinate.partialAlong
      change ((fderiv ℝ (rotT2_5 θ₁ θ₂) x) (basisVec5 α)) σ =
        (fderiv ℝ (proj5CLM σ ∘ rotT2_5 θ₁ θ₂) x) (basisVec5 α)
      rw [((proj5CLM σ).hasFDerivAt.comp x hdr.hasFDerivAt).fderiv]
      rfl
    rw [hcomp, vec5_eq_sum_basis ((fderiv ℝ (rotT2_5 θ₁ θ₂) x) (basisVec5 α)), map_sum]
    change ∑ σ : Fin 5, _ = ∑ σ : Fin 5, rotT2Matrix5 θ₁ θ₂ σ α * pderiv5 σ F (rotT2_5 θ₁ θ₂ x)
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_smul, smul_eq_mul, hv_coord σ]
    rfl

lemma rotJetSum5_congr_jets (S : CompactT2HorizonShell3) (θ₁ θ₂ : ℝ)
    {h₁ h₂ : Vec5 → ℝ}
    (hh₁ : ContDiffOn ℝ (⊤ : ℕ∞) h₁ S.collarDomain5)
    (hh₂ : ContDiffOn ℝ (⊤ : ℕ∞) h₂ S.collarDomain5)
    {y₀ : Vec5} (hy₀ : y₀ ∈ S.collarDomain5)
    (hjets : ∀ N : List (Fin 5), iterPderiv5 N h₁ y₀ = iterPderiv5 N h₂ y₀) :
    ∀ (L M : List (Fin 5)),
      iterPderiv5 M (rotJetSum5 θ₁ θ₂ L h₁) y₀ =
        iterPderiv5 M (rotJetSum5 θ₁ θ₂ L h₂) y₀
  | [], M => hjets M
  | α :: L, M => by
    have hOpen : IsOpen S.collarDomain5 := S.isOpen_collarDomain5
    have hF1 := contDiffOn_rotJetSum5 S θ₁ θ₂ L hh₁
    have hF2 := contDiffOn_rotJetSum5 S θ₁ θ₂ L hh₂
    change iterPderiv5 M (fun y => ∑ σ : Fin 5,
        rotT2Matrix5 θ₁ θ₂ σ α * pderiv5 σ (rotJetSum5 θ₁ θ₂ L h₁) y) y₀ =
      iterPderiv5 M (fun y => ∑ σ : Fin 5,
        rotT2Matrix5 θ₁ θ₂ σ α * pderiv5 σ (rotJetSum5 θ₁ θ₂ L h₂) y) y₀
    rw [iterPderiv5_sum Finset.univ hOpen
          (fun σ _ => contDiffOn_const.mul (contDiffOn_pderiv5_of_isOpen hOpen hF1 σ)) M hy₀,
        iterPderiv5_sum Finset.univ hOpen
          (fun σ _ => contDiffOn_const.mul (contDiffOn_pderiv5_of_isOpen hOpen hF2 σ)) M hy₀]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [iterPderiv5_const_mul hOpen _ (contDiffOn_pderiv5_of_isOpen hOpen hF1 σ) M hy₀,
        iterPderiv5_const_mul hOpen _ (contDiffOn_pderiv5_of_isOpen hOpen hF2 σ) M hy₀]
    have hrw1 : iterPderiv5 M (pderiv5 σ (rotJetSum5 θ₁ θ₂ L h₁)) y₀ =
        iterPderiv5 (M ++ [σ]) (rotJetSum5 θ₁ θ₂ L h₁) y₀ := by
      rw [iterPderiv5_append]; rfl
    have hrw2 : iterPderiv5 M (pderiv5 σ (rotJetSum5 θ₁ θ₂ L h₂)) y₀ =
        iterPderiv5 (M ++ [σ]) (rotJetSum5 θ₁ θ₂ L h₂) y₀ := by
      rw [iterPderiv5_append]; rfl
    rw [hrw1, hrw2, rotJetSum5_congr_jets S θ₁ θ₂ hh₁ hh₂ hy₀ hjets L (M ++ [σ])]

/-- Parametric coordinate basis on `ℝ × Vec5` for commuting `∂_t` (`none`) with `∂_{x, α}` (`some α`). -/
def paramBasis5 : Option (Fin 5) → ℝ × Vec5
  | none => (1, 0)
  | some α => (0, basisVec5 α)

lemma partialAlong_paramBasis5_some {P : ℝ × Vec5 → ℝ} {t : ℝ} {x : Vec5}
    (hd : DifferentiableAt ℝ P (t, x)) (α : Fin 5) :
    Coordinate.partialAlong paramBasis5 (some α) P (t, x) =
      pderiv5 α (fun z => P (t, z)) x := by
  unfold pderiv5 Coordinate.partialAlong paramBasis5
  have hinj : HasFDerivAt (fun z : Vec5 => (t, z))
      (ContinuousLinearMap.inr ℝ ℝ Vec5) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  change (fderiv ℝ P (t, x)) (0, basisVec5 α) =
    (fderiv ℝ (P ∘ fun z : Vec5 => (t, z)) x) (basisVec5 α)
  rw [(hd.hasFDerivAt.comp x hinj).fderiv]
  rfl

lemma hasDerivAt_partialAlong_paramBasis5_none {P : ℝ × Vec5 → ℝ} {t : ℝ} {x : Vec5}
    (hd : DifferentiableAt ℝ P (t, x)) :
    HasDerivAt (fun s : ℝ => P (s, x))
      (Coordinate.partialAlong paramBasis5 none P (t, x)) t := by
  have hγ : HasDerivAt (fun s : ℝ => (s, x)) (1, (0 : Vec5)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact hd.hasFDerivAt.comp_hasDerivAt t hγ

lemma contDiffOn_and_partial_none_iterPderiv5 {V : Set Vec5} (hOpen : IsOpen V)
    {P : ℝ × Vec5 → ℝ} (hP : ContDiffOn ℝ (⊤ : ℕ∞) P (Set.univ ×ˢ V)) :
    ∀ L : List (Fin 5),
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec5 => iterPderiv5 L (fun z => P (p.1, z)) p.2) (Set.univ ×ˢ V) ∧
      ∀ (t : ℝ), ∀ x ∈ V,
        Coordinate.partialAlong paramBasis5 none
          (fun p : ℝ × Vec5 => iterPderiv5 L (fun z => P (p.1, z)) p.2) (t, x) =
        iterPderiv5 L (fun z => Coordinate.partialAlong paramBasis5 none P (t, z)) x
  | [] => ⟨hP, fun _ _ _ => rfl⟩
  | α :: L' => by
    have hOpenW : IsOpen ((Set.univ : Set ℝ) ×ˢ V) := isOpen_univ.prod hOpen
    obtain ⟨hQ_sm, hQ_comm⟩ := contDiffOn_and_partial_none_iterPderiv5 hOpen hP L'
    let Q : ℝ × Vec5 → ℝ := fun p => iterPderiv5 L' (fun z => P (p.1, z)) p.2
    have heq_Q : ∀ p ∈ Set.univ ×ˢ V,
        iterPderiv5 (α :: L') (fun z => P (p.1, z)) p.2 =
          Coordinate.partialAlong paramBasis5 (some α) Q p := by
      rintro ⟨t, x⟩ hp
      have hdQ : DifferentiableAt ℝ Q (t, x) :=
        (hQ_sm.contDiffAt (hOpenW.mem_nhds hp)).differentiableAt (by simp)
      exact (partialAlong_paramBasis5_some hdQ α).symm
    have hQα_sm : ContDiffOn ℝ (⊤ : ℕ∞)
        (Coordinate.partialAlong paramBasis5 (some α) Q) (Set.univ ×ˢ V) :=
      (hQ_sm.fderiv_of_isOpen hOpenW (by simp)).clm_apply
        (contDiffOn_const (c := paramBasis5 (some α)))
    refine ⟨hQα_sm.congr fun p hp => heq_Q p hp, fun t x hx => ?_⟩
    have hmem : (t, x) ∈ (Set.univ : Set ℝ) ×ˢ V := ⟨trivial, hx⟩
    have hev1 : (fun p : ℝ × Vec5 => iterPderiv5 (α :: L') (fun z => P (p.1, z)) p.2) =ᶠ[𝓝 (t, x)]
        Coordinate.partialAlong paramBasis5 (some α) Q := by
      filter_upwards [hOpenW.mem_nhds hmem] with p hp using heq_Q p hp
    have hcongr1 : Coordinate.partialAlong paramBasis5 none
        (fun p : ℝ × Vec5 => iterPderiv5 (α :: L') (fun z => P (p.1, z)) p.2) (t, x) =
        Coordinate.partialAlong paramBasis5 none
          (Coordinate.partialAlong paramBasis5 (some α) Q) (t, x) :=
      partialAlong_congr_nhds paramBasis5 hev1 none
    rw [hcongr1, Coordinate.partial_comm paramBasis5 hOpenW hQ_sm hmem none (some α)]
    have hQn_sm : ContDiffOn ℝ (⊤ : ℕ∞)
        (Coordinate.partialAlong paramBasis5 none Q) ((Set.univ : Set ℝ) ×ˢ V) :=
      (hQ_sm.fderiv_of_isOpen hOpenW (by simp)).clm_apply
        (contDiffOn_const (c := paramBasis5 none))
    have hdQn : DifferentiableAt ℝ (Coordinate.partialAlong paramBasis5 none Q) (t, x) :=
      (hQn_sm.contDiffAt (hOpenW.mem_nhds hmem)).differentiableAt (by simp)
    rw [partialAlong_paramBasis5_some hdQn α]
    have hev2 : (fun z => Coordinate.partialAlong paramBasis5 none Q (t, z)) =ᶠ[𝓝 x]
        iterPderiv5 L' (fun z => Coordinate.partialAlong paramBasis5 none P (t, z)) := by
      filter_upwards [hOpen.mem_nhds hx] with z hz using hQ_comm t z hz
    simpa [iterPderiv5] using pderiv5_congr_nhds hev2 α

lemma contDiffOn_two_param_iterPderiv5 {V : Set Vec5} (hOpen : IsOpen V)
    {P : (ℝ × ℝ) × Vec5 → ℝ} (hP : ContDiffOn ℝ (⊤ : ℕ∞) P (Set.univ ×ˢ V)) :
    ∀ L : List (Fin 5),
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : (ℝ × ℝ) × Vec5 => iterPderiv5 L (fun z => P (p.1, z)) p.2) (Set.univ ×ˢ V)
  | [] => hP
  | α :: L' => by
    have hOpenW : IsOpen ((Set.univ : Set (ℝ × ℝ)) ×ˢ V) := isOpen_univ.prod hOpen
    have hQ_sm := contDiffOn_two_param_iterPderiv5 hOpen hP L'
    let Q : (ℝ × ℝ) × Vec5 → ℝ := fun p => iterPderiv5 L' (fun z => P (p.1, z)) p.2
    have hQα_sm : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : (ℝ × ℝ) × Vec5 => (fderiv ℝ Q p) ((0 : ℝ × ℝ), basisVec5 α))
        (Set.univ ×ˢ V) :=
      (hQ_sm.fderiv_of_isOpen hOpenW (by simp)).clm_apply
        (contDiffOn_const (c := ((0 : ℝ × ℝ), basisVec5 α)))
    refine hQα_sm.congr fun ⟨θ, x⟩ hp => ?_
    have hdQ : DifferentiableAt ℝ Q (θ, x) :=
      (hQ_sm.contDiffAt (hOpenW.mem_nhds hp)).differentiableAt (by simp)
    have hinj : HasFDerivAt (fun z : Vec5 => (θ, z))
        (ContinuousLinearMap.inr ℝ (ℝ × ℝ) Vec5) x :=
      (hasFDerivAt_const θ x).prodMk (hasFDerivAt_id x)
    simp only [iterPderiv5, pderiv5, Coordinate.partialAlong]
    change (fderiv ℝ (Q ∘ fun z : Vec5 => (θ, z)) x) (basisVec5 α) =
      (fderiv ℝ Q (θ, x)) ((0 : ℝ × ℝ), basisVec5 α)
    rw [(hdQ.hasFDerivAt.comp x hinj).fderiv]
    rfl

lemma hasDerivAt_pullbackSym2_rotT2_5_zero (S : CompactT2HorizonShell3) {g : Sym2Field5}
    (hg : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) S.collarDomain5)
    (c₁ c₂ : ℝ) {x : Vec5} (hx : x ∈ S.collarDomain5) (μ ν : Fin 5) :
    HasDerivAt (fun t : ℝ => pullbackSym2_5 (rotT2_5 (c₁ * t) (c₂ * t)) g x μ ν)
      (lieDerivMetric5 (fun z => c₁ • torusGen1_5 z + c₂ • torusGen2_5 z) g x μ ν) 0 := by
  let X : VecField5 := fun z => c₁ • torusGen1_5 z + c₂ • torusGen2_5 z
  have hcos : ∀ c : ℝ, HasDerivAt (fun h : ℝ => Real.cos (c * h)) 0 0 := fun c => by
    have h1 := (Real.hasDerivAt_cos (c * 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul c)
    convert h1 using 1
    · ext h; rfl
    · simp
  have hsin : ∀ c : ℝ, HasDerivAt (fun h : ℝ => Real.sin (c * h)) c 0 := fun c => by
    have h1 := (Real.hasDerivAt_sin (c * 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul c)
    convert h1 using 1
    · ext h; rfl
    · simp
  have hrot_deriv : HasDerivAt (fun t : ℝ => rotT2_5 (c₁ * t) (c₂ * t) x) (X x) 0 := by
    refine hasDerivAt_vec5_of_coords fun σ => ?_
    fin_cases σ
    · change HasDerivAt (fun _ : ℝ => x 0) (c₁ * 0 + c₂ * 0) 0
      simpa using hasDerivAt_const (0 : ℝ) (x 0)
    · change HasDerivAt (fun t : ℝ => Real.cos (c₁ * t) * x 1 - Real.sin (c₁ * t) * x 2)
        (c₁ * (-x 2) + c₂ * 0) 0
      convert ((hcos c₁).mul_const (x 1)).sub ((hsin c₁).mul_const (x 2)) using 1; ring
    · change HasDerivAt (fun t : ℝ => Real.sin (c₁ * t) * x 1 + Real.cos (c₁ * t) * x 2)
        (c₁ * (x 1) + c₂ * 0) 0
      convert ((hsin c₁).mul_const (x 1)).add ((hcos c₁).mul_const (x 2)) using 1; ring
    · change HasDerivAt (fun t : ℝ => Real.cos (c₂ * t) * x 3 - Real.sin (c₂ * t) * x 4)
        (c₁ * 0 + c₂ * (-x 4)) 0
      convert ((hcos c₂).mul_const (x 3)).sub ((hsin c₂).mul_const (x 4)) using 1; ring
    · change HasDerivAt (fun t : ℝ => Real.sin (c₂ * t) * x 3 + Real.cos (c₂ * t) * x 4)
        (c₁ * 0 + c₂ * (x 3)) 0
      convert ((hsin c₂).mul_const (x 3)).add ((hcos c₂).mul_const (x 4)) using 1; ring
  have hpt : rotT2_5 (c₁ * 0) (c₂ * 0) x = x := by simp [rotT2_5_zero]
  have hg_deriv : ∀ ρ τ : Fin 5,
      HasDerivAt (fun t : ℝ => g (rotT2_5 (c₁ * t) (c₂ * t) x) ρ τ)
        (∑ σ : Fin 5, X x σ * pderiv5 σ (fun z => g z ρ τ) x) 0 := by
    intro ρ τ
    have hdg : DifferentiableAt ℝ (fun z => g z ρ τ) (rotT2_5 (c₁ * 0) (c₂ * 0) x) := by
      rw [hpt]
      exact ((hg ρ τ).contDiffAt (S.isOpen_collarDomain5.mem_nhds hx)).differentiableAt (by simp)
    have hc := hasDerivAt_comp_vec5 (f := fun z => g z ρ τ)
      (γ := fun t => rotT2_5 (c₁ * t) (c₂ * t) x) (v := X x) (t := 0) hdg hrot_deriv
    rw [hpt] at hc
    exact hc
  have hJ0 : jacobianMat5 (rotT2_5 (c₁ * 0) (c₂ * 0)) x = 1 := by
    rw [jacobianMat5_rotT2_5_eq c₁ c₂ 0 x]
    ext σ α; fin_cases σ <;> fin_cases α <;> simp
  have hfn : (fun t : ℝ => pullbackSym2_5 (rotT2_5 (c₁ * t) (c₂ * t)) g x μ ν) =
      fun t : ℝ => ∑ ρ : Fin 5, ∑ τ : Fin 5,
        g (rotT2_5 (c₁ * t) (c₂ * t) x) ρ τ *
          jacobianMat5 (rotT2_5 (c₁ * t) (c₂ * t)) x ρ μ *
          jacobianMat5 (rotT2_5 (c₁ * t) (c₂ * t)) x τ ν := by
    ext t
    unfold pullbackSym2_5
    exact Coordinate.pullback_entry (g (rotT2_5 (c₁ * t) (c₂ * t) x))
      (jacobianMat5 (rotT2_5 (c₁ * t) (c₂ * t)) x) μ ν
  rw [hfn]
  have hsum_d : HasDerivAt
      (fun t : ℝ => ∑ ρ : Fin 5, ∑ τ : Fin 5,
        g (rotT2_5 (c₁ * t) (c₂ * t) x) ρ τ *
          jacobianMat5 (rotT2_5 (c₁ * t) (c₂ * t)) x ρ μ *
          jacobianMat5 (rotT2_5 (c₁ * t) (c₂ * t)) x τ ν)
      (∑ ρ : Fin 5, ∑ τ : Fin 5,
        (((∑ σ : Fin 5, X x σ * pderiv5 σ (fun z => g z ρ τ) x) *
            (1 : Matrix (Fin 5) (Fin 5) ℝ) ρ μ +
          g x ρ τ * pderiv5 μ (fun z => X z ρ) x) *
            (1 : Matrix (Fin 5) (Fin 5) ℝ) τ ν +
          (g x ρ τ * (1 : Matrix (Fin 5) (Fin 5) ℝ) ρ μ) *
            pderiv5 ν (fun z => X z τ) x)) 0 := by
    refine HasDerivAt.fun_sum fun ρ _ => HasDerivAt.fun_sum fun τ _ => ?_
    have hd1 := hg_deriv ρ τ
    have hd2 : HasDerivAt (fun h => jacobianMat5 (rotT2_5 (c₁ * h) (c₂ * h)) x ρ μ)
        (pderiv5 μ (fun z => X z ρ) x) 0 := hasDerivAt_jacobian_rotT2_5_zero c₁ c₂ x ρ μ
    have hd3 : HasDerivAt (fun h => jacobianMat5 (rotT2_5 (c₁ * h) (c₂ * h)) x τ ν)
        (pderiv5 ν (fun z => X z τ) x) 0 := hasDerivAt_jacobian_rotT2_5_zero c₁ c₂ x τ ν
    have h12 := hd1.fun_mul hd2
    have h123 := h12.fun_mul hd3
    rw [hpt, hJ0] at h123
    exact h123
  have hval :
      (∑ ρ : Fin 5, ∑ τ : Fin 5,
        (((∑ σ : Fin 5, X x σ * pderiv5 σ (fun z => g z ρ τ) x) *
            (1 : Matrix (Fin 5) (Fin 5) ℝ) ρ μ +
          g x ρ τ * pderiv5 μ (fun z => X z ρ) x) *
            (1 : Matrix (Fin 5) (Fin 5) ℝ) τ ν +
          (g x ρ τ * (1 : Matrix (Fin 5) (Fin 5) ℝ) ρ μ) *
            pderiv5 ν (fun z => X z τ) x)) =
      lieDerivMetric5 X g x μ ν := by
    let A : Fin 5 → Fin 5 → ℝ := fun ρ τ => ∑ σ : Fin 5, X x σ * pderiv5 σ (fun z => g z ρ τ) x
    let B : Fin 5 → Fin 5 → ℝ := fun α ρ => pderiv5 α (fun z => X z ρ) x
    change (∑ ρ : Fin 5, ∑ τ : Fin 5,
        ((A ρ τ * (1 : Matrix (Fin 5) (Fin 5) ℝ) ρ μ + g x ρ τ * B μ ρ) *
            (1 : Matrix (Fin 5) (Fin 5) ℝ) τ ν +
          (g x ρ τ * (1 : Matrix (Fin 5) (Fin 5) ℝ) ρ μ) * B ν τ)) =
      A μ ν + (∑ σ : Fin 5, g x σ ν * B μ σ) + (∑ σ : Fin 5, g x μ σ * B ν σ)
    have hsplit :
        (∑ ρ : Fin 5, ∑ τ : Fin 5,
          ((A ρ τ * (1 : Matrix (Fin 5) (Fin 5) ℝ) ρ μ + g x ρ τ * B μ ρ) *
              (1 : Matrix (Fin 5) (Fin 5) ℝ) τ ν +
            (g x ρ τ * (1 : Matrix (Fin 5) (Fin 5) ℝ) ρ μ) * B ν τ)) =
        (∑ ρ : Fin 5, ∑ τ : Fin 5,
            (if ρ = μ then (if τ = ν then A ρ τ else 0) else 0)) +
          (∑ ρ : Fin 5, ∑ τ : Fin 5, (if τ = ν then g x ρ τ * B μ ρ else 0)) +
          (∑ ρ : Fin 5, ∑ τ : Fin 5, (if ρ = μ then g x ρ τ * B ν τ else 0)) := by
      simp_rw [add_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun τ _ => ?_
      simp only [Matrix.one_apply]
      by_cases hρ : ρ = μ <;> by_cases hτ : τ = ν <;> simp [hρ, hτ]
    rw [hsplit]
    simp
  rwa [hval] at hsum_d

/-- **Irrational-Ratio Kronecker All-Order `(Z₁, Z₂)` Ambient Horizon Jet Promotion**:
whenever `Ω₁ ≠ 0` and `Irrational (Ω₂ / Ω₁)` (including arbitrary transcendental Liouville ratios),
Kronecker `T²` density promotes `IsKillingField5 T g` + all-order horizon `K`-jet vanishing to
all-order ambient horizon jet vanishing of **both** `ℒ_{Z₁} g` and `ℒ_{Z₂} g` across all of
`S.horizonSet5`. -/
theorem ambient_lieDeriv_Z1_Z2_jet_zero_on_horizon_of_irrational
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂)
    (hΩ₁ : Ω₁ ≠ 0) (hIrr : Irrational (Ω₂ / Ω₁)) :
    ∀ x₀ ∈ S.horizonSet5, ∀ μ ν : Fin 5, ∀ L : List (Fin 5),
      iterPderiv5 L (fun z => lieDerivMetric5 torusGen1_5 g z μ ν) x₀ = 0 ∧
      iterPderiv5 L (fun z => lieDerivMetric5 torusGen2_5 g z μ ν) x₀ = 0 := by
  have hOpenDom : IsOpen S.collarDomain5 := S.isOpen_collarDomain5
  have hcomb : ∀ (c₁ c₂ : ℝ), ∀ x₀ ∈ S.horizonSet5, ∀ μ ν : Fin 5, ∀ L : List (Fin 5),
      iterPderiv5 L
        (fun z => lieDerivMetric5 (fun u => c₁ • torusGen1_5 u + c₂ • torusGen2_5 u) g z μ ν) x₀ = 0 := by
    intro c₁ c₂ x₀ hx₀ μ ν L
    let F : ℝ → ℝ → ℝ := fun θ₁ θ₂ =>
      iterPderiv5 L (fun z => pullbackSym2_5 (rotT2_5 θ₁ θ₂) g z μ ν) x₀
    -- 1. Smoothness (hence continuity) of `Function.uncurry F`:
    let P₂ : (ℝ × ℝ) × Vec5 → ℝ := fun p =>
      pullbackSym2_5 (rotT2_5 p.1.1 p.1.2) g p.2 μ ν
    have hP₂_sm : ContDiffOn ℝ (⊤ : ℕ∞) P₂ (Set.univ ×ˢ S.collarDomain5) := by
      have hfn : P₂ = fun p : (ℝ × ℝ) × Vec5 =>
          ∑ ρ : Fin 5, ∑ τ : Fin 5,
            g (rotT2_5 p.1.1 p.1.2 p.2) ρ τ *
              rotT2Matrix5 p.1.1 p.1.2 ρ μ *
              rotT2Matrix5 p.1.1 p.1.2 τ ν := by
        ext p
        dsimp only [P₂]
        unfold pullbackSym2_5
        rw [Coordinate.pullback_entry, jacobianMat5_rotT2_5_eq_matrix]
      rw [hfn]
      have hrot_map : MapsTo (fun p : (ℝ × ℝ) × Vec5 => rotT2_5 p.1.1 p.1.2 p.2)
          ((Set.univ : Set (ℝ × ℝ)) ×ˢ S.collarDomain5) S.collarDomain5 := by
        rintro ⟨⟨θ₁, θ₂⟩, z⟩ ⟨_, hz⟩
        exact mapsTo_rotT2_5_collarDomain5 S θ₁ θ₂ hz
      have hrot_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × Vec5 => rotT2_5 p.1.1 p.1.2 p.2) :=
        contDiff_rotT2_5.comp
          ((contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))
      have hg_comp : ∀ ρ τ : Fin 5,
          ContDiffOn ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × Vec5 => g (rotT2_5 p.1.1 p.1.2 p.2) ρ τ)
            ((Set.univ : Set (ℝ × ℝ)) ×ˢ S.collarDomain5) :=
        fun ρ τ => (D.vacuum.smooth ρ τ).comp hrot_sm.contDiffOn hrot_map
      have hR_comp : ∀ ρ α : Fin 5,
          ContDiffOn ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × Vec5 => rotT2Matrix5 p.1.1 p.1.2 ρ α)
            ((Set.univ : Set (ℝ × ℝ)) ×ˢ S.collarDomain5) :=
        fun ρ α => ((contDiff_rotT2Matrix5_entry ρ α).comp contDiff_fst).contDiffOn
      exact ContDiffOn.sum fun ρ _ => ContDiffOn.sum fun τ _ =>
        ((hg_comp ρ τ).mul (hR_comp ρ μ)).mul (hR_comp τ ν)
    have hPL_sm := contDiffOn_two_param_iterPderiv5 hOpenDom hP₂_sm L
    have hF_cont : Continuous (Function.uncurry F) := by
      have hinj_cont : Continuous (fun θ : ℝ × ℝ => (θ, x₀)) :=
        continuous_id.prodMk continuous_const
      have hmaps_x0 : MapsTo (fun θ : ℝ × ℝ => (θ, x₀))
          (Set.univ : Set (ℝ × ℝ)) ((Set.univ : Set (ℝ × ℝ)) ×ˢ S.collarDomain5) :=
        fun _ _ => ⟨trivial, hx₀.1⟩
      have hcomp_eq : Function.uncurry F =
          (fun p : (ℝ × ℝ) × Vec5 => iterPderiv5 L (fun z => P₂ (p.1, z)) p.2) ∘
            (fun θ : ℝ × ℝ => (θ, x₀)) := rfl
      rw [hcomp_eq]
      exact continuousOn_univ.mp (hPL_sm.continuousOn.comp hinj_cont.continuousOn hmaps_x0)
    -- 2. `(2π, 2π)`-periodicity of `F`:
    have hF_per1 : ∀ θ₁ θ₂ : ℝ, F (θ₁ + 2 * Real.pi) θ₂ = F θ₁ θ₂ := by
      intro θ₁ θ₂
      have hr : rotT2_5 (θ₁ + 2 * Real.pi) θ₂ = rotT2_5 θ₁ θ₂ := by
        funext z; simp [rotT2_5, rotT2_4, Real.cos_add_two_pi, Real.sin_add_two_pi]
      dsimp [F]; rw [hr]
    have hF_per2 : ∀ θ₁ θ₂ : ℝ, F θ₁ (θ₂ + 2 * Real.pi) = F θ₁ θ₂ := by
      intro θ₁ θ₂
      have hr : rotT2_5 θ₁ (θ₂ + 2 * Real.pi) = rotT2_5 θ₁ θ₂ := by
        funext z; simp [rotT2_5, rotT2_4, Real.cos_add_two_pi, Real.sin_add_two_pi]
      dsimp [F]; rw [hr]
    -- 3. Orbit constancy `F (s * Ω₁) (s * Ω₂) = F 0 0`:
    have hF_orb : ∀ s : ℝ, F (s * Ω₁) (s * Ω₂) = F 0 0 := by
      intro s
      have hiso := pullbackSym2_5_stationaryFlow5_eq S hOpenDom D.vacuum.smooth D.killing_T s
      have hpb_eq : ∀ z ∈ S.collarDomain5,
          g z μ ν = pullbackSym2_5 (rotT2_5 (s * Ω₁) (s * Ω₂))
            (fun y => g (y + s • basisVec5 0)) z μ ν := by
        intro z hz
        rw [← congr_fun (congr_fun (hiso z hz) μ) ν]
        unfold pullbackSym2_5
        rw [jacobianMat5_stationaryFlow5_eq Ω₁ Ω₂ s z]
        have hm : Ω₁ * s = s * Ω₁ ∧ Ω₂ * s = s * Ω₂ := ⟨mul_comm _ _, mul_comm _ _⟩
        rw [hm.1, hm.2]
        have hfl : stationaryFlow5 Ω₁ Ω₂ s z =
            rotT2_5 (s * Ω₁) (s * Ω₂) z + s • basisVec5 0 := by
          ext σ
          fin_cases σ <;> simp [stationaryFlow5, rotT2_5, embed4_5, mkVec5, basisVec5, EuclideanSpace.single]
        rw [hfl]
      have hF00 : F 0 0 = iterPderiv5 L (fun z => g z μ ν) x₀ := by
        dsimp [F]
        refine iterPderiv5_congr_nhds L ?_
        filter_upwards [hOpenDom.mem_nhds hx₀.1] with z _
        have hJ0 : jacobianMat5 (rotT2_5 0 0) z = 1 := by
          rw [jacobianMat5_rotT2_5_eq_matrix 0 0 z]
          ext σ α; fin_cases σ <;> fin_cases α <;> simp [rotT2Matrix5]
        unfold pullbackSym2_5
        rw [hJ0, rotT2_5_zero]; simp
      rw [hF00]
      have hev_pb : (fun z => g z μ ν) =ᶠ[𝓝 x₀]
          fun z => pullbackSym2_5 (rotT2_5 (s * Ω₁) (s * Ω₂))
            (fun y => g (y + s • basisVec5 0)) z μ ν := by
        filter_upwards [hOpenDom.mem_nhds hx₀.1] with z hz using hpb_eq z hz
      rw [iterPderiv5_congr_nhds L hev_pb]
      -- Compare `g (· + s • basisVec5 0)` and `g` after `rotT2_5 (s * Ω₁) (s * Ω₂)`:
      let y₀ := rotT2_5 (s * Ω₁) (s * Ω₂) x₀
      have hy₀_hor : y₀ ∈ S.horizonSet5 := by
        refine ⟨mapsTo_rotT2_5_collarDomain5 S (s * Ω₁) (s * Ω₂) hx₀.1, ?_⟩
        rw [proj4_rotT2_5, S.rot_invariant_r (s * Ω₁) (s * Ω₂) (proj4 x₀) hx₀.1, hx₀.2]
      have hg_sh_sm : ∀ ρ τ : Fin 5,
          ContDiffOn ℝ (⊤ : ℕ∞) (fun y => g (y + s • basisVec5 0) ρ τ) S.collarDomain5 := by
        intro ρ τ
        have hm : MapsTo (fun y : Vec5 => y + s • basisVec5 0) S.collarDomain5 S.collarDomain5 := by
          intro y hy
          have hpr : proj4 (y + s • basisVec5 0) = proj4 y := by
            ext i; fin_cases i <;> simp [proj4, mkVec4, basisVec5, EuclideanSpace.single]
          change proj4 (y + s • basisVec5 0) ∈ S.U_shell
          rwa [hpr]
        exact (D.vacuum.smooth ρ τ).comp (contDiff_id.add contDiff_const).contDiffOn hm
      have hexp : ∀ (T : Sym2Field5),
          (∀ ρ τ : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => T y ρ τ) S.collarDomain5) →
          iterPderiv5 L (fun z => pullbackSym2_5 (rotT2_5 (s * Ω₁) (s * Ω₂)) T z μ ν) x₀ =
          ∑ ρ : Fin 5, ∑ τ : Fin 5,
            (rotT2Matrix5 (s * Ω₁) (s * Ω₂) ρ μ * rotT2Matrix5 (s * Ω₁) (s * Ω₂) τ ν) *
              rotJetSum5 (s * Ω₁) (s * Ω₂) L (fun y => T y ρ τ) y₀ := by
        intro T hT
        have hrot_map : MapsTo (rotT2_5 (s * Ω₁) (s * Ω₂)) S.collarDomain5 S.collarDomain5 :=
          mapsTo_rotT2_5_collarDomain5 S (s * Ω₁) (s * Ω₂)
        have hrot_sm : ContDiff ℝ (⊤ : ℕ∞) (rotT2_5 (s * Ω₁) (s * Ω₂)) :=
          contDiff_rotT2_5.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
        have hTr : ∀ ρ τ : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞)
            (fun z => T (rotT2_5 (s * Ω₁) (s * Ω₂) z) ρ τ) S.collarDomain5 :=
          fun ρ τ => (hT ρ τ).comp hrot_sm.contDiffOn hrot_map
        have hfn : (fun z => pullbackSym2_5 (rotT2_5 (s * Ω₁) (s * Ω₂)) T z μ ν) =
            fun z => ∑ ρ : Fin 5, ∑ τ : Fin 5,
              (rotT2Matrix5 (s * Ω₁) (s * Ω₂) ρ μ * rotT2Matrix5 (s * Ω₁) (s * Ω₂) τ ν) *
                T (rotT2_5 (s * Ω₁) (s * Ω₂) z) ρ τ := by
          ext z
          unfold pullbackSym2_5
          rw [Coordinate.pullback_entry, jacobianMat5_rotT2_5_eq_matrix]
          exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun τ _ => by ring
        rw [hfn,
            iterPderiv5_sum Finset.univ hOpenDom
              (fun ρ _ => ContDiffOn.sum fun τ _ => contDiffOn_const.mul (hTr ρ τ)) L hx₀.1]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [iterPderiv5_sum Finset.univ hOpenDom
              (fun τ _ => contDiffOn_const.mul (hTr ρ τ)) L hx₀.1]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [iterPderiv5_const_mul hOpenDom _ (hTr ρ τ) L hx₀.1,
            iterPderiv5_comp_rotT2_5_eq S (s * Ω₁) (s * Ω₂) (hT ρ τ) L hx₀.1]
      rw [hexp (fun y => g (y + s • basisVec5 0)) hg_sh_sm]
      dsimp [F]
      rw [hexp g D.vacuum.smooth]
      refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun τ _ => ?_
      congr 1
      refine (rotJetSum5_congr_jets S (s * Ω₁) (s * Ω₂) (hg_sh_sm ρ τ) (D.vacuum.smooth ρ τ)
        hy₀_hor.1 (fun N => ?_) L []).symm
      have hys_dom : y₀ + s • basisVec5 0 ∈ S.collarDomain5 := by
        have hpr : proj4 (y₀ + s • basisVec5 0) = proj4 y₀ := by
          ext i; fin_cases i <;> simp [proj4, mkVec4, basisVec5, EuclideanSpace.single]
        change proj4 (y₀ + s • basisVec5 0) ∈ S.U_shell
        rw [hpr]; exact hy₀_hor.1
      rw [iterPderiv5_comp_translate hOpenDom (s • basisVec5 0) (D.vacuum.smooth ρ τ) N hys_dom]
      exact iterPderiv5_metric_add_u_on_horizon D hy₀_hor s ρ τ N
    -- 4. Kronecker density implies `F θ₁ θ₂ = F 0 0` for all `(θ₁, θ₂) ∈ ℝ²`:
    have hF_const : ∀ θ₁ θ₂ : ℝ, F θ₁ θ₂ = F 0 0 :=
      constant_on_torus2_of_orbit_const hΩ₁ hIrr hF_cont hF_per1 hF_per2 hF_orb
    -- 5. Differentiate `t ↦ F (c₁ * t) (c₂ * t)` at `t = 0`:
    have hOpenW1 : IsOpen ((Set.univ : Set ℝ) ×ˢ S.collarDomain5) := isOpen_univ.prod hOpenDom
    let P₁ : ℝ × Vec5 → ℝ := fun p => P₂ ((c₁ * p.1, c₂ * p.1), p.2)
    have hP₁_sm : ContDiffOn ℝ (⊤ : ℕ∞) P₁ ((Set.univ : Set ℝ) ×ˢ S.collarDomain5) :=
      hP₂_sm.comp
        (((contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_fst)).prodMk
          contDiff_snd).contDiffOn
        (fun ⟨_, z⟩ ⟨_, hz⟩ => ⟨trivial, hz⟩)
    obtain ⟨hP₁L_sm, hP₁L_comm⟩ := contDiffOn_and_partial_none_iterPderiv5 hOpenDom hP₁_sm L
    have hd_F_zero : HasDerivAt (fun t : ℝ => F (c₁ * t) (c₂ * t)) 0 0 := by
      have hfn : (fun t : ℝ => F (c₁ * t) (c₂ * t)) = fun _ => F 0 0 :=
        funext fun t => hF_const (c₁ * t) (c₂ * t)
      rw [hfn]; exact hasDerivAt_const (0 : ℝ) (F 0 0)
    have hd_F_actual : HasDerivAt (fun t : ℝ => F (c₁ * t) (c₂ * t))
        (Coordinate.partialAlong paramBasis5 none
          (fun p : ℝ × Vec5 => iterPderiv5 L (fun z => P₁ (p.1, z)) p.2) (0, x₀)) 0 := by
      have hmem0 : ((0 : ℝ), x₀) ∈ (Set.univ : Set ℝ) ×ˢ S.collarDomain5 := ⟨trivial, hx₀.1⟩
      have hd_at : DifferentiableAt ℝ
          (fun p : ℝ × Vec5 => iterPderiv5 L (fun z => P₁ (p.1, z)) p.2) (0, x₀) :=
        (hP₁L_sm.contDiffAt (hOpenW1.mem_nhds hmem0)).differentiableAt (by simp)
      exact hasDerivAt_partialAlong_paramBasis5_none hd_at
    have hzero_lhs : Coordinate.partialAlong paramBasis5 none
        (fun p : ℝ × Vec5 => iterPderiv5 L (fun z => P₁ (p.1, z)) p.2) (0, x₀) = 0 :=
      hd_F_actual.unique hd_F_zero
    rw [hP₁L_comm 0 x₀ hx₀.1] at hzero_lhs
    have hev_lie : (fun z => Coordinate.partialAlong paramBasis5 none P₁ (0, z)) =ᶠ[𝓝 x₀]
        fun z => lieDerivMetric5 (fun u => c₁ • torusGen1_5 u + c₂ • torusGen2_5 u) g z μ ν := by
      filter_upwards [hOpenDom.mem_nhds hx₀.1] with z hz
      have hmemz : ((0 : ℝ), z) ∈ (Set.univ : Set ℝ) ×ˢ S.collarDomain5 := ⟨trivial, hz⟩
      have hdP₁ : DifferentiableAt ℝ P₁ (0, z) :=
        (hP₁_sm.contDiffAt (hOpenW1.mem_nhds hmemz)).differentiableAt (by simp)
      exact (hasDerivAt_partialAlong_paramBasis5_none hdP₁).unique
        (hasDerivAt_pullbackSym2_rotT2_5_zero S D.vacuum.smooth c₁ c₂ hz μ ν)
    rw [← iterPderiv5_congr_nhds L hev_lie]
    exact hzero_lhs
  intro x₀ hx₀ μ ν L
  constructor
  · have h1 := hcomb 1 0 x₀ hx₀ μ ν L
    have hfn : (fun u : Vec5 => (1 : ℝ) • torusGen1_5 u + (0 : ℝ) • torusGen2_5 u) = torusGen1_5 := by
      ext u σ; simp
    rwa [hfn] at h1
  · have h2 := hcomb 0 1 x₀ hx₀ μ ν L
    have hfn : (fun u : Vec5 => (0 : ℝ) • torusGen1_5 u + (1 : ℝ) • torusGen2_5 u) = torusGen2_5 := by
      ext u σ; simp
    rwa [hfn] at h2

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
