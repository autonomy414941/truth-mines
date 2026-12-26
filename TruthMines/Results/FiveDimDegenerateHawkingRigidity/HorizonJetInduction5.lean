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

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
