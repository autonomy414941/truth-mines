/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.Lorentzian.CoordinatePartialJets
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Transverse-order flatness of smooth coordinate jets

Uniform coordinate-word calculus on Euclidean spaces, with any designated
normal coordinate and any designated generator direction. Vanishing of the
pure normal jets implies all jets with the corresponding bound on normal
occurrences. The product order rules include the two order-lifting estimates
used in the vacuum horizon jet inductions. The four- and five-dimensional
applications specialize these same estimates to their actual coordinates.
-/

@[expose] public noncomputable section

open Filter Set Finset
open scoped ContDiff Topology

namespace TruthMines.Core.Geometry.Lorentzian.Coordinate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "basis" => (fun i : ι => EuclideanSpace.single i (1 : ℝ))
local notation "pd" => partialAlong basis
local notation "jet" => iterPartialAlong basis
local notation "smooth_partial" => contDiffOn_partialAlong basis
local notation "smooth_jet" => contDiffOn_iterPartialAlong basis
local notation "jet_append" => iterPartialAlong_append basis
local notation "jet_congr" => iterPartialAlong_congr_nhds basis
local notation "jet_perm" => iterPartialAlong_perm basis
local notation "jet_add" => iterPartialAlong_add basis
local notation "jet_neg" => iterPartialAlong_neg basis
local notation "jet_const_mul" => iterPartialAlong_const_mul basis
local notation "jet_sum" => iterPartialAlong_sum basis
local notation "jet_cons_mul" => iterPartialAlong_cons_mul basis
local notation "pd_add" => partialAlong_add basis
local notation "pd_mul" => partialAlong_mul basis
local notation "pd_const" => partialAlong_const basis
local notation "pd_sum" => partialAlong_sum basis
local notation "pd_congr" => partialAlong_congr_nhds basis

private theorem jet_zero (L : List ι) (x : E) :
    jet L (fun _ => (0 : ℝ)) x = 0 := by
  simp [iterPartialAlong_const]

private theorem pd_const_mul (c : ℝ) {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (i : ι) :
    pd i (fun w => c * f w) x = c * pd i f x := by
  rw [pd_mul (differentiableAt_const c) hf, pd_const, zero_mul, zero_add]

variable {r : ι}

/-- Flatness through a given normal order, allowing arbitrarily many
tangential partial derivatives. -/
def IsTransverseFlatUpTo (r : ι) (V : Set E) (m : ℕ) (f : E → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f V ∧
  ∀ L : List ι, L.count r ≤ m →
    ∀ z ∈ V, z r = 0 → jet L f z = 0

/-- Flatness of the actual generator derivative through a given
normal order. -/
def IsGeneratorFlatUpTo (r d : ι) (V : Set E) (m : ℕ) (f : E → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f V ∧ IsTransverseFlatUpTo r V m (pd d f)

lemma partial_tangential_zero {V : Set E} (hV : IsOpen V)
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f V) {c : ℝ}
    (hconst : ∀ w ∈ V, w r = 0 → f w = c)
    {z : E} (hz : z ∈ V) (hzr : z r = 0) {i : ι} (hi : i ≠ r) :
    pd i f z = 0 := by
  let γ : ℝ → E := fun t => z + t • basis i
  have hγ : HasDerivAt γ (basis i) 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const (basis i)).const_add z
  have hd : HasDerivAt (f ∘ γ) (pd i f z) 0 := by
    have hf' : DifferentiableAt ℝ f z := (hf.contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp)
    have hγz : γ 0 = z := by simp [γ]
    have hf'' : DifferentiableAt ℝ f (γ 0) := by simpa [hγz] using hf'
    simpa [hγz, partialAlong, Function.comp_def] using hf''.hasFDerivAt.comp_hasDerivAt 0 hγ
  have hev : (f ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun _ => c := by
    have hc : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hmem : {t : ℝ | γ t ∈ V} ∈ 𝓝 (0 : ℝ) :=
      hc.continuousAt.preimage_mem_nhds (by simpa [γ] using hV.mem_nhds hz)
    filter_upwards [hmem] with t ht
    apply hconst _ ht
    simp [γ, hzr, Ne.symm hi]
  exact hd.unique ((hasDerivAt_const (0 : ℝ) c).congr_of_eventuallyEq hev)

omit [Fintype ι] in
private lemma list_perm_tangential_append_normal (L : List (ι)) :
    ∃ L_tang : List (ι),
      (∀ c ∈ L_tang, c ≠ r) ∧ L.Perm (L_tang ++ List.replicate (L.count r) r) := by
  induction L with
  | nil => exact ⟨[], fun _ h => absurd h (List.not_mem_nil), List.Perm.nil⟩
  | cons μ L' ih =>
    rcases ih with ⟨L_tang, htang, hperm⟩
    by_cases hμ : μ = r
    · subst μ
      refine ⟨L_tang, htang, ?_⟩
      have hcnt : ((r : ι) :: L').count r = L'.count r + 1 := by simp
      rw [hcnt, List.replicate_succ]
      exact (hperm.cons r).trans List.perm_middle.symm
    · refine ⟨μ :: L_tang, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact hμ
        · exact htang c hc'
      · have hcnt : (μ :: L').count r = L'.count r := by simp [hμ]
        rw [hcnt, List.cons_append]
        exact hperm.cons μ

lemma isTransverseFlatUpTo_of_replicate {V : Set E} (hOpen : IsOpen V)
    {m : ℕ} {f : E → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f V)
    (hrep : ∀ k ≤ m, ∀ z ∈ V, z r = 0 → jet (List.replicate k r) f z = 0) :
    IsTransverseFlatUpTo r V m f := by
  refine ⟨hf, fun L hL z hz hz1 => ?_⟩
  rcases list_perm_tangential_append_normal L with ⟨L_tang, htang, hperm⟩
  rw [jet_perm hOpen hf hperm hz, jet_append]
  let h_base := jet (List.replicate (L.count r) r) f
  have hbase_sm : ContDiffOn ℝ (⊤ : ℕ∞) h_base V := smooth_jet hOpen hf _
  have hbase_zero : ∀ w ∈ V, w r = 0 → h_base w = 0 :=
    fun w hw hw1 => hrep (L.count r) hL w hw hw1
  have hstep : ∀ Lt : List (ι), (∀ c ∈ Lt, c ≠ r) →
      ∀ w ∈ V, w r = 0 → jet Lt h_base w = 0 := by
    intro Lt
    induction Lt with
    | nil => exact fun _ w hw hw1 => hbase_zero w hw hw1
    | cons D Lt' ih =>
      intro hD_all w hw hw1
      have hD : D ≠ r := hD_all D (List.mem_cons_self ..)
      have hLt' : ∀ c ∈ Lt', c ≠ r := fun c hc => hD_all c (List.mem_cons_of_mem D hc)
      exact partial_tangential_zero hOpen
        (smooth_jet hOpen hbase_sm Lt')
        (ih hLt') hw hw1 hD
  exact hstep L_tang htang z hz hz1

lemma IsTransverseFlatUpTo.mono_nat {V : Set E} {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂)
    {f : E → ℝ} (hf : IsTransverseFlatUpTo r V m₂ f) :
    IsTransverseFlatUpTo r V m₁ f :=
  ⟨hf.1, fun L hL z hz hz1 => hf.2 L (le_trans hL hle) z hz hz1⟩

lemma IsTransverseFlatUpTo.congr_on {V : Set E} (hOpen : IsOpen V) {m : ℕ}
    {f₁ f₂ : E → ℝ} (hf₁ : IsTransverseFlatUpTo r V m f₁) (heq : EqOn f₁ f₂ V) :
    IsTransverseFlatUpTo r V m f₂ := by
  refine ⟨hf₁.1.congr heq.symm, fun L hL z hz hz1 => ?_⟩
  have hev : f₂ =ᶠ[𝓝 z] f₁ := by
    filter_upwards [hOpen.mem_nhds hz] with w hw using (heq hw).symm
  rw [jet_congr L hev]
  exact hf₁.2 L hL z hz hz1

lemma isTransverseFlatUpTo_zero (V : Set E) (m : ℕ) :
    IsTransverseFlatUpTo r V m (fun _ => (0 : ℝ)) :=
  ⟨contDiffOn_const, fun L _ z _ _ => jet_zero L z⟩

lemma IsTransverseFlatUpTo.add {V : Set E} (hOpen : IsOpen V) {m : ℕ}
    {f₁ f₂ : E → ℝ} (h₁ : IsTransverseFlatUpTo r V m f₁) (h₂ : IsTransverseFlatUpTo r V m f₂) :
    IsTransverseFlatUpTo r V m (fun w => f₁ w + f₂ w) := by
  refine ⟨h₁.1.add h₂.1, fun L hL z hz hz1 => ?_⟩
  rw [jet_add hOpen h₁.1 h₂.1 L hz, h₁.2 L hL z hz hz1, h₂.2 L hL z hz hz1, add_zero]

lemma IsTransverseFlatUpTo.neg {V : Set E} (hOpen : IsOpen V) {m : ℕ}
    {f : E → ℝ} (hf : IsTransverseFlatUpTo r V m f) :
    IsTransverseFlatUpTo r V m (fun w => -f w) := by
  refine ⟨hf.1.neg, fun L hL z hz hz1 => ?_⟩
  rw [jet_neg hOpen hf.1 L hz, hf.2 L hL z hz hz1, neg_zero]

lemma IsTransverseFlatUpTo.const_mul {V : Set E} (hOpen : IsOpen V) (c : ℝ) {m : ℕ}
    {f : E → ℝ} (hf : IsTransverseFlatUpTo r V m f) :
    IsTransverseFlatUpTo r V m (fun w => c * f w) := by
  refine ⟨contDiffOn_const.mul hf.1, fun L hL z hz hz1 => ?_⟩
  rw [jet_const_mul hOpen c hf.1 L hz, hf.2 L hL z hz hz1, mul_zero]

lemma IsTransverseFlatUpTo.sum {κ : Type*} (s : Finset κ) {V : Set E} (hOpen : IsOpen V)
    {m : ℕ} {f : κ → E → ℝ} (hf : ∀ i ∈ s, IsTransverseFlatUpTo r V m (f i)) :
    IsTransverseFlatUpTo r V m (fun w => ∑ i ∈ s, f i w) := by
  refine ⟨ContDiffOn.sum fun i hi => (hf i hi).1, fun L hL z hz hz1 => ?_⟩
  rw [jet_sum s hOpen (fun i hi => (hf i hi).1) L hz]
  exact Finset.sum_eq_zero fun i hi => (hf i hi).2 L hL z hz hz1

lemma IsTransverseFlatUpTo.pderiv_tangential {V : Set E} (hOpen : IsOpen V) {m : ℕ}
    {D : ι} (hD : D ≠ r) {f : E → ℝ} (hf : IsTransverseFlatUpTo r V m f) :
    IsTransverseFlatUpTo r V m (pd D f) := by
  refine ⟨smooth_partial hOpen hf.1 D, fun L hL z hz hz1 => ?_⟩
  have hrw : jet L (pd D f) z = jet (L ++ [D]) f z := by
    rw [jet_append]; rfl
  rw [hrw]
  have hcnt : (L ++ [D]).count r = L.count r := by simp [List.count_append, hD]
  exact hf.2 (L ++ [D]) (hcnt.symm ▸ hL) z hz hz1

lemma IsTransverseFlatUpTo.pderiv_one {V : Set E} (hOpen : IsOpen V) {m : ℕ}
    {f : E → ℝ} (hf : IsTransverseFlatUpTo r V (m + 1) f) :
    IsTransverseFlatUpTo r V m (pd r f) := by
  refine ⟨smooth_partial hOpen hf.1 r, fun L hL z hz hz1 => ?_⟩
  have hrw : jet L (pd r f) z = jet (L ++ [r]) f z := by
    rw [jet_append]; rfl
  rw [hrw]
  have hcnt : (L ++ [r]).count r = L.count r + 1 := by simp
  exact hf.2 (L ++ [r]) (by omega) z hz hz1

lemma IsTransverseFlatUpTo.mul_smooth_right {V : Set E} (hOpen : IsOpen V) {m : ℕ}
    {f₁ f₂ : E → ℝ} (h₁ : IsTransverseFlatUpTo r V m f₁) (h₂ : ContDiffOn ℝ (⊤ : ℕ∞) f₂ V) :
    IsTransverseFlatUpTo r V m (fun w => f₁ w * f₂ w) := by
  refine ⟨h₁.1.mul h₂, ?_⟩
  intro L
  induction L generalizing m f₁ f₂ with
  | nil =>
    intro _ z hz hz1
    have h0 : f₁ z = 0 := h₁.2 [] (Nat.zero_le m) z hz hz1
    simp [h0]
  | cons μ L' ih =>
    intro hL z hz hz1
    rw [jet_cons_mul hOpen μ L' h₁.1 h₂ hz]
    have hdf₂ := smooth_partial hOpen h₂ μ
    by_cases hμ : μ = r
    · subst μ
      have hcnt : ((r : ι) :: L').count r = L'.count r + 1 := by simp
      cases m with
      | zero => omega
      | succ m' =>
        have hL' : L'.count r ≤ m' := by omega
        rw [ih (h₁.pderiv_one hOpen) h₂ hL' z hz hz1,
            ih (h₁.mono_nat (Nat.le_succ m')) hdf₂ hL' z hz hz1, add_zero]
    · have hcnt : (μ :: L').count r = L'.count r := by simp [hμ]
      have hL' : L'.count r ≤ m := hcnt ▸ hL
      rw [ih (h₁.pderiv_tangential hOpen hμ) h₂ hL' z hz hz1,
          ih h₁ hdf₂ hL' z hz hz1, add_zero]

lemma IsTransverseFlatUpTo.mul_smooth_left {V : Set E} (hOpen : IsOpen V) {m : ℕ}
    {f₁ f₂ : E → ℝ} (h₁ : ContDiffOn ℝ (⊤ : ℕ∞) f₁ V) (h₂ : IsTransverseFlatUpTo r V m f₂) :
    IsTransverseFlatUpTo r V m (fun w => f₁ w * f₂ w) :=
  (h₂.mul_smooth_right hOpen h₁).congr_on hOpen fun w _ => mul_comm (f₂ w) (f₁ w)

lemma IsTransverseFlatUpTo.mul_orders {V : Set E} (hOpen : IsOpen V) {a b : ℕ}
    {f₁ f₂ : E → ℝ} (h₁ : IsTransverseFlatUpTo r V a f₁) (h₂ : IsTransverseFlatUpTo r V b f₂) :
    IsTransverseFlatUpTo r V (a + b + 1) (fun w => f₁ w * f₂ w) := by
  refine ⟨h₁.1.mul h₂.1, ?_⟩
  intro L
  induction L generalizing a b f₁ f₂ with
  | nil =>
    intro _ z hz hz1
    have h0 : f₁ z = 0 := h₁.2 [] (Nat.zero_le a) z hz hz1
    simp [h0]
  | cons μ L' ih =>
    intro hL z hz hz1
    rw [jet_cons_mul hOpen μ L' h₁.1 h₂.1 hz]
    by_cases hμ : μ = r
    · subst μ
      have hcnt : ((r : ι) :: L').count r = L'.count r + 1 := by simp
      have ht1 : jet L' (fun w => pd r f₁ w * f₂ w) z = 0 := by
        cases a with
        | zero =>
          exact (h₂.mul_smooth_left hOpen
            (smooth_partial hOpen h₁.1 r)).2 L' (by omega) z hz hz1
        | succ a' =>
          exact ih (h₁.pderiv_one hOpen) h₂ (by omega) z hz hz1
      have ht2 : jet L' (fun w => f₁ w * pd r f₂ w) z = 0 := by
        cases b with
        | zero =>
          exact (h₁.mul_smooth_right hOpen
            (smooth_partial hOpen h₂.1 r)).2 L' (by omega) z hz hz1
        | succ b' =>
          exact ih h₁ (h₂.pderiv_one hOpen) (by omega) z hz hz1
      rw [ht1, ht2, add_zero]
    · have hcnt : (μ :: L').count r = L'.count r := by simp [hμ]
      have hL' : L'.count r ≤ a + b + 1 := hcnt ▸ hL
      rw [ih (h₁.pderiv_tangential hOpen hμ) h₂ hL' z hz hz1,
          ih h₁ (h₂.pderiv_tangential hOpen hμ) hL' z hz hz1, add_zero]

variable {d : ι}

lemma IsGeneratorFlatUpTo.mono_nat {V : Set E} {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂)
    {f : E → ℝ} (hf : IsGeneratorFlatUpTo r d V m₂ f) :
    IsGeneratorFlatUpTo r d V m₁ f :=
  ⟨hf.1, hf.2.mono_nat hle⟩

lemma IsGeneratorFlatUpTo.congr_on {V : Set E} (hOpen : IsOpen V) {m : ℕ}
    {f₁ f₂ : E → ℝ} (hf₁ : IsGeneratorFlatUpTo r d V m f₁) (heq : EqOn f₁ f₂ V) :
    IsGeneratorFlatUpTo r d V m f₂ := by
  have hp : EqOn (pd d f₁) (pd d f₂) V := fun w hw => by
    refine pd_congr ?_ d
    filter_upwards [hOpen.mem_nhds hw] with u hu using heq hu
  exact ⟨hf₁.1.congr heq.symm, hf₁.2.congr_on hOpen hp⟩

lemma isGeneratorFlatUpTo_const {V : Set E} (hOpen : IsOpen V) (m : ℕ) (c : ℝ) :
    IsGeneratorFlatUpTo r d V m (fun _ => c) := by
  have hp : EqOn (fun _ : E => (0 : ℝ)) (pd d (fun _ => c)) V :=
    fun w _ => (pd_const d c w).symm
  exact ⟨contDiffOn_const, (isTransverseFlatUpTo_zero V m).congr_on hOpen hp⟩

lemma IsGeneratorFlatUpTo.add {V : Set E} (hOpen : IsOpen V) {m : ℕ}
    {f₁ f₂ : E → ℝ} (h₁ : IsGeneratorFlatUpTo r d V m f₁) (h₂ : IsGeneratorFlatUpTo r d V m f₂) :
    IsGeneratorFlatUpTo r d V m (fun w => f₁ w + f₂ w) := by
  have hp : EqOn (fun w => pd d f₁ w + pd d f₂ w)
      (pd d (fun w => f₁ w + f₂ w)) V := fun w hw =>
    (pd_add ((h₁.1.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp))
      ((h₂.1.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp)) d).symm
  exact ⟨h₁.1.add h₂.1, (h₁.2.add hOpen h₂.2).congr_on hOpen hp⟩

lemma IsGeneratorFlatUpTo.const_mul {V : Set E} (hOpen : IsOpen V) (c : ℝ) {m : ℕ}
    {f : E → ℝ} (hf : IsGeneratorFlatUpTo r d V m f) :
    IsGeneratorFlatUpTo r d V m (fun w => c * f w) := by
  have hp : EqOn (fun w => c * pd d f w) (pd d (fun w => c * f w)) V := fun w hw =>
    (pd_const_mul c ((hf.1.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp)) d).symm
  exact ⟨contDiffOn_const.mul hf.1, (hf.2.const_mul hOpen c).congr_on hOpen hp⟩

lemma IsGeneratorFlatUpTo.neg {V : Set E} (hOpen : IsOpen V) {m : ℕ}
    {f : E → ℝ} (hf : IsGeneratorFlatUpTo r d V m f) :
    IsGeneratorFlatUpTo r d V m (fun w => -f w) := by
  have hfn : (fun w => -f w) = fun w => (-1 : ℝ) * f w := by ext w; ring
  rw [hfn]; exact hf.const_mul hOpen (-1)

lemma IsGeneratorFlatUpTo.sub {V : Set E} (hOpen : IsOpen V) {m : ℕ}
    {f₁ f₂ : E → ℝ} (h₁ : IsGeneratorFlatUpTo r d V m f₁) (h₂ : IsGeneratorFlatUpTo r d V m f₂) :
    IsGeneratorFlatUpTo r d V m (fun w => f₁ w - f₂ w) := by
  have hfn : (fun w => f₁ w - f₂ w) = fun w => f₁ w + (-f₂ w) := by ext w; ring
  rw [hfn]; exact h₁.add hOpen (h₂.neg hOpen)

lemma IsGeneratorFlatUpTo.sum {κ : Type*} (s : Finset κ) {V : Set E} (hOpen : IsOpen V)
    {m : ℕ} {f : κ → E → ℝ} (hf : ∀ i ∈ s, IsGeneratorFlatUpTo r d V m (f i)) :
    IsGeneratorFlatUpTo r d V m (fun w => ∑ i ∈ s, f i w) := by
  have hp : EqOn (fun w => ∑ i ∈ s, pd d (f i) w)
      (pd d (fun w => ∑ i ∈ s, f i w)) V := fun w hw =>
    (pd_sum s (fun i hi =>
      (((hf i hi).1.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp))) d).symm
  exact ⟨ContDiffOn.sum fun i hi => (hf i hi).1,
    (IsTransverseFlatUpTo.sum s hOpen fun i hi => (hf i hi).2).congr_on hOpen hp⟩

lemma IsGeneratorFlatUpTo.mul {V : Set E} (hOpen : IsOpen V) {m : ℕ}
    {f₁ f₂ : E → ℝ} (h₁ : IsGeneratorFlatUpTo r d V m f₁) (h₂ : IsGeneratorFlatUpTo r d V m f₂) :
    IsGeneratorFlatUpTo r d V m (fun w => f₁ w * f₂ w) := by
  have hp : EqOn (fun w => pd d f₁ w * f₂ w + f₁ w * pd d f₂ w)
      (pd d (fun w => f₁ w * f₂ w)) V := fun w hw =>
    (pd_mul ((h₁.1.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp))
      ((h₂.1.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp)) d).symm
  exact ⟨h₁.1.mul h₂.1,
    ((h₁.2.mul_smooth_right hOpen h₂.1).add hOpen
      (h₂.2.mul_smooth_left hOpen h₁.1)).congr_on hOpen hp⟩

lemma IsGeneratorFlatUpTo.pderiv_tangential {V : Set E} (hOpen : IsOpen V) {m : ℕ}
    {D : ι} (hD : D ≠ r) {f : E → ℝ} (hf : IsGeneratorFlatUpTo r d V m f) :
    IsGeneratorFlatUpTo r d V m (pd D f) := by
  have hp : EqOn (pd D (pd d f)) (pd d (pd D f)) V :=
    fun _ hw => Coordinate.partial_comm basis hOpen hf.1 hw D d
  exact ⟨smooth_partial hOpen hf.1 D,
    (hf.2.pderiv_tangential hOpen hD).congr_on hOpen hp⟩

lemma IsGeneratorFlatUpTo.pderiv_one {V : Set E} (hOpen : IsOpen V) {m : ℕ}
    {f : E → ℝ} (hf : IsGeneratorFlatUpTo r d V (m + 1) f) :
    IsGeneratorFlatUpTo r d V m (pd r f) := by
  have hp : EqOn (pd r (pd d f)) (pd d (pd r f)) V :=
    fun _ hw => Coordinate.partial_comm basis hOpen hf.1 hw r d
  exact ⟨smooth_partial hOpen hf.1 r,
    (hf.2.pderiv_one hOpen).congr_on hOpen hp⟩

lemma IsGeneratorFlatUpTo.mul_of_flat_succ_and_zero_hor {V : Set E} (hOpen : IsOpen V)
    {m : ℕ} {f₁ f₂ : E → ℝ}
    (h₁ : IsGeneratorFlatUpTo r d V (m + 1) f₁)
    (h₁_hor : ∀ z ∈ V, z r = 0 → f₁ z = 0)
    (h₂ : IsGeneratorFlatUpTo r d V m f₂) :
    IsGeneratorFlatUpTo r d V (m + 1) (fun w => f₁ w * f₂ w) := by
  have h₁_0 : IsTransverseFlatUpTo r V 0 f₁ :=
    isTransverseFlatUpTo_of_replicate hOpen h₁.1 fun k hk z hz hz1 => by
      have hk0 : k = 0 := Nat.le_zero.mp hk
      subst hk0; exact h₁_hor z hz hz1
  have hp : EqOn (fun w => pd d f₁ w * f₂ w + f₁ w * pd d f₂ w)
      (pd d (fun w => f₁ w * f₂ w)) V := fun w hw =>
    (pd_mul ((h₁.1.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp))
      ((h₂.1.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp)) d).symm
  exact ⟨h₁.1.mul h₂.1,
    ((h₁.2.mul_smooth_right hOpen h₂.1).add hOpen
      (by simpa using h₁_0.mul_orders hOpen h₂.2)).congr_on hOpen hp⟩

lemma IsGeneratorFlatUpTo.mul_second_deriv_of_double_zero_hor {V : Set E} (hOpen : IsOpen V)
    {m : ℕ} (hm : 1 ≤ m) {f₁ g₂ : E → ℝ}
    (h₁ : IsGeneratorFlatUpTo r d V m f₁)
    (h₁_hor0 : ∀ z ∈ V, z r = 0 → f₁ z = 0)
    (h₁_hor1 : ∀ z ∈ V, z r = 0 → pd r f₁ z = 0)
    (hg₂ : IsGeneratorFlatUpTo r d V m g₂) :
    IsGeneratorFlatUpTo r d V m (fun w => f₁ w * pd r (pd r g₂) w) := by
  have h₁_flat1 : IsTransverseFlatUpTo r V 1 f₁ :=
    isTransverseFlatUpTo_of_replicate hOpen h₁.1 fun k hk z hz hz1 => by
      interval_cases k
      · exact h₁_hor0 z hz hz1
      · exact h₁_hor1 z hz hz1
  let f₂ := pd r (pd r g₂)
  have hf₂_sm : ContDiffOn ℝ (⊤ : ℕ∞) f₂ V :=
    smooth_partial hOpen (smooth_partial hOpen hg₂.1 r) r
  have hp : EqOn (fun w => pd d f₁ w * f₂ w + f₁ w * pd d f₂ w)
      (pd d (fun w => f₁ w * f₂ w)) V := fun w hw =>
    (pd_mul ((h₁.1.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp))
      ((hf₂_sm.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp)) d).symm
  have hsecond : IsTransverseFlatUpTo r V m (fun w => f₁ w * pd d f₂ w) := by
    cases m with
    | zero => omega
    | succ m' =>
      cases m' with
      | zero =>
        exact h₁_flat1.mul_smooth_right hOpen (smooth_partial hOpen hf₂_sm d)
      | succ m'' =>
        have hg₂_dd : IsTransverseFlatUpTo r V m'' (pd d f₂) := by
          have hcomm : EqOn (pd r (pd r (pd d g₂))) (pd d f₂) V := by
            intro w hw
            dsimp only [f₂]
            have hev1 : pd r (pd d g₂) =ᶠ[𝓝 w] pd d (pd r g₂) := by
              filter_upwards [hOpen.mem_nhds hw] with u hu using
                Coordinate.partial_comm basis hOpen hg₂.1 hu r d
            rw [pd_congr hev1 r]
            exact Coordinate.partial_comm basis hOpen
              (smooth_partial hOpen hg₂.1 r) hw r d
          exact ((hg₂.2.pderiv_one hOpen).pderiv_one hOpen).congr_on hOpen hcomm
        have hm_eq : 1 + m'' + 1 = m'' + 1 + 1 := by omega
        exact hm_eq ▸ (h₁_flat1.mul_orders hOpen hg₂_dd)
  exact ⟨h₁.1.mul hf₂_sm,
    ((h₁.2.mul_smooth_right hOpen hf₂_sm).add hOpen hsecond).congr_on hOpen hp⟩


end TruthMines.Core.Geometry.Lorentzian.Coordinate
