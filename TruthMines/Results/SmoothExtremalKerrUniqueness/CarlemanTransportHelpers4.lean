module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TruthMines.Results.SmoothExtremalKerrUniqueness.Defs
import TruthMines.Results.DegenerateErgoregionKillingExtension.LocalKillingFlow4
import TruthMines.Results.DegenerateErgoregionKillingExtension.LocalKillingExtension4
import TruthMines.Results.DegenerateErgoregionKillingExtension.LocalKillingCarleman4

/-!
# Internal Transverse-Geodesic Flowbox and Wave–Transport Carleman Helpers

Internal helper lemmas supporting `TimelikeKillingCarleman4.lean` without modifying
`TruthMines.DegenerateErgoregionKillingExtension`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory Matrix Metric Set Topology
open scoped ContDiff BigOperators NNReal

namespace TruthMines.Results.SmoothExtremalKerrUniqueness.Internal

open TruthMines.DegenerateErgoregionKillingExtension

lemma exists_smooth_linear_ode_fundamental_fin
    {E_p : Type*} [NormedAddCommGroup E_p] [NormedSpace ℝ E_p] [FiniteDimensional ℝ E_p]
    {m : ℕ} {W_p : Set E_p} (hW_p : IsOpen W_p) {y₀ : E_p} (hy₀ : y₀ ∈ W_p)
    {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    {A : E_p × ℝ → Fin m → Fin m → ℝ}
    (hA : ∀ i j : Fin m, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => A p i j) (W_p ×ˢ Ioo (-δ₁) δ₁)) :
    ∃ (r_ode δ_ode : ℝ),
      0 < r_ode ∧ 0 < δ_ode ∧ δ_ode < δ₁ ∧ ball y₀ r_ode ⊆ W_p ∧
      ∀ (δ₂ s_m : ℝ), 0 < δ₂ → δ₂ ≤ δ_ode → s_m ∈ Ioo (-δ₂) δ₂ →
        ∃ Φ : Fin m → E_p × ℝ → (Fin m → ℝ),
          (∀ k i : Fin m, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => Φ k p i)
            (ball y₀ r_ode ×ˢ Ioo (-δ₂) δ₂)) ∧
          (∀ k : Fin m, ∀ y ∈ ball y₀ r_ode, Φ k (y, s_m) = basisVecFin m k) ∧
          (∀ k : Fin m, ∀ y ∈ ball y₀ r_ode, ∀ s ∈ Ioo (-δ₂) δ₂, ∀ i : Fin m,
            HasDerivAt (fun τ => Φ k (y, τ) i)
              (∑ j : Fin m, A (y, s) i j * Φ k (y, s) j) s) := by
  exact TruthMines.DegenerateErgoregionKillingExtension.KillingTransport.exists_smooth_linear_ode_fundamental_fin hW_p hy₀ hδ₁ hA

lemma linear_ode_fin_unique_on_Ioo
    {m : ℕ} {a b s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b)
    {A : ℝ → Fin m → Fin m → ℝ}
    (hA_cont : ∀ i j : Fin m, ContinuousOn (fun s => A s i j) (Ioo a b))
    {u₁ u₂ : ℝ → (Fin m → ℝ)}
    (hinit : u₁ s₀ = u₂ s₀)
    (hu₁ : ∀ s ∈ Ioo a b, ∀ i : Fin m,
      HasDerivAt (fun τ => u₁ τ i) (∑ j : Fin m, A s i j * u₁ s j) s)
    (hu₂ : ∀ s ∈ Ioo a b, ∀ i : Fin m,
      HasDerivAt (fun τ => u₂ τ i) (∑ j : Fin m, A s i j * u₂ s j) s) :
    ∀ s ∈ Ioo a b, u₁ s = u₂ s := by
  exact TruthMines.DegenerateErgoregionKillingExtension.KillingTransport.linear_ode_fin_unique_on_Ioo hs₀ hA_cont hinit hu₁ hu₂

lemma contDiffOn_riemannLow4 {g : Sym2Field4} {Ω : Set Vec4}
    (hΩ : IsOpen Ω)
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) Ω)
    (hdet : ∀ x ∈ Ω, (g x).det ≠ 0) (a b c d : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => riemannLow4 g x a b c d) Ω := by
  exact TruthMines.DegenerateErgoregionKillingExtension.KillingTransport.contDiffOn_riemannLow4 hΩ hg hdet a b c d

def mkFlowZ (y : Fin 2 → ℝ) (s : ℝ) : Vec3 :=
  TruthMines.DegenerateErgoregionKillingExtension.KillingTransport.mkFlowZ y s

def projFlowY (z : Vec3) : (Fin 2 → ℝ) :=
  TruthMines.DegenerateErgoregionKillingExtension.KillingTransport.projFlowY z

lemma mkFlowZ_eta (z : Vec3) : mkFlowZ (projFlowY z) (z 2) = z := by
  exact TruthMines.DegenerateErgoregionKillingExtension.KillingTransport.mkFlowZ_eta z

lemma projFlowY_mkFlowZ (y : Fin 2 → ℝ) (s : ℝ) : projFlowY (mkFlowZ y s) = y := by
  exact TruthMines.DegenerateErgoregionKillingExtension.KillingTransport.projFlowY_mkFlowZ y s

lemma contDiff_projFlowY : ContDiff ℝ (⊤ : ℕ∞) projFlowY := by
  exact TruthMines.DegenerateErgoregionKillingExtension.KillingTransport.contDiff_projFlowY

lemma exists_stationary_transverse_geodesic_flowbox
    {W_amb V_f : Set Vec3}
    (hW_amb : IsOpen W_amb) (hV_f : IsOpen V_f) (hV_f_sub : V_f ⊆ W_amb)
    {g : Sym2Field4}
    (hg : IsSmoothLorentzianMetric4 g (stationaryCylinder4 W_amb))
    (hT_kill : IsKillingField4 stationaryVec4 g (stationaryCylinder4 W_amb))
    {q₀ : Vec3} (hq₀ : q₀ ∈ V_f)
    {f : Vec4 → ℝ}
    (hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f (stationaryCylinder4 V_f))
    (hf_stat : ∀ x ∈ stationaryCylinder4 V_f, dirDeriv4 f x (stationaryVec4 x) = 0)
    (hf_grad : ∃ μ : Fin 4, pderiv4 μ f (spacetimePoint4 0 q₀) ≠ 0) :
    ∃ (V_q' : Set Vec3) (Ψ G : Vec3 → Vec3) (L_all : VecField4) (r_y1 δ₁ : ℝ),
      IsOpen V_q' ∧ q₀ ∈ V_q' ∧ V_q' ⊆ V_f ∧
      0 < r_y1 ∧ 0 < δ₁ ∧
      Ψ 0 = q₀ ∧ G q₀ = 0 ∧
      ContDiffOn ℝ (⊤ : ℕ∞) G V_q' ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : (Fin 2 → ℝ) × ℝ => Ψ (mkFlowZ p.1 p.2))
        (ball (0 : Fin 2 → ℝ) r_y1 ×ˢ Ioo (-δ₁) δ₁) ∧
      (∀ y ∈ ball (0 : Fin 2 → ℝ) r_y1, ∀ s ∈ Ioo (-δ₁) δ₁,
        Ψ (mkFlowZ y s) ∈ V_q' ∧ G (Ψ (mkFlowZ y s)) = mkFlowZ y s) ∧
      (∀ q ∈ V_q', Ψ (G q) = q) ∧
      (∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => L_all x μ) (stationaryCylinder4 V_q')) ∧
      (∀ q : Vec3, ∀ t : ℝ, L_all (spacetimePoint4 t q) = L_all (spacetimePoint4 0 q)) ∧
      (∀ x ∈ stationaryCylinder4 V_q', covDerivVec4 g L_all L_all x = 0) ∧
      (∀ y ∈ ball (0 : Fin 2 → ℝ) r_y1, ∀ s ∈ Ioo (-δ₁) δ₁,
        ∀ i : Fin 3, HasDerivAt (fun τ => Ψ (mkFlowZ y τ) i)
          (L_all (spacetimePoint4 0 (Ψ (mkFlowZ y s))) i.succ) s) ∧
      (∀ y ∈ ball (0 : Fin 2 → ℝ) r_y1,
        StrictMonoOn (fun s => f (spacetimePoint4 0 (Ψ (mkFlowZ y s)))) (Ioo (-δ₁) δ₁)) ∧
      0 < dirDeriv4 f (spacetimePoint4 0 q₀) (L_all (spacetimePoint4 0 q₀)) := by
  exact TruthMines.DegenerateErgoregionKillingExtension.KillingTransport.exists_stationary_transverse_geodesic_flowbox hW_amb hV_f hV_f_sub hg hT_kill hq₀ hf_cd hf_stat hf_grad

lemma raise_covectorLower4_eq {g : Sym2Field4} {X : VecField4} {x : Vec4}
    (hdet : (g x).det ≠ 0) (ρ : Fin 4) :
    ∑ ν : Fin 4, (g x)⁻¹ ρ ν * covectorLower4 g X x ν = X x ρ := by
  exact TruthMines.DegenerateErgoregionKillingExtension.KillingTransport.raise_covectorLower4_eq (X := X) hdet ρ

lemma geod_second_covDeriv_comb4
    (L : Vec4) (dL : Fin 4 → Fin 4 → ℝ) (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (F : Fin 4 → Fin 4 → ℝ) (dF : Fin 4 → Fin 4 → ℝ) (μ : Fin 4)
    (hgeod : ∀ τ : Fin 4, (∑ α : Fin 4, L α * dL α τ) =
      -∑ α : Fin 4, ∑ β : Fin 4, Γ τ α β * L α * L β) :
    (∑ α : Fin 4, L α * ∑ β : Fin 4, (dL α β * F β μ + L β * dF α β)) -
      (∑ ν : Fin 4, (∑ α : Fin 4, L α * Γ ν α μ) * (∑ β : Fin 4, L β * F β ν)) =
    ∑ α : Fin 4, ∑ β : Fin 4, L α * L β *
      (dF α β - ∑ τ : Fin 4, (Γ τ α β * F τ μ + Γ τ α μ * F β τ)) := by
  exact TruthMines.DegenerateErgoregionKillingExtension.KillingTransport.geod_second_covDeriv_comb4 L dL Γ F dF μ hgeod

lemma _root_.TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLinCombOn.zero {U : Set Vec4} {ι : Type*} [Fintype ι]
    (fs : ι → Vec4 → ℝ) : IsSmoothLinCombOn U fs (fun _ => 0) :=
  ⟨fun _ _ => 0, fun _ => contDiffOn_const, fun _ _ => by simp⟩

lemma _root_.TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLinCombOn.basis {U : Set Vec4} {ι : Type*} [Fintype ι]
    (fs : ι → Vec4 → ℝ) (m₀ : ι) : IsSmoothLinCombOn U fs (fs m₀) := by
  classical
  refine ⟨fun m _ => if m = m₀ then 1 else 0, fun _ => contDiffOn_const, fun x _ => ?_⟩
  simp

lemma _root_.TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLinCombOn.congr {U : Set Vec4} {ι : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ} {φ ψ : Vec4 → ℝ}
    (hφ : IsSmoothLinCombOn U fs φ) (heq : ∀ x ∈ U, ψ x = φ x) :
    IsSmoothLinCombOn U fs ψ := by
  rcases hφ with ⟨c, hc, hval⟩
  exact ⟨c, hc, fun x hx => (heq x hx).trans (hval x hx)⟩

lemma _root_.TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLinCombOn.add {U : Set Vec4} {ι : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ} {φ ψ : Vec4 → ℝ}
    (hφ : IsSmoothLinCombOn U fs φ) (hψ : IsSmoothLinCombOn U fs ψ) :
    IsSmoothLinCombOn U fs (fun x => φ x + ψ x) := by
  rcases hφ with ⟨c₁, hc₁, hv₁⟩
  rcases hψ with ⟨c₂, hc₂, hv₂⟩
  refine ⟨fun m x => c₁ m x + c₂ m x, fun m => (hc₁ m).add (hc₂ m), fun x hx => ?_⟩
  dsimp only; rw [hv₁ x hx, hv₂ x hx, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => by ring

lemma _root_.TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLinCombOn.neg {U : Set Vec4} {ι : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ} {φ : Vec4 → ℝ}
    (hφ : IsSmoothLinCombOn U fs φ) :
    IsSmoothLinCombOn U fs (fun x => -φ x) := by
  rcases hφ with ⟨c, hc, hv⟩
  refine ⟨fun m x => -c m x, fun m => (hc m).neg, fun x hx => ?_⟩
  dsimp only; rw [hv x hx, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun m _ => by ring

lemma _root_.TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLinCombOn.sub {U : Set Vec4} {ι : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ} {φ ψ : Vec4 → ℝ}
    (hφ : IsSmoothLinCombOn U fs φ) (hψ : IsSmoothLinCombOn U fs ψ) :
    IsSmoothLinCombOn U fs (fun x => φ x - ψ x) := by
  simpa [sub_eq_add_neg] using hφ.add hψ.neg

lemma _root_.TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLinCombOn.smul_smooth {U : Set Vec4} {ι : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ} {a φ : Vec4 → ℝ}
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a U) (hφ : IsSmoothLinCombOn U fs φ) :
    IsSmoothLinCombOn U fs (fun x => a x * φ x) := by
  rcases hφ with ⟨c, hc, hv⟩
  refine ⟨fun m x => a x * c m x, fun m => ha.mul (hc m), fun x hx => ?_⟩
  dsimp only; rw [hv x hx, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

lemma _root_.TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLinCombOn.mul_smooth {U : Set Vec4} {ι : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ} {φ a : Vec4 → ℝ}
    (hφ : IsSmoothLinCombOn U fs φ) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a U) :
    IsSmoothLinCombOn U fs (fun x => φ x * a x) :=
  (hφ.smul_smooth ha).congr fun _ _ => mul_comm _ _

lemma _root_.TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLinCombOn.sum {U : Set Vec4} {ι κ : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ} (S : Finset κ) {Φ : κ → Vec4 → ℝ}
    (hΦ : ∀ k ∈ S, IsSmoothLinCombOn U fs (Φ k)) :
    IsSmoothLinCombOn U fs (fun x => ∑ k ∈ S, Φ k x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using IsSmoothLinCombOn.zero fs
  | @insert k₀ S hk₀ ih =>
    have h1 := hΦ k₀ (Finset.mem_insert_self k₀ S)
    have h2 := ih (fun k hk => hΦ k (Finset.mem_insert_of_mem hk))
    refine (h1.add h2).congr fun x _ => ?_
    rw [Finset.sum_insert hk₀]

lemma _root_.TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLinCombOn.map_basis {U : Set Vec4} {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂]
    {fs : ι₁ → Vec4 → ℝ} {gs : ι₂ → Vec4 → ℝ} {φ : Vec4 → ℝ}
    (hfg : ∀ m : ι₁, IsSmoothLinCombOn U gs (fs m))
    (hφ : IsSmoothLinCombOn U fs φ) :
    IsSmoothLinCombOn U gs φ := by
  rcases hφ with ⟨c, hc, hv⟩
  refine (IsSmoothLinCombOn.sum Finset.univ (Φ := fun m x => c m x * fs m x)
    fun m _ => (hfg m).smul_smooth (hc m)).congr fun x hx => hv x hx

lemma _root_.TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLinCombOn.pderiv4_jet {U : Set Vec4} (hU : IsOpen U)
    {ι : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ}
    (hfs_diff : ∀ m : ι, DifferentiableOn ℝ (fs m) U)
    {φ : Vec4 → ℝ} (hφ : IsSmoothLinCombOn U fs φ) (γ : Fin 4) :
    IsSmoothLinCombOn U
      (fun p : ι × Option (Fin 4) =>
        match p.2 with
        | none => fs p.1
        | some μ => pderiv4 μ (fs p.1))
      (pderiv4 γ φ) := by
  let gs : ι × Option (Fin 4) → Vec4 → ℝ := fun p =>
    match p.2 with
    | none => fs p.1
    | some μ => pderiv4 μ (fs p.1)
  rcases hφ with ⟨c, hc, hv⟩
  have hterm : ∀ m : ι, IsSmoothLinCombOn U gs (fun x =>
      pderiv4 γ (c m) x * fs m x + c m x * pderiv4 γ (fs m) x) := by
    intro m
    have h1 : IsSmoothLinCombOn U gs (fun x => pderiv4 γ (c m) x * fs m x) :=
      (IsSmoothLinCombOn.basis gs (m, none)).smul_smooth
        (contDiffOn_pderiv4_top γ hU (hc m))
    have h2 : IsSmoothLinCombOn U gs (fun x => c m x * pderiv4 γ (fs m) x) :=
      (IsSmoothLinCombOn.basis gs (m, some γ)).smul_smooth (hc m)
    exact h1.add h2
  refine (IsSmoothLinCombOn.sum Finset.univ (fun m _ => hterm m)).congr fun x hx => ?_
  have hev : φ =ᶠ[nhds x] (fun y => ∑ m : ι, c m y * fs m y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hv y hy
  have hc_d : ∀ m : ι, DifferentiableAt ℝ (c m) x := fun m =>
    (((hc m).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  have hf_d : ∀ m : ι, DifferentiableAt ℝ (fs m) x := fun m =>
    (hfs_diff m).differentiableAt (hU.mem_nhds hx)
  rw [pderiv4_eq_of_eventuallyEq hev γ,
      pderiv4_sum Finset.univ (fun m _ => (hc_d m).fun_mul (hf_d m)) γ]
  exact Finset.sum_congr rfl fun m _ => pderiv4_mul (hc_d m) (hf_d m) γ

lemma dirDeriv4_pderiv4_comm_vecField
    {U : Set Vec4} (hU : IsOpen U) {L : VecField4} {φ : Vec4 → ℝ}
    (hL_cd : ∀ ρ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => L y ρ) U)
    (hφ_cd : ContDiffOn ℝ 2 φ U)
    {x : Vec4} (hx : x ∈ U) (γ : Fin 4) :
    dirDeriv4 (pderiv4 γ φ) x (L x) =
      pderiv4 γ (fun y => dirDeriv4 φ y (L y)) x -
        ∑ ρ : Fin 4, pderiv4 γ (fun y => L y ρ) x * pderiv4 ρ φ x := by
  exact TruthMines.DegenerateErgoregionKillingExtension.KillingTransport.dirDeriv4_pderiv4_comm_vecField hU hL_cd hφ_cd hx γ

lemma _root_.TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLinCombOn.abs_le_on_compact
    {U K : Set Vec4} {ι : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ} {φ : Vec4 → ℝ}
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hφ : IsSmoothLinCombOn U fs φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, |φ x| ≤ C * ∑ m : ι, |fs m x| := by
  rcases hφ with ⟨c, hc, hv⟩
  by_cases hKne : K.Nonempty
  · let C_fn : Vec4 → ℝ := fun x => ∑ m : ι, |c m x|
    have hC_cont : ContinuousOn C_fn K :=
      continuousOn_finsetSum Finset.univ fun m _ =>
        ((hc m).continuousOn.mono hKU).abs
    obtain ⟨x_max, hx_max_K, hx_max⟩ := hK.exists_isMaxOn hKne hC_cont
    refine ⟨max 0 (C_fn x_max), le_max_left _ _, fun x hx => ?_⟩
    rw [hv x (hKU hx)]
    calc
      |∑ m : ι, c m x * fs m x|
          ≤ ∑ m : ι, |c m x * fs m x| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ m : ι, |c m x| * |fs m x| :=
          Finset.sum_congr rfl fun m _ => abs_mul _ _
      _ ≤ ∑ m : ι, max 0 (C_fn x_max) * |fs m x| := by
          refine Finset.sum_le_sum fun m _ =>
            mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have hm_le : |c m x| ≤ C_fn x :=
            Finset.single_le_sum (fun m' _ => abs_nonneg (c m' x)) (Finset.mem_univ m)
          exact le_trans (le_trans hm_le (hx_max hx)) (le_max_right _ _)
      _ = max 0 (C_fn x_max) * ∑ m : ι, |fs m x| := (Finset.mul_sum _ _ _).symm
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    exact ⟨0, le_rfl, fun x hx => by rw [hKne] at hx; exact False.elim hx⟩

lemma dirDeriv4_contract_vec_tensor1
    {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U)
    {L : VecField4} {v : Tensor04 1}
    (hL : ∀ μ : Fin 4, ContDiffOn ℝ 1 (fun y => L y μ) U)
    (hv : ∀ γ : Fin 1 → Fin 4, ContDiffOn ℝ 1 (fun y => v y γ) U)
    {x : Vec4} (hx : x ∈ U) :
    dirDeriv4 (fun y => ∑ β : Fin 4, L y β * v y ![β]) x (L x) =
      (∑ β : Fin 4, covDerivVec4 g L L x β * v x ![β]) +
      (∑ μ : Fin 4, ∑ β : Fin 4, L x μ * L x β * covDeriv04 g 1 v x ![μ, β]) := by
  exact TruthMines.DegenerateErgoregionKillingExtension.KillingTransport.dirDeriv4_contract_vec_tensor1 hg hL hv hx

lemma dirDeriv4_contract_vec_tensor2
    {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U)
    {L : VecField4} {T : Tensor04 2}
    (hL : ∀ μ : Fin 4, ContDiffOn ℝ 1 (fun y => L y μ) U)
    (hT : ∀ γ : Fin 2 → Fin 4, ContDiffOn ℝ 1 (fun y => T y γ) U)
    {x : Vec4} (hx : x ∈ U) (α : Fin 4) :
    dirDeriv4 (fun y => ∑ β : Fin 4, L y β * T y ![α, β]) x (L x) -
      ∑ τ : Fin 4, (∑ μ : Fin 4, L x μ * christoffel4 g x τ μ α) *
        (∑ β : Fin 4, L x β * T x ![τ, β]) =
      (∑ β : Fin 4, covDerivVec4 g L L x β * T x ![α, β]) +
      (∑ μ : Fin 4, ∑ β : Fin 4, L x μ * L x β * covDeriv04 g 2 T x ![μ, α, β]) := by
  exact TruthMines.DegenerateErgoregionKillingExtension.KillingTransport.dirDeriv4_contract_vec_tensor2 hg hL hT hx α

lemma pderiv4_double_contract_vec_tensor2
    {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U)
    {L : VecField4} {S : Tensor04 2}
    (hL : ∀ μ : Fin 4, ContDiffOn ℝ 1 (fun y => L y μ) U)
    (hS : ∀ γ : Fin 2 → Fin 4, ContDiffOn ℝ 1 (fun y => S y γ) U)
    {x : Vec4} (hx : x ∈ U) (α : Fin 4) :
    pderiv4 α (fun y => ∑ μ : Fin 4, ∑ β : Fin 4, L y μ * L y β * S y ![μ, β]) x =
      ∑ μ : Fin 4, ∑ β : Fin 4,
        (covDerivVecSlot4 g L x μ α * L x β * S x ![μ, β] +
         L x μ * covDerivVecSlot4 g L x β α * S x ![μ, β] +
         L x μ * L x β * covDeriv04 g 2 S x ![α, μ, β]) := by
  exact TruthMines.DegenerateErgoregionKillingExtension.KillingTransport.pderiv4_double_contract_vec_tensor2 hg hL hS hx α

/-! Reuse the exact established Ionescu–Klainerman identities on the shared
    four-dimensional Killing-transport tensors. -/

lemma ikPi4_and_omega_from_ikB4
    {g : Sym2Field4} {U : Set Vec4} (hg : IsSmoothLorentzianMetric4 g U)
    {Z : VecField4} {ω_skew : Sym2Field4}
    (hω_skew : ∀ y ∈ U, ∀ α β : Fin 4, ω_skew y β α = -ω_skew y α β)
    {x : Vec4} (hx : x ∈ U) (α β : Fin 4) :
    lieDerivMetric4 Z g x α β = ikB4 g Z ω_skew x ![α, β] + ikB4 g Z ω_skew x ![β, α] ∧
    ω_skew x α β = ikB4 g Z ω_skew x ![α, β] - ikB4 g Z ω_skew x ![β, α] := by
  exact TruthMines.DegenerateErgoregionKillingExtension.KillingTransport.ikPi4_and_omega_from_ikB4 hg hω_skew hx α β

lemma ik_lemma_2_8_wave_W
    {g : Sym2Field4} {U : Set Vec4}
    (hg_vac : SatisfiesEinsteinVacuum4 g U)
    (L Z : VecField4) {ω_skew : Sym2Field4}
    (hZ : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Z y μ) U)
    (hω : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ω_skew y α β) U)
    (hω_skew : ∀ y ∈ U, ∀ α β : Fin 4, ω_skew y β α = -ω_skew y α β)
    (α : Fin 4 → Fin 4) :
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (waveOp4 g (fun y => ikW4 g Z ω_skew y α)) := by
  exact TruthMines.DegenerateErgoregionKillingExtension.KillingTransport.ik_lemma_2_8_wave_W hg_vac L Z hZ hω hω_skew α

lemma mem_ikFullJet_of_mem_ikZeroJet {U : Set Vec4}
    {g : Sym2Field4} {L Z : VecField4} {ω_skew : Sym2Field4} {φ : Vec4 → ℝ}
    (hφ : IsSmoothLinCombOn U (ikZeroJetField4 g L Z ω_skew) φ) :
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew) φ := by
  exact TruthMines.DegenerateErgoregionKillingExtension.KillingTransport.mem_ikFullJet_of_mem_ikZeroJet hφ

lemma ik_lemma_2_7_transport_of_orthogonality
    {W_amb V_f W_loc : Set Vec3}
    (_hW_amb : IsOpen W_amb) (hW_loc : IsOpen W_loc)
    (hV_f_sub : V_f ⊆ W_amb) (hW_loc_sub : W_loc ⊆ V_f)
    {g : Sym2Field4}
    (hg : IsSmoothLorentzianMetric4 g (stationaryCylinder4 W_amb))
    {L Z_ext : VecField4} {ω_skew : Sym2Field4}
    (hL_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => L x μ) (stationaryCylinder4 W_loc))
    (hZ_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Z_ext x μ) (stationaryCylinder4 W_loc))
    (hω_cd : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ω_skew x α β) (stationaryCylinder4 W_loc))
    (hL_geod : ∀ x ∈ stationaryCylinder4 W_loc, covDerivVec4 g L L x = 0)
    (hω_skew : ∀ x ∈ stationaryCylinder4 W_loc, ∀ α β : Fin 4, ω_skew x β α = -ω_skew x α β)
    (hZ_jacobi : ∀ x ∈ stationaryCylinder4 W_loc, ∀ μ : Fin 4,
      ∑ α : Fin 4, ∑ β : Fin 4, L x α * L x β * covDeriv2Covec4 g Z_ext x α β μ =
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
          L x α * L x β * riemannLow4 g x μ β α ρ * Z_ext x ρ)
    (hω_transport : ∀ x ∈ stationaryCylinder4 W_loc, ∀ α β : Fin 4,
      covDerivSym2Along4 g (L x) ω_skew x α β =
        ∑ ρ : Fin 4,
          (lieDerivMetric4 Z_ext g x α ρ * covDerivVecSlot4 g L x ρ β -
           lieDerivMetric4 Z_ext g x β ρ * covDerivVecSlot4 g L x ρ α))
    (h28 : ∀ x ∈ stationaryCylinder4 W_loc, ∀ α : Fin 4,
      ∑ β : Fin 4, L x β * lieDerivMetric4 Z_ext g x α β = 0)
    (b_idx : ikBaseTransIdx4) :
    IsSmoothLinCombOn (stationaryCylinder4 W_loc)
      (ikZeroJetField4 g L Z_ext ω_skew)
      (fun x => dirDeriv4 (ikBaseTransField4 g L Z_ext ω_skew b_idx) x (L x)) := by
  exact TruthMines.DegenerateErgoregionKillingExtension.KillingTransport.ik_lemma_2_7_transport_of_orthogonality _hW_amb hW_loc hV_f_sub hW_loc_sub hg hL_cd hZ_cd hω_cd hL_geod hω_skew hZ_jacobi hω_transport h28 b_idx

lemma contDiffOn_waveOp4 {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) {φ : Vec4 → ℝ}
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (waveOp4 g φ) U := by
  exact TruthMines.DegenerateErgoregionKillingExtension.KillingTransport.contDiffOn_waveOp4 hg hφ

lemma exists_uniform_lipschitz_family_on_closedCube4
    {ι : Type*} [Fintype ι] {U : Set Vec4} (hU : IsOpen U)
    {p₀ : Vec4} {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (hK : closedCube4 p₀ R₀ ⊆ U)
    (F : ι → Vec4 → ℝ) (hF : ∀ i : ι, ContDiffOn ℝ (⊤ : ℕ∞) (F i) U) :
    ∃ B : ℝ, 1 ≤ B ∧
      (∀ i : ι, ∀ x ∈ closedCube4 p₀ R₀, |F i x| ≤ B) ∧
      (∀ i : ι, ∀ x ∈ closedCube4 p₀ R₀, |F i x - F i p₀| ≤ B * ‖x - p₀‖) := by
  exact TruthMines.DegenerateErgoregionKillingExtension.KillingTransport.exists_uniform_lipschitz_family_on_closedCube4 hU hR₀ hK F hF

lemma dirDeriv4_mul4 {η H : Vec4 → ℝ} {x : Vec4}
    (hη : DifferentiableAt ℝ η x) (hH : DifferentiableAt ℝ H x) (V : Vec4) :
    dirDeriv4 (fun y => η y * H y) x V = η x * dirDeriv4 H x V + dirDeriv4 η x V * H x := by
  exact TruthMines.DegenerateErgoregionKillingExtension.KillingTransport.dirDeriv4_mul4 hη hH V

lemma waveOp4_mul4 {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) {η G : Vec4 → ℝ} {x : Vec4}
    (hx : x ∈ U) (hη : ContDiffAt ℝ 2 η x) (hG : ContDiffAt ℝ 2 G x) :
    waveOp4 g (fun y => η y * G y) x =
      η x * waveOp4 g G x + (2 * gradPair4 g η G x + waveOp4 g η x * G x) := by
  exact TruthMines.DegenerateErgoregionKillingExtension.KillingTransport.waveOp4_mul4 hg hx hη hG

lemma exists_cube_radial_cutoff4 (p₀ : Vec4) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : Vec4 → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) η ∧
      (∀ x : Vec4, 0 ≤ η x ∧ η x ≤ 1) ∧
      (∀ x : Vec4, euclidDistSq4 p₀ x ≤ (1 / 2 : ℝ) * ε ^ 20 → η x = 1) ∧
      (∀ x : Vec4, euclidDistSq4 p₀ x < (1 / 2 : ℝ) * ε ^ 20 →
        (∀ α : Fin 4, pderiv4 α η x = 0) ∧
        (∀ α β : Fin 4, pderiv4 α (pderiv4 β η) x = 0)) ∧
      (∀ (i : Fin 4) (y : Fin 3 → ℝ),
        (∀ᶠ z in 𝓝 (Fin.insertNth i (p₀ i + 2 * ε ^ 10) y), η z = 0) ∧
        (∀ᶠ z in 𝓝 (Fin.insertNth i (p₀ i - 2 * ε ^ 10) y), η z = 0)) := by
  exact TruthMines.DegenerateErgoregionKillingExtension.KillingTransport.exists_cube_radial_cutoff4 p₀ hε

lemma sq_sum_abs_le_card_mul_sum_sq {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    (∑ k : ι, |a k|) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ k : ι, (a k) ^ 2 := by
  exact TruthMines.DegenerateErgoregionKillingExtension.KillingTransport.sq_sum_abs_le_card_mul_sum_sq a

lemma covDivVec4_const_mul {g : Sym2Field4} (c : ℝ) {X : VecField4} {x : Vec4}
    (hX : ∀ α : Fin 4, DifferentiableAt ℝ (fun y => X y α) x) :
    covDivVec4 g (fun y α => c * X y α) x = c * covDivVec4 g X x := by
  exact TruthMines.DegenerateErgoregionKillingExtension.KillingTransport.covDivVec4_const_mul (g := g) c hX

lemma covDivVec4_finset_sum {ι : Type*} (s : Finset ι) {g : Sym2Field4}
    {X : ι → VecField4} {x : Vec4}
    (hX : ∀ k ∈ s, ∀ α : Fin 4, DifferentiableAt ℝ (fun y => X k y α) x) :
    covDivVec4 g (fun y α => ∑ k ∈ s, X k y α) x = ∑ k ∈ s, covDivVec4 g (X k) x := by
  exact TruthMines.DegenerateErgoregionKillingExtension.KillingTransport.covDivVec4_finset_sum s hX

lemma pderiv4_exp_neg_mul4 {f_ε u : Vec4 → ℝ} (lam : ℝ) {x : Vec4}
    (hf : DifferentiableAt ℝ f_ε x) (hu : DifferentiableAt ℝ u x) (μ : Fin 4) :
    pderiv4 μ (fun y => Real.exp (-lam * f_ε y) * u y) x =
      -lam * pderiv4 μ f_ε x * (Real.exp (-lam * f_ε x) * u x) +
      Real.exp (-lam * f_ε x) * pderiv4 μ u x := by
  exact TruthMines.DegenerateErgoregionKillingExtension.KillingTransport.pderiv4_exp_neg_mul4 lam hf hu μ

lemma sq_add4_le (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  exact TruthMines.DegenerateErgoregionKillingExtension.KillingTransport.sq_add4_le a b c d

lemma sq_add2_le (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  exact TruthMines.DegenerateErgoregionKillingExtension.KillingTransport.sq_add2_le a b

lemma sq_sub2_le (a b : ℝ) : (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  exact TruthMines.DegenerateErgoregionKillingExtension.KillingTransport.sq_sub2_le a b

lemma two_sub_two_sq_ge (a b : ℝ) :
    2 * a ^ 2 - 4 * b ^ 2 ≤ (2 * a - 2 * b) ^ 2 := by
  exact TruthMines.DegenerateErgoregionKillingExtension.KillingTransport.two_sub_two_sq_ge a b

lemma snd_eq_zero_of_mul_sum_sq_eq_zero {ιW ιT : Type*} [Fintype ιW] [Fintype ιT]
    {v : ℝ} (hv : 0 < v) {a : ιW → ℝ} {b : ιT → ℝ}
    (h : v * ((∑ i : ιW, (a i) ^ 2) + (∑ m : ιT, (b m) ^ 2)) = 0) (j : ιT) :
    b j = 0 := by
  exact TruthMines.DegenerateErgoregionKillingExtension.KillingTransport.snd_eq_zero_of_mul_sum_sq_eq_zero hv h j

lemma pointwise_transport_carleman_step_at4
    {g : Sym2Field4} {c_L M₀ lam : ℝ} {f_ε η H_j : Vec4 → ℝ} {L : VecField4} {x : Vec4}
    (hc_L : 0 < c_L) (hlam_pos : 0 < lam)
    (hL_d1 : ∀ α : Fin 4, DifferentiableAt ℝ (fun y => L y α) x)
    (hf_d1 : DifferentiableAt ℝ f_ε x)
    (hφ_d1 : DifferentiableAt ℝ (fun y => Real.exp (-lam * f_ε y) * (η y * H_j y)) x)
    (hdivL_b : |covDivVec4 g L x| ≤ M₀)
    (htransPos : c_L ≤ dirDeriv4 f_ε x (L x)) :
    let v_j : Vec4 → ℝ := fun y => η y * H_j y
    let φ_j : Vec4 → ℝ := fun y => Real.exp (-lam * f_ε y) * (η y * H_j y)
    (c_L * lam - M₀) * (φ_j x) ^ 2 ≤
      -covDivVec4 g (fun y α => (φ_j y) ^ 2 * L y α) x +
      (1 / (lam * c_L)) * Real.exp (-2 * lam * f_ε x) * (dirDeriv4 v_j x (L x)) ^ 2 := by
  exact TruthMines.DegenerateErgoregionKillingExtension.KillingTransport.pointwise_transport_carleman_step_at4 hc_L hlam_pos hL_d1 hf_d1 hφ_d1 hdivL_b htransPos

end TruthMines.Results.SmoothExtremalKerrUniqueness.Internal
