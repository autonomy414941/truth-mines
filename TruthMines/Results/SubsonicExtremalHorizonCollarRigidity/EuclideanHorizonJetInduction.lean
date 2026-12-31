/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.EuclideanAngularJetRadial

/-!
# The all-order periodic vacuum horizon jets

The angular Ricci equation gives the mixed generator-radial derivative
at the refined order. Actual generator periodicity, not
analyticity or a free torus action, upgrades the angular radial jets.
The existing iterated coordinate-derivative API then yields
all-order vanishing of the generator deformation on the horizon.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace NormalChart4

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
  (Vec5 basisVec5 christoffel5 riemann5 ricci5 pderiv5 iterPderiv5
   IsUFlatUpTo isHorFlatUpTo_of_replicate5 contDiffOn_pderiv5_of_isOpen
   contDiffOn_iterPderiv5 iterPderiv5_append iterPderiv5_perm
   iterPderiv5_comp_translate iterPderiv5_congr_nhds pderiv5_congr_nhds pderiv5_const_mul)

variable {S : HorizonShell4} (c : NormalChart4 S)

lemma euclideanDomain_generatorLine {x : Vec5} (hx : x ∈ c.euclideanDomain) (t : ℝ) :
    x + t • basisVec5 0 ∈ c.euclideanDomain := by
  change euclideanCoordinates5 (x + t • basisVec5 0) ∈ c.spacetimeDomain
  rw [map_add, map_smul, euclideanCoordinates5_basis]
  have he := congrFun (HorizonShell4.vTranslationFlow_eq_add t) (euclideanCoordinates5 x)
  change HorizonShell4.vTranslationFlow t (euclideanCoordinates5 x) =
    euclideanCoordinates5 x + t • e 0 at he
  rw [← he]
  exact hx

lemma euclidean_generatorLine_radius (x : Vec5) (t : ℝ) :
    (x + t • basisVec5 0) 1 = x 1 := by
  simp [basisVec5, EuclideanSpace.single]

/-- The stronger angular jet is recovered from a mixed derivative
flatness estimate by periodicity on the full actual generator
line. No compactness or recurrence assumption on angular coordinates
is necessary. -/
theorem euclidean_periodic_upgrade_flat {P : ℝ} (hP : 0 < P)
    {f : Vec5 → ℝ} {m : ℕ}
    (hper : ∀ x ∈ c.euclideanDomain, f (x + P • basisVec5 0) = f x)
    (hf : IsUFlatUpTo c.euclideanDomain m f)
    (hmix : IsUFlatUpTo c.euclideanDomain m (pderiv5 0 (pderiv5 1 f))) :
    IsUFlatUpTo c.euclideanDomain (m + 1) f := by
  let V := c.euclideanDomain
  have hO := c.euclideanDomain_open
  refine ⟨hf.1, isHorFlatUpTo_of_replicate5 hO (contDiffOn_pderiv5_of_isOpen hO hf.1 0) ?_⟩
  intro k hk z hz hz1
  by_cases hle : k ≤ m
  · exact hf.2.2 (List.replicate k 1) (by simp [hle]) z hz hz1
  · have he : k = m + 1 := by omega
    subst k
    let L := List.replicate (m + 1) (1 : I)
    let H := iterPderiv5 L f
    have hHs : ContDiffOn ℝ ∞ H V := contDiffOn_iterPderiv5 hO hf.1 L
    have hHp (x : Vec5) (hx : x ∈ V) : H (x + P • basisVec5 0) = H x := by
      unfold H
      rw [← iterPderiv5_comp_translate hO (P • basisVec5 0) hf.1 L (c.euclideanDomain_generatorLine hx P)]
      exact iterPderiv5_congr_nhds L (by
        filter_upwards [hO.mem_nhds hx] with y hy
        exact hper y hy)
    have hl (t : ℝ) : z + t • basisVec5 0 ∈ V ∧ (z + t • basisVec5 0) 1 = 0 :=
      ⟨c.euclideanDomain_generatorLine hz t, (euclidean_generatorLine_radius z t).trans hz1⟩
    have hshift {G : Vec5 → ℝ} (hGs : ContDiffOn ℝ ∞ G V) (t : ℝ) :
        HasDerivAt (fun u : ℝ => G (z + u • basisVec5 0))
          (pderiv5 0 G (z + t • basisVec5 0)) t := by
      have hdf := (hGs.contDiffAt (hO.mem_nhds (hl t).1)).differentiableAt (by simp)
      have hγ : HasDerivAt (fun u : ℝ => z + u • basisVec5 0) (basisVec5 0) t := by
        simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const (basisVec5 0)).const_add z
      exact hdf.hasFDerivAt.comp_hasDerivAt t hγ
    let φ := fun t : ℝ => H (z + t • basisVec5 0)
    let ψ := fun t : ℝ => pderiv5 0 H (z + t • basisVec5 0)
    have hφ : ∀ t, HasDerivAt φ (ψ t) t := hshift hHs
    have hψ (t : ℝ) : HasDerivAt ψ 0 t := by
      have hd := hshift (contDiffOn_pderiv5_of_isOpen hO hHs 0) t
      have hzero : pderiv5 0 (pderiv5 0 H) (z + t • basisVec5 0) = 0 := by
        let x := z + t • basisVec5 0
        obtain ⟨hx, hr⟩ := hl t
        have hperm : ((0 : I) :: 0 :: L).Perm (List.replicate m 1 ++ [0, 0, 1]) := by
          have hL : L = (1 : I) :: List.replicate m 1 := rfl
          rw [hL]
          change ([0,0,1] ++ List.replicate m (1:I)).Perm (List.replicate m 1 ++ [0,0,1])
          exact List.perm_append_comm
        change iterPderiv5 (0 :: 0 :: L) f x = 0
        rw [iterPderiv5_perm hO hf.1 hperm hx, iterPderiv5_append]
        exact hmix.2.2 (List.replicate m 1) (by simp) x hx hr
      rw [hzero] at hd
      exact hd
    have hc : ∀ t, ψ t = ψ 0 := fun t =>
      is_const_of_deriv_eq_zero (fun u => (hψ u).differentiableAt) (fun u => (hψ u).deriv) t 0
    have hper' : Function.Periodic φ P := by
      intro t
      change H (z + (t + P) • basisVec5 0) = H (z + t • basisVec5 0)
      rw [add_smul, ← add_assoc]
      exact hHp _ (hl t).1
    have hd (t : ℝ) : HasDerivAt φ (ψ 0) t := by rw [← hc t]; exact hφ t
    have hzero := periodic_constant_derivative_zero hP hper' hd
    have he : ψ 0 = iterPderiv5 L (pderiv5 0 f) z := by
      dsimp only [ψ, H]
      rw [zero_smul, add_zero]
      have hrhs : iterPderiv5 L (pderiv5 0 f) z = iterPderiv5 (L ++ [0]) f z := by
        rw [iterPderiv5_append]; rfl
      rw [hrhs]
      exact iterPderiv5_perm hO hf.1 (List.perm_append_singleton 0 L).symm hz
    exact he.symm.trans hzero

/-- The actual angular vacuum equations propagate the refined mixed
generator-radial order through the angular metric. -/
theorem euclideanAngular_mixed_second_flat {Ω : ℝ} {g : MetricField} {m : ℕ}
    (hg : GaussianNullVacuumData4 S Ω g) (hΩ : Ω ≠ 0)
    (h : c.RefinedGeneratorJets g m) (a b : Fin 3) :
    IsUFlatUpTo c.euclideanDomain (m + 1)
      (pderiv5 0 (pderiv5 1 (fun x => c.euclideanMetric g x (angularIndex b) (angularIndex a)))) := by
  let V := c.euclideanDomain
  let G := c.euclideanMetric g
  let A := angularIndex a
  let B := angularIndex b
  let Γ := christoffel5 G
  let P := pderiv5 0 (pderiv5 1 (fun x => G x B A))
  have hO := c.euclideanDomain_open
  have hf := c.euclideanConnection_flat_refined hg h
  have hA := angularIndex_isAngular a
  have hB := angularIndex_isAngular b
  have hsp (d : Fin 3) : ¬ RadialAngularConnectionSlot (angularIndex d) B A := by
    simp [RadialAngularConnectionSlot, IsAngularIndex, A, B,
      (angularIndex_isAngular d).1, (angularIndex_isAngular d).2, hA.2, hB.2]
  have htr (i : I) : ¬ RadialAngularConnectionSlot i i A := by
    rcases (show i = 0 ∨ i = 1 ∨ IsAngularIndex i from by
      by_cases hi : i = 0
      · exact Or.inl hi
      · by_cases hj : i = 1
        · exact Or.inr (Or.inl hj)
        · exact Or.inr (Or.inr ⟨hi,hj⟩)) with rfl | rfl | hi
    · simp [RadialAngularConnectionSlot, IsAngularIndex]
    · exact connectionSlot_radial_good _ _
    · simp [RadialAngularConnectionSlot, IsAngularIndex, hi.1, hi.2, A, hA.2]
  let R := fun x : Vec5 =>
    (pderiv5 1 (fun y => Γ y 1 B A) x + (1 / 2 : ℝ) * P x +
      ∑ d : Fin 3, pderiv5 (angularIndex d) (fun y => Γ y (angularIndex d) B A) x) -
      (∑ i : I, pderiv5 B (fun y => Γ y i i A) x) +
      ∑ i : I, ∑ j : I, (Γ x i i j * Γ x j B A - Γ x i B j * Γ x j i A)
  have hR : IsUFlatUpTo V (m + 1) R :=
    (((c.euclidean_radialAngularConnection_principal_flat hg h a b).add hO
      (IsUFlatUpTo.sum Finset.univ hO fun d _ =>
        (hf (angularIndex d) B A (hsp d)).pderiv_tangential hO (angularIndex_ne_radial d))).sub hO
      (IsUFlatUpTo.sum Finset.univ hO fun i _ => (hf i i A (htr i)).pderiv_tangential hO hB.2)).add hO
      (IsUFlatUpTo.sum Finset.univ hO fun i _ => IsUFlatUpTo.sum Finset.univ hO fun j _ =>
        (c.euclideanAngular_traceProduct_flat hg hΩ h a b i j).sub hO
          (c.euclideanAngular_pairProduct_flat hg hΩ h a b i j))
  refine hR.congr_on hO fun x hx => ?_
  have he : (fun y => Γ y 0 B A) =ᶠ[𝓝 x] fun y => -(1 / 2 : ℝ) * pderiv5 1 (fun z => G z B A) y := by
    filter_upwards [hO.mem_nhds hx] with y hy
    dsimp only [Γ, G]
    rw [c.euclideanConnection_eq hg hy, c.euclideanMetric_partial hg hy]
    exact c.connection_upper_time_eq_radial hg hy B A
  have hd0 := pderiv5_congr_nhds he 0
  rw [pderiv5_const_mul (-(1 / 2 : ℝ))
    (((contDiffOn_pderiv5_of_isOpen hO (h.flat B A).1 1).contDiffAt
      (hO.mem_nhds hx)).differentiableAt (by simp)) 0] at hd0
  have hv := c.euclideanMetric_vacuum hg hx A B
  change (∑ i : I, ((pderiv5 i (fun y => Γ y i B A) x -
    pderiv5 B (fun y => Γ y i i A) x) +
    ∑ j : I, (Γ x i i j * Γ x j B A - Γ x i B j * Γ x j i A))) = 0 at hv
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hv
  have hsum : (∑ i : I, pderiv5 i (fun y => Γ y i B A) x) =
      pderiv5 0 (fun y => Γ y 0 B A) x + pderiv5 1 (fun y => Γ y 1 B A) x +
      ∑ d : Fin 3, pderiv5 (angularIndex d) (fun y => Γ y (angularIndex d) B A) x := by
    rw [Fin.sum_univ_five, Fin.sum_univ_three]
    change _ = pderiv5 0 (fun y => Γ y 0 B A) x +
      pderiv5 1 (fun y => Γ y 1 B A) x +
      (pderiv5 2 (fun y => Γ y 2 B A) x + pderiv5 3 (fun y => Γ y 3 B A) x +
        pderiv5 4 (fun y => Γ y 4 B A) x)
    ring
  change pderiv5 0 (fun y => Γ y 0 B A) x = -(1/2:ℝ)*P x at hd0
  rw [hsum, hd0] at hv
  change R x = P x
  unfold R
  linarith only [hv]

private theorem euclideanMetric_upgrade_all {Ω : ℝ} {g : MetricField} {m : ℕ}
    (hg : GaussianNullVacuumData4 S Ω g)
    (h : c.RefinedGeneratorJets g m)
    (ha : ∀ a b : Fin 3, IsUFlatUpTo c.euclideanDomain (m+2)
      (fun x=>c.euclideanMetric g x (angularIndex a) (angularIndex b)))
    (i j : I) :
    IsUFlatUpTo c.euclideanDomain (m+2) (fun x=>c.euclideanMetric g x i j) := by
  by_cases hi:i=0
  · subst i; exact (RefinedGeneratorJets.time_flat c h hg j).1
  by_cases hi':i=1
  · subst i; exact (c.euclideanMetric_radial_flat_all hg (m+2) j).1
  by_cases hj:j=0
  · subst j; exact (RefinedGeneratorJets.time_flat c h hg i).2
  by_cases hj':j=1
  · subst j; exact (c.euclideanMetric_radial_flat_all hg (m+2) i).2
  obtain ⟨a,rfl⟩ := exists_angularIndex_of_isAngular (show IsAngularIndex i from ⟨hi,hi'⟩)
  obtain ⟨b,rfl⟩ := exists_angularIndex_of_isAngular (show IsAngularIndex j from ⟨hj,hj'⟩)
  exact ha a b

/-- Full arbitrary-order vanishing of all actual normal-chart
generator jets at the true radius-zero hypersurface. -/
theorem euclideanMetric_flat_all {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (hΩ : Ω ≠ 0) (m : ℕ) (i j : I) :
    IsUFlatUpTo c.euclideanDomain m (fun x => c.euclideanMetric g x i j) := by
  have hp : ∀ n : ℕ, ∀ i j : I,
      IsUFlatUpTo c.euclideanDomain (n + 1) (fun x => c.euclideanMetric g x i j) := by
    intro n
    induction n with
    | zero => exact c.euclideanMetric_base_flat hg hΩ
    | succ n ih =>
      have hm := c.euclideanMetric_upgrade_mixed hg ih
      have hl := c.euclideanMetric_upgrade_lapse hg ih (fun b => (hm b).1)
      let h : c.RefinedGeneratorJets g n := ⟨ih, hm, hl⟩
      have hA (a b : Fin 3) :
          IsUFlatUpTo c.euclideanDomain (n + 2)
            (fun x => c.euclideanMetric g x (angularIndex a) (angularIndex b)) := by
        exact c.euclidean_periodic_upgrade_flat (HorizonShell4.period_pos hΩ)
          (fun x hx => congrFun (congrFun (c.euclideanMetric_periodic hg hΩ hx) (angularIndex a)) (angularIndex b))
          (ih (angularIndex a) (angularIndex b)) (c.euclideanAngular_mixed_second_flat hg hΩ h b a)
      exact c.euclideanMetric_upgrade_all hg h hA
  cases m with
  | zero => exact (hp 0 i j).mono_nat (by decide)
  | succ n => exact hp n i j

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
