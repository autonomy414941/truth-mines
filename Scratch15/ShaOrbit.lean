module

public import Scratch15.Count

/-! Finiteness of the entire group from bounded finite-level orders.
Compactness of the Galois group makes the orbit of a cocycle finite.
Summing the orbit gives a coboundary. -/
@[expose] public section

noncomputable section
set_option autoImplicit false

open TruthMines.Core.NumberTheory.EllipticArithmetic
open groupCohomology ContinuousCohomology Selmer
open Filter Set Topology
open scoped Classical

namespace Projection.Count

section Orbit

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] {A : Rep ℤ G}

theorem orbit_torsion (z : cocycles₁ A) (hz : IsLocallyConstant (z : G → A)) :
    ∃ n : ℕ, 0 < n ∧ n • H1π A z = 0 := by
  let S := Set.range (z : G → A)
  let : Fintype S := hz.range_finite.fintype
  let : Nonempty S := ⟨⟨z 1,1,rfl⟩⟩
  have hc := (mem_cocycles₁_iff _).mp z.prop
  let t : A := ∑ a : S, (a : A)
  refine ⟨Fintype.card S, Fintype.card_pos, ?_⟩
  rw [← map_nsmul, H1π_eq_zero_iff]
  refine ⟨-t,?_⟩
  funext g
  let f (a : S) : S := ⟨A.ρ g a + z g, by
    obtain ⟨x,hx⟩ := a.prop
    exact ⟨g*x, by rw [← hx]; exact hc g x⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨_,x,rfl⟩
    refine ⟨⟨z (g⁻¹*x),g⁻¹*x,rfl⟩,Subtype.ext ?_⟩
    exact (hc g (g⁻¹*x)).symm.trans (by simp)
  have ht : A.ρ g t + Fintype.card S • z g = t := by
    have he := (Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hf,hf⟩).sum_comp
      (fun a : S => (a : A))
    change ∑ a : S, (A.ρ g a + z g) = t at he
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,← map_sum] at he
    exact he
  change A.ρ g (-t) - (-t) = Fintype.card S • z g
  rw [map_neg, sub_neg_eq_add]
  exact neg_add_eq_iff_eq_add.mpr ht.symm

theorem native_torsion [IsTopologicalGroup G] (A : Rep ℤ G)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a)) (x : nativeH1 A) :
    ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
  let e := discreteH1Comparison A hA
  obtain ⟨z,hz,he⟩ := (mem_continuousClasses_iff A (e x).val).1 (e x).prop
  obtain ⟨n,hn,hd⟩ := orbit_torsion z hz
  refine ⟨n,hn,e.injective ?_⟩
  rw [map_nsmul,map_zero]
  apply Subtype.ext
  change n • (e x).val = 0
  rwa [← he]

end Orbit

variable (F : IntermediateField ℚ ℂ) [NumberField F]
    (W : WeierstrassCurve F) [W.IsElliptic]

omit [W.IsElliptic] in
theorem sha_eventually (x : pointSha F W) :
    ∀ᶠ k : ℕ in atTop, x ∈ pointShaN F W k.factorial := by
  obtain ⟨n,hn,hx⟩ := native_torsion (pointRep W) (locallyConstant_pointOrbit W) x.val
  filter_upwards [eventually_ge_atTop n] with k hk
  change (k.factorial:ℤ) • x = 0
  rw [natCast_zsmul]
  apply Subtype.ext
  change k.factorial • x.val = 0
  obtain ⟨d,hd⟩ := Nat.dvd_factorial hn hk
  rw [hd,Nat.mul_comm,mul_smul,hx,smul_zero]

theorem sha_grows [Infinite (pointSha F W)] :
    Tendsto (fun n : ℕ => Nat.card (pointShaN F W n.factorial)) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  let f := Infinite.natEmbedding (pointSha F W)
  have hh : ∀ᶠ n : ℕ in atTop, ∀ i : Fin b, f i ∈ pointShaN F W n.factorial :=
    eventually_all.mpr (fun i => sha_eventually F W _)
  filter_upwards [hh] with n hn
  let : Finite (pointShaN F W n.factorial) := finite_pointShaN F W (Nat.factorial_ne_zero n)
  rw [← Nat.card_fin b]
  exact Nat.card_le_card_of_injective (fun i : Fin b => (⟨f i,hn i⟩ : pointShaN F W n.factorial))
    (fun _ _ he => Fin.val_injective (f.injective (congrArg Subtype.val he)))

theorem sha_inverse :
    Tendsto (fun n : ℕ => (Nat.card (pointShaN F W n.factorial) : ℝ)⁻¹)
      atTop (𝓝 (Nat.card (pointSha F W) : ℝ)⁻¹) := by
  cases finite_or_infinite (pointSha F W) with
  | inl hf =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.card (pointSha F W))] with n hn
    have hh : pointShaN F W n.factorial = ⊤ := by
      refine (AddSubgroup.eq_top_iff' _).mpr fun x => ?_
      change (n.factorial : ℤ) • x = 0
      obtain ⟨d,hd⟩ := Nat.dvd_factorial Nat.card_pos hn
      rw [natCast_zsmul,hd,Nat.mul_comm,mul_smul,card_nsmul_eq_zero',smul_zero]
    simp [hh]
  | inr hi =>
    rw [Nat.card_eq_zero_of_infinite, Nat.cast_zero, inv_zero]
    exact tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (sha_grows F W))

end Projection.Count
