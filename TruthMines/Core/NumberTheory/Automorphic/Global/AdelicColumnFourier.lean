/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Arith.Thesis.Poisson
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Ring

/-!
# Fourier uniqueness on the compact quotients of adelic columns

Part of the all-rank adelic cuspidal Whittaker reconstruction.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Global

open Filter MeasureTheory Set NumberField
open TruthMines.Core.NumberTheory.Arith
open scoped Classical Topology BigOperators

section CompactAdditiveFourier

variable {G Γ : Type*} [AddCommGroup G] [AddCommGroup Γ] [TopologicalSpace G]
  [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G]
  {H : AddSubgroup G} [Countable H] [CompactSpace (G ⧸ H)]
  {μ : Measure G} [μ.IsAddHaarMeasure] {s : Set G}

theorem quotient_zero_of_fourier_zero (hs : IsAddFundamentalDomain H s μ)
    (hvol : μ s = 1) (χ : Γ → AddChar G ℂ) (hc : ∀ i, Continuous (χ i))
    (h0 : ∀ x, χ 0 x = 1)
    (hadd : ∀ i j x, χ (i+j) x = χ i x * χ j x)
    (hn : ∀ i x, ‖χ i x‖ = 1) (hper : ∀ i (h : H), χ i h = 1)
    (hsep : ∀ x, (∀ i, χ i x = 1) → x ∈ H)
    (hne : ∀ i, i ≠ 0 → ∃ x, χ i x ≠ 1)
    (f : G → ℂ) (hf : Continuous f) (hp : ∀ (h : H) x, f (h +ᵥ x) = f x)
    (hz : ∀ i, ∫ x in s, f x * χ (-i) x ∂μ = 0) :
    f = 0 := by
  funext x
  let g : G → ℂ := fun y => f (x+y)
  have hg : Continuous g := hf.comp (continuous_const.add continuous_id)
  have hgp (q : H) (y : G) : g (q+ᵥy) = g y := by
    change f (x+(q.val+y)) = f (x+y)
    rw [show x+(q.val+y) = q.val+(x+y) by abel]
    exact hp q (x+y)
  have hg0 (a : Γ) : (∫ y in s, g y * χ (-a) y ∂μ) = 0 := by
    let F : G → ℂ := fun y => f y * χ (-a) y
    have hFp (q : H) (y : G) : F (q+ᵥy) = F y := by
      change f (q+ᵥy) * χ (-a) (q.val+y) = f y * χ (-a) y
      rw [hp,AddChar.map_add_eq_mul,hper,one_mul]
    have hshift := (Thesis.shift_add hs F hFp x).2
    have he (y : G) : g y * χ (-a) y = χ (-a) (-x) * F (x+y) := by
      have hχ : χ (-a) (-x) * χ (-a) (x+y) = χ (-a) y := by
        rw [← AddChar.map_add_eq_mul,neg_add_cancel_left]
      simp only [g,F]
      rw [← hχ]
      ring
    simp_rw [he]
    rw [integral_const_mul,hshift]
    change χ (-a) (-x) * (∫ y in s, f y * χ (-a) y ∂μ) = 0
    rw [hz,mul_zero]
  have hmeas : μ s ≠ ⊤ := by rw [hvol]; exact ENNReal.one_ne_top
  have he := Thesis.quotient_series hs hmeas χ hc h0 hadd hn hper hsep hne g hg hgp
    (fun _ => 0) (by simp) hg0
  simpa [g,Measure.real,hvol] using he.symm

end CompactAdditiveFourier

section AdelicTupleFourier

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

def tuplePrincipal : AddSubgroup (ι → Adele K) :=
  AddSubgroup.pi Set.univ (fun _ => Adele.principal K)

omit [Fintype ι] in
theorem mem_tuplePrincipal {x : ι → Adele K} :
    x ∈ tuplePrincipal ↔ ∀ i, x i ∈ Adele.principal K := by
  simp [tuplePrincipal,AddSubgroup.mem_pi]

instance tuplePrincipal_countable : Countable (tuplePrincipal (K := K) (ι := ι)) :=
  Function.Injective.countable
    (f := fun x i => (⟨x.val i,mem_tuplePrincipal.mp x.property i⟩ : Adele.principal K))
    (fun _ _ h => Subtype.ext (funext fun i => congrArg (fun z : ι → Adele.principal K => (z i).val) h))

def tupleFrequency (a : ι → K) : AddChar (ι → Adele K) ℂ where
  toFun x := Adele.psi (∑ i, algebraMap K (Adele K) (a i)*x i)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    change Adele.psi (∑ i, algebraMap K (Adele K) (a i)*(x i + y i)) = _
    simp only [mul_add,Finset.sum_add_distrib,AddChar.map_add_eq_mul]

@[simp]
theorem tupleFrequency_single_left (i : ι) (a : K) (x : ι → Adele K) :
    tupleFrequency (Pi.single i a) x = Adele.psi (algebraMap K (Adele K) a*x i) := by
  let b : ι → K := Pi.single i a
  have hz (j : ι) (hj : j ≠ i) : algebraMap K (Adele K) (b j)*x j = 0 := by
    have hb : b j = 0 := Pi.single_eq_of_ne hj _
    rw [hb,map_zero,zero_mul]
  have hi : b i = a := Pi.single_eq_same _ _
  have he : (∑ j : ι, algebraMap K (Adele K) (b j)*x j) = algebraMap K (Adele K) a*x i := by
    rw [Finset.sum_eq_single i (fun j _ h => hz j h) (by simp),hi]
  have ht : tupleFrequency b x = Adele.psi (∑ j : ι, algebraMap K (Adele K) (b j)*x j) :=
    rfl
  exact ht.trans (congrArg (fun z : Adele K => Adele.psi z) he)

@[simp]
theorem tupleFrequency_single_right (i : ι) (a : ι → K) (x : Adele K) :
    tupleFrequency a (Pi.single i x) = Adele.psi (algebraMap K (Adele K) (a i)*x) := by
  change Adele.psi (∑ j : ι, algebraMap K (Adele K) (a j)*(Pi.single i x : ι → Adele K) j) = _
  apply congrArg Adele.psi
  have hz (j : ι) (hj : j ≠ i) :
      algebraMap K (Adele K) (a j)*(Pi.single i x : ι → Adele K) j = 0 := by
    rw [Pi.single_eq_of_ne hj,mul_zero]
  rw [Finset.sum_eq_single i (fun j _ h => hz j h) (by simp),Pi.single_eq_same]

private theorem tupleFrequency_period (a : ι → K)
    (q : tuplePrincipal (K := K) (ι := ι)) : tupleFrequency a q.val = 1 := by
  have h (i : ι) : ∃ b : K, q.val i = algebraMap K (Adele K) b := by
    obtain ⟨b,hb⟩ := mem_tuplePrincipal.mp q.property i
    exact ⟨b,hb.symm⟩
  choose b hb using h
  change Adele.psi (∑ i, algebraMap K (Adele K) (a i)*q.val i) = 1
  simp_rw [hb, ← map_mul, ← map_sum]
  exact Adele.psi_diag _

omit [Fintype ι] in
private theorem existsUnique_tupleDomain {s : Set (Adele K)}
    (hu : ∀ x : Adele K, ∃! q : Adele.principal K, q +ᵥ x ∈ s)
    (x : ι → Adele K) : ∃! q : tuplePrincipal (K := K) (ι := ι),
      q +ᵥ x ∈ Set.pi Set.univ (fun _ => s) := by
  choose q hq huniq using fun i => hu (x i)
  let y : tuplePrincipal (K := K) (ι := ι) :=
    ⟨fun i => (q i).val, mem_tuplePrincipal.mpr fun i => (q i).property⟩
  refine ⟨y,?_,?_⟩
  · exact fun i _ => hq i
  · intro z hz
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (huniq i ⟨z.val i,mem_tuplePrincipal.mp z.property i⟩ (hz i (mem_univ i)))

omit [Fintype ι] in
private theorem tupleCompactQuotient {s C : Set (Adele K)} (hC : IsCompact C) (hsC : s ⊆ C)
    (hu : ∀ x : Adele K, ∃! q : Adele.principal K, q +ᵥ x ∈ s) :
    CompactSpace ((ι → Adele K) ⧸ tuplePrincipal) := by
  let H : AddSubgroup (ι → Adele K) := tuplePrincipal
  let q := QuotientAddGroup.mk' H
  have qcont : Continuous q := QuotientAddGroup.continuous_mk
  have hImg : q '' (Set.pi Set.univ (fun _ => C)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨x,rfl⟩ := (QuotientAddGroup.isQuotientMap_mk H).surjective y
    obtain ⟨γ,hγ,_⟩ := existsUnique_tupleDomain hu x
    refine ⟨γ.val+x,fun i hi => hsC (hγ i hi),?_⟩
    have hq : q γ.val = 0 := (QuotientAddGroup.eq_zero_iff _).mpr γ.property
    rw [map_add,hq,zero_add]
    rfl
  exact ⟨hImg ▸ (isCompact_univ_pi (fun _ => hC)).image qcont⟩

/-- Fourier uniqueness over the exact compact quotient of an adelic column
by its rational column. This needs no assumption on nonzero coefficients
being absolutely summable. -/
theorem tupleFourier_zero_of_coefficients_zero {s C : Set (Adele K)}
    (hs : MeasurableSet s) (hC : IsCompact C) (hsC : s ⊆ C)
    (hu : ∀ x : Adele K, ∃! q : Adele.principal K, q +ᵥ x ∈ s)
    (hvol : Adele.dx K s = 1)
    (f : (ι → Adele K) → ℂ) (hf : Continuous f)
    (hp : ∀ (q : tuplePrincipal (K := K) (ι := ι)) x, f (q +ᵥ x) = f x)
    (hz : ∀ a : ι → K, ∫ x in Set.pi Set.univ (fun _ => s),
      f x * tupleFrequency (-a) x ∂(Measure.pi fun _ : ι => Adele.dx K) = 0) :
    f = 0 := by
  let := tupleCompactQuotient (ι := ι) hC hsC hu
  let μ := Measure.pi (fun _ : ι => Adele.dx K)
  let S := Set.pi Set.univ (fun _ : ι => s)
  have hS : IsAddFundamentalDomain (tuplePrincipal (K := K) (ι := ι)) S μ :=
    .mk' (MeasurableSet.univ_pi (fun _ => hs)).nullMeasurableSet (existsUnique_tupleDomain hu)
  have hv : μ S = 1 := by simp [μ,S,Measure.pi_pi,hvol]
  refine quotient_zero_of_fourier_zero hS hv tupleFrequency ?_ ?_ ?_ ?_ tupleFrequency_period
    ?_ ?_ f hf hp hz
  · intro a
    exact Adele.continuous_psi.comp (continuous_finsetSum _ (fun i _ =>
      continuous_const.mul (continuous_apply i)))
  · intro x
    change Adele.psi (∑ i : ι, algebraMap K (Adele K) ((0 : ι → K) i)*x i) = 1
    simp
  · intro a b x
    change Adele.psi (∑ i : ι, algebraMap K (Adele K) (a i+b i)*x i) = _
    simp only [map_add,add_mul,Finset.sum_add_distrib,AddChar.map_add_eq_mul]
    rfl
  · intro a x
    exact Adele.norm_psi _
  · intro x hx
    apply mem_tuplePrincipal.mpr
    intro i
    exact Adele.psi_separates (x i) (fun ai => by simpa only [tupleFrequency_single_left, mul_comm] using hx (Pi.single i ai))
  · intro a ha
    have hi : ∃ i, a i ≠ 0 := by
      by_contra! h
      exact ha (funext h)
    obtain ⟨i, h⟩ := hi
    obtain ⟨x,hx⟩ := Thesis.psi_nondegenerate (a i) h
    exact ⟨Pi.single i x, by simpa only [tupleFrequency_single_right] using hx⟩


end AdelicTupleFourier

end TruthMines.Core.NumberTheory.Automorphic.Global
