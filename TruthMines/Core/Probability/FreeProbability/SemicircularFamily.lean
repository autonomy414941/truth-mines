/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.CentralLimit
public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Algebra.Star.Pi
public import Mathlib.Algebra.BigOperators.Pi

/-! # A semicircular family realizing the joint free CLT

The selfadjoint normalized sum sequences generate a genuine unital star
subalgebra of the product algebra. Every element has a limit expectation,
and the limit is a normalized positive linear functional.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Filter Topology
open scoped BigOperators Topology
namespace TruthMines.Core.Probability.FreeProbability
variable {A : Type*} [Ring A] [Algebra ℂ A] {ι : Type*}


variable [StarRing A] [StarModule ℂ A]

def normalizedSequence (X : ℕ→ι→A) (i : ι) : ℕ→A := fun N=>normalizedSum X N i

def limitAlgebra (X : ℕ→ι→A) : StarSubalgebra ℂ (ℕ→A) :=
  StarAlgebra.adjoin ℂ (Set.range (normalizedSequence X))

def limitVariable (X : ℕ→ι→A) (i : ι) : limitAlgebra X :=
  ⟨normalizedSequence X i,StarAlgebra.subset_adjoin ℂ _ ⟨i,rfl⟩⟩

theorem normalizedSum_star (X : ℕ→ι→A) (hsa : ∀ i a,star (X i a)=X i a) (N : ℕ) (i : ι) :
    star (normalizedSum X N i)=normalizedSum X N i := by
  simp [normalizedSum,star_smul,star_sum,hsa,cltScale]

theorem limitVariable_star (X : ℕ→ι→A) (hsa : ∀ i a,star (X i a)=X i a) (i : ι) :
    star (limitVariable X i)=limitVariable X i := by
  apply Subtype.ext
  funext N
  exact normalizedSum_star X hsa N i

private theorem normalized_list_converges (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1)
    (X : ℕ→ι→A) (S : ℕ→Subalgebra ℂ A) (hFree : FreelyIndependent φ S)
    (hX : ∀ i a,X i a∈S i) (hSame : SameJointMoments φ X) (hz : ∀ i a,φ (X i a)=0)
    (l : List ι) : ∃ c : ℂ,Tendsto (fun N => φ ((l.map (normalizedSum X N)).prod)) atTop (𝓝 c) := by
  have h := free_central_limit_ordered (univ : Finset (Fin l.length)) φ hφ X S hFree hX hSame hz l.get
  unfold wordProd at h
  rw [Fin.sort_univ] at h
  have he (N : ℕ) : ((List.finRange l.length).map (fun a=>normalizedSum X N (l.get a))).prod=(l.map (normalizedSum X N)).prod := by
    change ((List.finRange l.length).map (normalizedSum X N ∘ l.get)).prod=_
    rw [← List.map_map,← List.ofFn_eq_map,List.ofFn_get]
  simp_rw [he] at h
  exact ⟨_,h⟩

theorem limitAlgebra_converges (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1)
    (X : ℕ→ι→A) (S : ℕ→Subalgebra ℂ A) (hFree : FreelyIndependent φ S)
    (hX : ∀ i a,X i a∈S i) (hSame : SameJointMoments φ X) (hz : ∀ i a,φ (X i a)=0)
    (hsa : ∀ i a,star (X i a)=X i a) (f : limitAlgebra X) :
    ∃ c : ℂ,Tendsto (fun N => φ (f.val N)) atTop (𝓝 c) := by
  classical
  let T := Set.range (normalizedSequence X)
  have hstar : star T ⊆ T := by
    intro u hu
    obtain ⟨i,hi⟩ := Set.mem_star.mp hu
    refine ⟨i,?_⟩
    have he : star (normalizedSequence X i)=normalizedSequence X i := by
      funext N
      exact normalizedSum_star X hsa N i
    rw [← he,hi,star_star]
  obtain ⟨f,hf_mem⟩ := f
  have hf : f∈(Submodule.span ℂ (Submonoid.closure T : Set (ℕ→A))) := by
    rw [← Algebra.adjoin_eq_span]
    change f ∈ Algebra.adjoin ℂ T
    have h := hf_mem
    change f ∈ Algebra.adjoin ℂ (T ∪ star T) at h
    rwa [Set.union_eq_self_of_subset_right hstar] at h
  change ∃ c : ℂ,Tendsto (fun N => φ (f N)) atTop (𝓝 c)
  clear hf_mem
  induction hf using Submodule.span_induction with
  | mem u hu =>
    have hw : ∃ l : List ι, u=(l.map (normalizedSequence X)).prod := by
      induction hu using Submonoid.closure_induction with
      | mem v hv =>
        obtain ⟨i,rfl⟩ := hv
        exact ⟨[i],by simp⟩
      | one => exact ⟨[],rfl⟩
      | mul v w _ _ hv hw =>
        obtain ⟨l,rfl⟩ := hv
        obtain ⟨m,rfl⟩ := hw
        exact ⟨l++m,by simp⟩
    obtain ⟨l,rfl⟩ := hw
    have he (N : ℕ) : (l.map (normalizedSequence X)).prod N=(l.map (normalizedSum X N)).prod := by
      exact (Pi.list_prod_apply N (l.map (normalizedSequence X))).trans (by simp [List.map_map,normalizedSequence,Function.comp_def])
    simp_rw [he]
    exact normalized_list_converges φ hφ X S hFree hX hSame hz l
  | zero => exact ⟨0,by simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(0:ℂ)) atTop (𝓝 0))⟩
  | add u v _ _ hu hv =>
    obtain ⟨c,hc⟩ := hu
    obtain ⟨d,hd⟩ := hv
    exact ⟨c+d,by simpa using hc.add hd⟩
  | smul a u _ hu =>
    obtain ⟨c,hc⟩ := hu
    exact ⟨a*c,by simpa [smul_eq_mul] using hc.const_mul a⟩

def limitState (φ : A→ₗ[ℂ] ℂ) (X : ℕ→ι→A)
    (h : ∀ f : limitAlgebra X, ∃ c : ℂ,Tendsto (fun N=>φ (f.val N)) atTop (𝓝 c)) :
    limitAlgebra X →ₗ[ℂ] ℂ where
  toFun f := limUnder atTop (fun N=>φ (f.val N))
  map_add' u v := by
    have hu := tendsto_nhds_limUnder (h u)
    have hv := tendsto_nhds_limUnder (h v)
    exact (show Tendsto (fun N=>φ ((u+v).val N)) atTop
      (𝓝 (limUnder atTop (fun N=>φ (u.val N))+limUnder atTop (fun N=>φ (v.val N)))) by
      simpa using hu.add hv).limUnder_eq
  map_smul' a u := by
    have hu := tendsto_nhds_limUnder (h u)
    exact (show Tendsto (fun N=>φ ((a • u).val N)) atTop
      (𝓝 (a*limUnder atTop (fun N=>φ (u.val N)))) by
      simpa [smul_eq_mul] using hu.const_mul a).limUnder_eq

theorem limitState_one (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (X : ℕ→ι→A)
    (h : ∀ f : limitAlgebra X, ∃ c : ℂ,Tendsto (fun N=>φ (f.val N)) atTop (𝓝 c)) :
    limitState φ X h 1=1 := by
  change limUnder atTop (fun N : ℕ=>φ (1:A))=1
  rw [hφ]
  exact tendsto_const_nhds.limUnder_eq

theorem limitState_positive (φ : A→ₗ[ℂ] ℂ) (hpos : ∀ a,0≤(φ (star a*a)).re ∧ (φ (star a*a)).im=0)
    (X : ℕ→ι→A)
    (h : ∀ f : limitAlgebra X, ∃ c : ℂ,Tendsto (fun N=>φ (f.val N)) atTop (𝓝 c))
    (f : limitAlgebra X) :
    0≤(limitState φ X h (star f*f)).re ∧ (limitState φ X h (star f*f)).im=0 := by
  have ht := tendsto_nhds_limUnder (h (star f*f))
  have hr := (Complex.continuous_re.tendsto _).comp ht
  have hi := (Complex.continuous_im.tendsto _).comp ht
  constructor
  · exact le_of_tendsto_of_tendsto' tendsto_const_nhds hr (fun N=>(hpos (f.val N)).1)
  · exact tendsto_nhds_unique hi (show Tendsto (fun N=>(φ ((star f*f).val N)).im) atTop (𝓝 0) by
      have he (N : ℕ) : (φ ((star f*f).val N)).im=0 := (hpos (f.val N)).2
      simp_rw [he]; exact tendsto_const_nhds)

def IsSemicircularFamily (ψ : A→ₗ[ℂ] ℂ) (Y : ι→A) (c : ι→ι→ℂ) : Prop :=
  (∀ i,star (Y i)=Y i) ∧
  ∀ (n : ℕ) (color : Fin n→ι),
    ψ (wordProd univ (Y∘color))=semicircularMoment c univ color

theorem limitState_semicircular (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1)
    (X : ℕ→ι→A) (S : ℕ→Subalgebra ℂ A) (hFree : FreelyIndependent φ S)
    (hX : ∀ i a,X i a∈S i) (hSame : SameJointMoments φ X) (hz : ∀ i a,φ (X i a)=0)
    (hsa : ∀ i a,star (X i a)=X i a)
    (h : ∀ f : limitAlgebra X, ∃ c : ℂ,Tendsto (fun N=>φ (f.val N)) atTop (𝓝 c)) :
    IsSemicircularFamily (limitState φ X h) (limitVariable X) (fun i j=>φ (X 0 i*X 0 j)) := by
  refine ⟨limitVariable_star X hsa,?_⟩
  intro n color
  have ht := free_central_limit_ordered (univ : Finset (Fin n)) φ hφ X S hFree hX hSame hz color
  have he (N : ℕ) :
      (wordProd (univ : Finset (Fin n)) (limitVariable X ∘ color)).val N =
        wordProd univ (fun a=>normalizedSum X N (color a)) := by
    unfold wordProd
    let e : limitAlgebra X →* A :=
      (Pi.evalMonoidHom (fun _ : ℕ=>A) N).comp (limitAlgebra X).toSubalgebra.val.toMonoidHom
    change e ((univ.sort.map (limitVariable X ∘ color)).prod)=_
    rw [map_list_prod,List.map_map]
    rfl
  change limUnder atTop (fun N=>φ ((wordProd univ (limitVariable X∘color)).val N))=_
  simp_rw [he]
  exact ht.limUnder_eq

/-- Nica--Speicher Theorem 8.17: convergence of every joint moment to those of
an actual semicircular family in a unital star algebra with a positive state. -/
theorem free_central_limit (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1)
    (hpos : ∀ a,0≤(φ (star a*a)).re ∧ (φ (star a*a)).im=0)
    (X : ℕ→ι→A) (S : ℕ→Subalgebra ℂ A) (hFree : FreelyIndependent φ S)
    (hX : ∀ i a,X i a∈S i) (hSame : SameJointMoments φ X) (hz : ∀ i a,φ (X i a)=0)
    (hsa : ∀ i a,star (X i a)=X i a) :
    ∃ ψ : limitAlgebra X →ₗ[ℂ] ℂ, ψ 1=1 ∧
      (∀ a,0≤(ψ (star a*a)).re ∧ (ψ (star a*a)).im=0) ∧
      IsSemicircularFamily ψ (limitVariable X) (fun i j=>φ (X 0 i*X 0 j)) ∧
      ∀ (n : ℕ) (color : Fin n→ι),
        Tendsto (fun N=>φ (wordProd univ (fun a=>normalizedSum X N (color a)))) atTop
          (𝓝 (ψ (wordProd univ (limitVariable X∘color)))) := by
  let h := limitAlgebra_converges φ hφ X S hFree hX hSame hz hsa
  let ψ := limitState φ X h
  have hs := limitState_semicircular φ hφ X S hFree hX hSame hz hsa h
  refine ⟨ψ,limitState_one φ hφ X h,limitState_positive φ hpos X h,hs,?_⟩
  intro n color
  rw [hs.2 n color]
  exact free_central_limit_ordered univ φ hφ X S hFree hX hSame hz color

end TruthMines.Core.Probability.FreeProbability
