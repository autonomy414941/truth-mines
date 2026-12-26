module

public import TruthMines.Results.SubWeyl.Gaussian

/-!
# The stationary region

On a product of compact neighborhoods, the quotient
(x - x(z))/(f'(x) - z) is a smooth coefficient. We construct it
as the reciprocal of a smooth divided difference, including at a
zero of the denominator.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Set
open scoped ContDiff

theorem block {X : Type} [TopologicalSpace X] [LocallyCompactSpace X]
    {x : X} {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ K ∈ 𝓝 x, IsCompact K ∧ K ⊆ interior s := by
  obtain ⟨K,hK,hx,hi⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hs)
  exact ⟨K, mem_interior_iff_mem_nhds.mp hx,hK,hi⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Saddle

variable {P : Chart E} (S : Saddle P)

def reduced (e : E) (z x : ℝ) := P.f e x - z*x - S.phase e z

theorem reduced_smooth (e : E) : Joint (S.reduced e) := by
  have h := P.smooth.slice e
  have hg := S.phase_smooth.slice e
  exact ((h.comp contDiff_snd).sub (contDiff_fst.mul contDiff_snd)).sub (hg.comp contDiff_fst)

theorem reduced_dx (e : E) (z x : ℝ) :
    deriv (S.reduced e z) x = deriv (P.f e) x - z := by
  have h := (((P.smooth.diff e x).hasDerivAt.sub
    ((hasDerivAt_id' x).const_mul z)).sub_const (S.phase e z)).deriv
  rwa [mul_one] at h

theorem reduced_dz (e : E) (z x : ℝ) (hi : deriv (P.f e) (S.x e z) = z) :
    deriv (fun u => S.reduced e u x) z = -(x-S.x e z) := by
  have h := ((((hasDerivAt_id' z).mul_const x).const_sub (P.f e x)).sub
    (S.phase_smooth.diff e z).hasDerivAt).deriv
  refine h.trans ?_
  rw [S.phase_deriv hi]
  ring

def gap (q : E × ℝ) (x : ℝ) :=
  secant (fun e => deriv (P.f e)) (q.1,x-S.x q.1 q.2) (S.x q.1 q.2)

theorem gap_center : S.gap (P.a,P.z) P.c ≠ 0 := by
  simp only [gap,S.center,sub_self,secant_zero]
  exact P.law.curvature

theorem gap_eq (e : E) (z x : ℝ) (hi : deriv (P.f e) (S.x e z) = z) :
    (x-S.x e z)*S.gap (e,z) x = deriv (S.reduced e z) x := by
  unfold gap
  rw [P.smooth.dx.secant_eq, add_sub_cancel, hi, S.reduced_dx]

variable [FiniteDimensional ℝ E]

theorem gap_smooth : Joint S.gap := by
  have h := P.smooth.dx.secant_smooth
  have hu : ContDiff ℝ ∞ (fun d : (E × ℝ) × ℝ => S.x d.1.1 d.1.2) :=
    ContDiff.comp S.smooth contDiff_fst
  unfold Joint at h
  exact h.comp (((contDiff_fst.comp contDiff_fst).prodMk
    (contDiff_snd.sub hu)).prodMk hu)

end Saddle

variable {P : Chart E} {S : Saddle P}

/-- A smooth version of the quotient, with the interval for the critical
value strictly bigger than the retained dual support. -/
structure Zone (S : Saddle P) where
  A : Set E
  I : Set ℝ
  K : Set ℝ
  a : A ∈ 𝓝 P.a
  z : I ∈ 𝓝 P.z
  c : K ∈ 𝓝 P.c
  ca : IsCompact A
  ci : IsCompact I
  ck : IsCompact K
  R : E × ℝ → ℝ → ℂ
  smooth : Joint R
  valid : ∀ e ∈ A, ∀ z ∈ I, ∀ᶠ u in 𝓝 z, deriv (P.f e) (S.x e u) = u ∧
    ∀ x ∈ K, (↑(deriv (S.reduced e u) x) : ℂ) * R (e,u) x = ↑(x-S.x e u)

theorem Saddle.zone [FiniteDimensional ℝ E] (S : Saddle P) : Nonempty (Zone S) := by
  obtain ⟨r,hr,he⟩ := smooth_inverse_at S.gap_center
  have hg := (S.gap_smooth.continuous.tendsto ((P.a,P.z),P.c)).eventually (he.and (eventually_ne_nhds S.gap_center))
  obtain ⟨U,hu,V,hv,h⟩ := mem_nhds_prod_iff.mp hg
  obtain ⟨A,ha,I,hi,h'⟩ := mem_nhds_prod_iff.mp (inter_mem hu S.inverse)
  obtain ⟨A',ha',ca,ua⟩ := block ha
  obtain ⟨I',hi',ci,ui⟩ := block hi
  obtain ⟨K,hk,ck,uv⟩ := block hv
  refine ⟨A',I',K,ha',hi',hk,ca,ci,ck,
    fun p x => ↑(r (S.gap p x)),Joint.complexify (ContDiff.comp hr S.gap_smooth),?_⟩
  intro e he' z hz
  have ha₁ := interior_subset (ua he')
  filter_upwards [mem_interior_iff_mem_nhds.mp (ui hz)] with u hu'
  obtain ⟨hu₁,hi₁⟩ := h' (show (e,u) ∈ A ×ˢ I from ⟨ha₁,hu'⟩)
  change deriv (P.f e) (S.x e u) = u at hi₁
  refine ⟨hi₁,?_⟩
  intro x hx
  obtain ⟨hx',hn⟩ := h (show ((e,u),x) ∈ U ×ˢ V from ⟨hu₁,interior_subset (uv hx)⟩)
  change r (S.gap (e,u) x) = (S.gap (e,u) x)⁻¹ at hx'
  rw [hx',← Complex.ofReal_mul,← S.gap_eq _ _ _ hi₁]
  congr 1
  change S.gap (e,u) x ≠ 0 at hn
  rw [mul_inv_cancel_right₀ hn]

end TruthMines.Results.SubWeyl
