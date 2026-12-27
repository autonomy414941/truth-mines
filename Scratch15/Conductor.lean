module

public import Scratch15.Residue
public import Scratch15.Germ
public import Scratch15.Spec15

/-!
# Local to global strong BSD

Over an arbitrary number field, assume the central statement and real
simple principal parts for the continued logarithmic derivative.
Then the global clause in the locked formulation is equivalent to
integrality of precisely those real numbers. The hypotheses are explicit.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Set
open TruthMines.Core.NumberTheory.EllipticArithmetic Selmer
open TruthMines.Results.BirchSwinnertonDyer

namespace Projection.Monodromy

def right : Set ℂ := {z : ℂ | 1 < z.re ∨ z = 1}

theorem right_connected : IsPreconnected right := by
  have hs : IsPreconnected {z : ℂ | 1 < z.re} :=
    (convex_halfSpace_gt Complex.reLm.isLinear 1).isPreconnected
  apply hs.subset_closure (fun _ h => Or.inl h)
  rintro z (h | rfl)
  · exact subset_closure h
  apply mem_closure_of_tendsto (Germ.path.mono_right nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp [show 0 < x from hx]

variable (F : IntermediateField ℚ ℂ) [NumberField F]
  (W : WeierstrassCurve F) [W.IsElliptic] {L Q : ℂ → ℂ}

structure AtCenter (L : ℂ → ℂ) : Prop where
  finite_sha : Finite (pointSha F W)
  branch : Germ.RightBranch W L
  holomorphic : AnalyticAt ℂ L 1
  rank : meromorphicOrderAt L 1 = (Module.finrank ℤ W.toAffine.Point : ℤ)
  leading : meromorphicTrailingCoeffAt L 1 = (bsdLeadingTerm F W : ℂ)

omit [W.IsElliptic] in
theorem match_euler (h : ∀ z : ℂ, 3/2 < z.re → L z = W.LSeries z) :
    L =ᶠ[𝓝 (2:ℂ)] fun z => W.LSeries z := by
  have ht : ∀ᶠ z : ℂ in 𝓝 (2:ℂ), 3/2 < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  filter_upwards [ht] with z hz
  exact h z hz

theorem central_iff (h : AtCenter F W L) (hq : Meromorphic Q)
    (he : logDeriv (fun z => W.LSeries z) =ᶠ[𝓝 (2:ℂ)] Q) :
    StrongBSD F W ↔ IntegralParts Q := by
  have h2 : 1 < (2:ℂ).re := by norm_num
  have ⟨ha, hn⟩ := h.branch.2 _ h2
  have hd := (logDeriv_congr_nhds (match_euler F W h.branch.1)).trans he
  constructor
  · rintro ⟨_,M,hm,_,_⟩
    exact (integral_iff ha hn hq hd).mpr
      ⟨M, hm.1, (match_euler F W h.branch.1).trans (match_euler F W hm.2.2).symm⟩
  · intro hi
    have hL : AnalyticOnNhd ℂ L right := by
      rintro z (hz | rfl)
      · exact (h.branch.2 z hz).1
      exact h.holomorphic
    obtain ⟨M,hm,hg⟩ := hi.integrateOn hL right_connected (Or.inl h2) hn hd
    have h1 := hg 1 (Or.inr rfl)
    have hu := h1.filter_mono (nhdsWithin_le_nhds (s:={(1:ℂ)}ᶜ))
    refine ⟨h.finite_sha, M, ⟨hm, h.holomorphic.congr h1, ?_⟩, ?_, ?_⟩
    · intro z hz
      exact (hg z (Or.inl (by linarith : 1 < z.re))).eq_of_nhds.symm.trans (h.branch.1 z hz)
    · exact (meromorphicOrderAt_congr hu).symm.trans h.rank
    · exact (meromorphicTrailingCoeffAt_congr_nhdsNE hu).symm.trans h.leading

theorem residues_iff (h : AtCenter F W L)
    (he : logDeriv (fun z => W.LSeries z) =ᶠ[𝓝 (2:ℂ)] Q)
    {b : ℂ → ℝ} (hb : ∀ z : ℂ, Principal Q z (b z)) :
    StrongBSD F W ↔ ∀ z : ℂ, ∃ n : ℤ, b z = n := by
  rw [central_iff F W h (fun z => (hb z).meromorphic) he]
  constructor
  · intro hi z
    obtain ⟨n, hn⟩ := hi z
    exact ⟨n, by exact_mod_cast (hb z).unique hn⟩
  · intro hi z
    obtain ⟨n, hn⟩ := hi z
    exact ⟨n, by simpa [hn] using hb z⟩

end Projection.Monodromy
