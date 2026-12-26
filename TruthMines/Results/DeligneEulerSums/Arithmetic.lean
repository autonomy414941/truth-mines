module

public import TruthMines.Results.DeligneEulerSums.TransportPath
public import TruthMines.Results.DeligneEulerSums.LogArrows
import TruthMines.Core.NumberTheory.Transcendence.MixedTate.Actor.Proof
import TruthMines.Core.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations
import TruthMines.Core.NumberTheory.Transcendence.Proofs.ZetaAndExponentials
import TruthMines.Core.NumberTheory.Transcendence.Proofs.HoffmanBasis

/-!
# Arithmetic motion of the ordinary path

The extra coordinates comprise a family of logarithms and the diagonal
of a number field. Only elements fixing that field need to preserve its
coordinates. All Galois elements act on the logarithm coordinates.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.DeligneEulerSums

open TruthMines.Core.NumberTheory.Transcendence Curves PadicLogarithms
open MixedTate.Hoffman Arithmetic

variable {I : Type} {K : IntermediateField ℚ ℂ}

/-- Simultaneous movement of the two paths and the logarithms. -/
structure Translations {r : Actor associator Gamma} (k : Shift r)
    (B : Series₂) (K : IntermediateField ℚ ℂ) (L : LogData Q I)
    (u v : Gamma → I ⊕ K → ℂ) : Prop where
  joint : Joint k B u v
  fixed (s : Gamma) (hs : s.val ∈ GK K) (z : K) :
    u s (.inr z) = z.val ∧ v s (.inr z) = z.val
  prescribed : ∃ D : ℕ, 0 < D ∧ ∀ b : I → ℕ, ∃ s : Gamma, r.χ s = 1 ∧
    ∀ i, u s (.inl i) = L.ell i ∧ v s (.inl i) = L.ell i + period * (D * (b i:ℂ))

namespace Mark

variable (m : Mark)

theorem poles_over {F : IntermediateField ℚ ℂ} (hq : (m.ξ : ℂ) ∈ F) :
    ∃ P : Bool ↪ F, poleMap P (algebraMap F ℂ) = m.p := by
  let inc := algebraMap F ℂ
  let a : F := ⟨_,hq⟩
  have ha : a ≠ 0 := by
    intro e
    have := congrArg inc e
    rw [map_zero] at this
    exact m.ξ.ne_zero this
  refine ⟨liPole (Units.mk0 a ha), ?_⟩
  ext i
  cases i
  · exact map_zero inc
  · exact map_inv₀ inc a

theorem rational_poles (hq : (m.ξ : ℂ) ∈ Q) :
    ∃ P : Bool ↪ Q, poleMap P (algebraMap Q ℂ) = m.p := m.poles_over hq

theorem motion [NumberField K] [Fintype I] [Nonempty I]
    (hq : (m.ξ : ℂ) ∈ Q) (hK : Complex.I ∈ K) (L : LogData Q I)
    (hne : ∀ i, L.alpha i ≠ 1)
    (hi : ∀ a : I → ℤ, ∏ i, L.alpha i ^ a i = 1 → a = 0) :
    ∃ (r : Actor associator Gamma) (k : Shift r) (u v : Gamma → I ⊕ K → ℂ),
      Translations k m.path.val K L u v := by
  classical
  let : CurveTopo := CurveTopo.assembled
  let : Curves.Perfect := Curves.Perfect.assembled
  let : FreeLine := FreeLine.assembled
  let : ProGalois := ProGalois.assembled
  let : Drive.Closure := Drive.Closure.assembled
  let : CoverReady False := CoverReadyQual.assembled
  have d : LoopD.DQual := @LoopD.DQual.assembled
  obtain ⟨T,ht⟩ := scalingWithChar d
  choose V hv using fun i => realize_log L i (hne i)
  let fixed (s : Gamma) (z : K) := if s.val ∈ GK K then z.val else 0
  let u (s : Gamma) : I ⊕ K → ℂ := Sum.elim L.ell (fixed s)
  let v (s : Gamma) : I ⊕ K → ℂ := Sum.elim (logTarget L V s) (fixed s)
  have ha : m.model.Attached emb T.char u v := by
    obtain ⟨P,hP⟩ := m.rational_poles hq
    let z : poleDomain (poleMap P inc) := ⟨1, hP.symm ▸ m.base_mem⟩
    refine Middle.ordinary_paths P z ⟨1, map_one inc⟩ m.model rfl m.model_A
      (m.loops _ hP z rfl) T u v ?_
    intro J _ _ W hW s
    obtain ⟨G, hw, hc, hb, hl, hf⟩ := log_arrows L hK d hv hW s
    rw [ht]
    refine ⟨G,hw,hc,hb,?_⟩
    rintro (i|a)
    · exact hl i
    · change G.edge (fixed s a) (fixed s a)
      unfold fixed
      split
      · exact hf ‹_› a
      · exact G.zero
  have he : ∃ r : Actor associator Gamma, r.ι = emb ∧ r.χ = T.char ∧
      ∃ k : Shift r, Joint k m.path.val u v := by
    have hh := joint_of_attached ha
    rw [m.model_A] at hh
    exact hh
  obtain ⟨r, -, hr, k, hk⟩ := he
  refine ⟨r,k,u,v,hk,?_,?_⟩
  · intro s hs z
    simp [u, v, fixed, hs]
  obtain ⟨D,hd,h⟩ := prescribed_translations L hi hv
  refine ⟨D,hd,fun b => ?_⟩
  obtain ⟨s,hs,hs'⟩ := h b
  exact ⟨s, by rwa [hr, ht], fun i => ⟨rfl, hs' i⟩⟩

end Mark

end TruthMines.Results.DeligneEulerSums
