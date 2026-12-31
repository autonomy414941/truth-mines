module

public import TruthMines.Results.RoundAverage.Parameters

/-!
# Agreement of short-word tests produces a shared starting segment
-/

@[expose] public section

namespace TruthMines.Results.RoundAverage

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace CircularTrace
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R M r s d : ℕ}
variable {a b c t δ ε E H B L K A S X Y : ℝ} {z v q α β γ : ℂ}
variable {P Q : Experiment Bits} {f g : Test} {σ τ : Sym}

open scoped Classical
open MarkerStop

namespace Setup

variable {q₀ : Scale p} (h : Setup q₀ n E δ)
include h

lemma test_transfer (hx : x.length = n) (he : x = U++V)
    (hu : U.length = q₀.D) (hg : reliable q₀.b q₀.k δ x)
    (ha : agree p δ (earlyTests q₀ n) x y)
    (hr : r ≤ 2*q₀.D) (hw : w.length = q₀.m+1) (hi : i ≤ n) :
    |((proxy q₀.b h.pos q₀.k r x U).bind (trace p)).E (tally w i) -
      (((population q₀.b q₀.k (q₀.b.tailBlock q₀.k U) y).bind
        (skip p r)).bind (trace p)).E (tally w i)| ≤ 4*δ := by
  have hc := proxy_read q₀.b h.pos hx he hg (by rw [hu]; exact q₀.enough)
    h.nonzero.le (tally_bounded w i) r
  have ht := ha (early q₀ U r w i)
    (mem_image.mpr ⟨(U,r,w,i),by simp [hu,hw,hr,hi],rfl⟩)
  unfold early at ht
  rw [hu] at hc
  rw [population_read]
  exact (abs_sub_le _ _ _).trans ((add_le_add hc ht).trans (by linarith [h.cut_head]))

lemma transfer (hx : x.length = n) (hy : y.length = n) (he : x = U++(V++u))
    (hu : U.length = q₀.D) (hv : V.length = q₀.B+(q₀.m+1)) (hg : reliable q₀.b q₀.k δ x)
    (ha : agree p δ (earlyTests q₀ n) x y) (hr : r ≤ 2*q₀.D) :
    prob ((population q₀.b q₀.k (q₀.b.tailBlock q₀.k U) y).bind (skip p r))
      (foreign q₀.B (q₀.m+1) V) ≤ q₀.eta+δ+((q₀.B:ℝ)+1)*exp (-E) := by
  have hb : (↑(r+2*(q₀.k*q₀.b.C)):ℝ) ≤ rate p / 2 * q₀.B :=
    (Nat.cast_le.mpr (Nat.add_le_add_right hr _)).trans h.search
  have hh := proxy_safe q₀.b h.pos hx he hb hv.ge
  have hu' := h.cut_small (i := U.length+V.length) (by unfold span; have := h.context; omega)
  refine (h.inverse.dictionary (proxy_length q₀.b h.pos q₀.k r hx U)
    ((population_length q₀.b _ _ hy).skip p r) hv.ge
      (fun _ hw _ hi => h.test_transfer hx he hu hg ha hr hw hi)).trans ?_
  exact add_le_add_left (hh.trans (add_le_add q₀.short hu')) _

lemma begin_together (hx : x.length = n) (hy : y.length = n) (he : x = U++(V++u))
    (hu : U.length = q₀.D) (hv : V.length = q₀.B+(q₀.m+1))
    (hg : reliable q₀.b q₀.k δ x) (hd : distinct q₀.B q₀.m V)
    (ha : agree p δ (earlyTests q₀ n) x y) : shared (2*q₀.D) x y := by
  let P := population q₀.b q₀.k (q₀.b.tailBlock q₀.k U) y
  let A := foreign q₀.B (q₀.m+1) V
  have hh : P.E (visits p (2*q₀.D) A) < rate p := by
    refine lt_of_le_of_lt ?_ h.errors
    unfold visits
    rw [P.sum]
    let B := q₀.eta+δ+((q₀.B:ℝ)+1)*exp (-E)
    calc
      _ ≤ ∑ _ ∈ range (2*q₀.D+1), B :=
        sum_le_sum fun r hr => h.transfer hx hy he hu hv hg ha
          (Nat.le_of_lt_succ (mem_range.mp hr))
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
  by_contra hn
  apply hh.not_ge
  refine le_trans (P.const (rate p)).ge ?_
  apply P.mono_mass
  intro z hz
  obtain ⟨a,hs⟩ := from_population q₀.b (by rw [hy]; exact h.pos) hz
  have hb : ∃ i ≤ 2*q₀.D, A (z.drop i) := by
    by_contra! hh'
    exact hn (share_from_suffix he hs hv.ge hd hh')
  obtain ⟨i,hi,hi'⟩ := hb
  exact visits_cover p A hi hi'

end Setup

end

end TruthMines.Results.RoundAverage
