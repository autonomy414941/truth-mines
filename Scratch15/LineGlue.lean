module

public import Scratch15.LineGerm

/-! Patching disks centered on the line. No uniform lower bound for the radii
and no estimate on the distances between the exceptional points is used. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Set Metric
open scoped Classical

namespace Projection.Monodromy

variable {L Q : ℂ → ℂ}

def foot (x : ℂ) : ℂ := ⟨1, x.im⟩

theorem foot_distance (x a : ℂ) (ha : a.re = 1) :
    dist (foot x) a ≤ dist x a := by
  rw [Complex.dist_eq, Complex.dist_eq]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, foot, ha, sub_self, zero_mul, zero_add]
  nlinarith [sq_nonneg (x.re-1)]

theorem overlap {a b x : ℂ} {r t : ℝ} {F G : ℂ → ℂ}
    (ha : a.re = 1) (hb : b.re = 1)
    (hf : AnalyticOnNhd ℂ F (ball a r)) (hg : AnalyticOnNhd ℂ G (ball b t))
    (hf' : EqOn L F (ball a r ∩ east)) (hg' : EqOn L G (ball b t ∩ east))
    (hx : x ∈ ball a r) (hx' : x ∈ ball b t) : F x = G x := by
  have hu := isOpen_ball (x := a) (ε := r) |>.inter (isOpen_ball (x := b) (ε := t))
  have hw : foot x ∈ ball a r ∩ ball b t :=
    ⟨(foot_distance x a ha).trans_lt (mem_ball.mp hx),
      (foot_distance x b hb).trans_lt (mem_ball.mp hx')⟩
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp (on_line_closure (z := foot x) rfl)
    _ hu hw
  have h : F =ᶠ[𝓝 y] G := by
    filter_upwards [hu.mem_nhds hy, east_open.mem_nhds hy'] with u h1 h2
    exact (hf' ⟨h1.1,h2⟩).symm.trans (hg' ⟨h1.2,h2⟩)
  exact (hf.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (hg.mono inter_subset_right) ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    hy h ⟨hx,hx'⟩

theorem patch {n : ℂ → ℕ}
    (ha : AnalyticOnNhd ℂ L east)
    (h : ∀ z : ℂ, z.re = 1 → ∃ (r : ℝ) (F : ℂ → ℂ),
      0 < r ∧ AnalyticOnNhd ℂ F (ball z r) ∧ EqOn L F (ball z r ∩ east) ∧
        meromorphicOrderAt F z = (n z : ℤ)) :
    ∃ M, AnalyticOnNhd ℂ M {z : ℂ | 1 ≤ z.re} ∧ EqOn L M east ∧
      ∀ z : ℂ, z.re = 1 → meromorphicOrderAt M z = (n z : ℤ) := by
  let T := {z : ℂ // z.re = 1}
  choose r F hp hf he ho using fun z : T => h z.val z.property
  let hit (x : ℂ) := ∃ z : T, x ∈ ball z.val (r z)
  let M (x : ℂ) := if p : hit x then F (Exists.choose p) x else L x
  have he' : EqOn L M east := by
    intro x hx
    dsimp [M]
    split
    · next h => exact he _ ⟨Exists.choose_spec h, hx⟩
    · rfl
  have hd (z : T) : M =ᶠ[𝓝 z.val] F z := by
    filter_upwards [ball_mem_nhds z.val (hp z)] with x hx
    have hh : hit x := ⟨z,hx⟩
    simp only [M, dite_eq_left hh]
    exact overlap (Exists.choose hh).property z.property (hf _) (hf z)
      (he _) (he z) (Exists.choose_spec hh) hx
  refine ⟨M, ?_, he', ?_⟩
  · intro w hw
    rcases (show 1 ≤ w.re from hw).eq_or_lt with h | h
    · let z : T := ⟨w,h.symm⟩
      exact (hf z w (mem_ball_self (hp z))).congr (hd z).symm
    exact (ha _ h).congr (he'.eventuallyEq_of_mem (east_open.mem_nhds h))
  · intro w hw
    let z : T := ⟨w,hw⟩
    exact (meromorphicOrderAt_congr ((hd z).filter_mono nhdsWithin_le_nhds)).trans (ho z)

theorem extension_of_volumes
    (ha : AnalyticOnNhd ℂ L east) (hn : ∀ w ∈ east, L w ≠ 0)
    (hq : Meromorphic Q) (he : logDeriv L =ᶠ[𝓝 (2:ℂ)] Q)
    {b : ℂ → ℝ} (hb : ∀ z : ℂ, z.re = 1 → Principal Q z (b z))
    (hv : ∀ z : ℂ, z.re = 1 → ∀ m : ℕ, 0 ≤ ∏ i ∈ Finset.range m, (b z - (i : ℝ))) :
    ∃ M, AnalyticOnNhd ℂ M {z : ℂ | 1 ≤ z.re} ∧ EqOn L M east ∧
      ∀ z : ℂ, z.re = 1 → ∃ n : ℕ, b z = n ∧ meromorphicOrderAt M z = (n : ℤ) := by
  have h (z : ℂ) : ∃ n : ℕ, z.re = 1 → b z = n := by
    by_cases hz : z.re = 1
    · have h0 : 0 ≤ b z := by simpa using hv z hz 1
      obtain ⟨n,hn'⟩ := Block.forced_integer _ h0 (hv z hz)
      exact ⟨n,fun _ => hn'⟩
    exact ⟨0,fun he => (hz he).elim⟩
  choose n hn' using h
  have hd (z : ℂ) (hz : z.re = 1) : Principal Q z (n z) := by
    simpa [hn' z hz] using hb z hz
  obtain ⟨M,hM,hM',ho⟩ := patch (n := n) ha (fun z hz => by
    obtain ⟨g,hg,hg'⟩ := (hd z hz).east_data hz ha hn hq he
    exact local_disk hz ha hn hg hg')
  exact ⟨M,hM,hM',fun z hz => ⟨n z, hn' z hz, ho z hz⟩⟩

end Projection.Monodromy
