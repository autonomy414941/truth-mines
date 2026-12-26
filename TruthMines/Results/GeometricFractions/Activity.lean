module

public import TruthMines.Results.GeometricFractions.Jets
public import TruthMines.Results.GeometricFractions.Contraction

/-!
# At most one active variable

The diagonal comparisons first make every active degree one. Comparing
two different active indices would violate the contraction principle.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial PowerSeries
open scoped Classical Topology

open MvPolynomial

variable {I K : Type} [Field K] {o : Orbit I K}
    {n : ℕ} {P Q : Form I K} {d : I → ℕ} {i j : I}

structure Distinct (σ : K →+* ℝ) (t : ℕ → I → K) : Prop where
  nonneg : ∀ n i, 0 ≤ σ (t n i)
  finite : ∀ i, (Set.range (fun n => σ (t n i))).Finite
  active : ∀ i, ∃ᶠ n in atTop, t n i ≠ 0
  separate : ∀ i j, i ≠ j → ∃ᶠ n in atTop, t n i ≠ t n j

private theorem ratio_eq {a b u v x y c z : K} (hu : c*u = z*a / (1+x)^2)
    (hv : c*v = z*b / (1+y)^2) (hc : c ≠ 0) (hz : z ≠ 0) (ha : b ≠ 0)
    (hx : 1+x ≠ 0) (hy : 1+y ≠ 0) :
    (-a/b) * (1+y)^2 = (-u/v) * (1+x)^2 := by
  rw [neg_div,neg_div,← mul_div_mul_left u v hc,hu,hv]
  field_simp

private theorem mixed_eq {u v x y : K} (h : u * slope y + v * slope x = 0)
    (hv : v ≠ 0) (hx : 1+x ≠ 0) (hy : 1+y ≠ 0) :
    (-u/v) * y * (1+x) = x * (1+y) := by
  unfold slope at h
  field_simp at h ⊢
  linear_combination -h

variable [Infinite K] [CharZero K] [Fintype I] {σ : K →+* ℝ}

theorem Track.degree_one (s : Track o d) (hd : Distinct σ o.t) (hi : 0 < d i) : d i = 1 := by
  have he := s.flat_link hi
  obtain ⟨n,hne,hp,hq,hl,hf⟩ :=
    ((hd.active i).and_eventually (s.regular.and (((tendsto_add_atTop_nat 1).eventually
      s.regular).and ((he.mono fun _ h => h.2).and ((tendsto_add_atTop_nat 1).eventually
        (he.mono fun _ h => h.1)))))).exists
  have hh := (comparison hp.1 hq.1 hl hf).2 i i
  have hn := hq.2.2 i hi
  have hs : slope (o.t n i) ≠ 0 := div_ne_zero hne (o.unit n i)
  rw [← two_mul] at hh
  have hz := (mul_eq_zero.mp hh).resolve_left two_ne_zero
  have hl := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hn)).resolve_right hs
  have : d i - 1 = 0 := by simpa [residual] using hl
  omega

def ratio (σ : K →+* ℝ) (P : Form I K) (i j : I) := σ (-tip P i / tip P j)

theorem Track.compatible (s : Track o d) (hd : Distinct σ o.t)
    (hi : 0 < d i) (hj : 0 < d j) (hne : i ≠ j) :
    ∀ᶠ n in atTop, Compatible (σ (o.t n i)) (σ (o.t n j)) (ratio σ (s.p n) i j)
      (ratio σ (s.p (n+1)) i j) := by
  have he := s.flat_link hi
  filter_upwards [s.regular,(tendsto_add_atTop_nat 1).eventually s.regular,
    he,(tendsto_add_atTop_nat 1).eventually he] with n hp hq hl hf
  obtain ⟨⟨c,hc,heq⟩,hm⟩ := comparison hp.1 hq.1 hl.2 hf.1
  refine ⟨(map_ne_zero σ).mpr ?_,?_,?_⟩
  · exact div_ne_zero (neg_ne_zero.mpr (hq.2.2 i hi)) (hq.2.2 j hj)
  · have hh := ratio_eq (heq i) (heq j) hc (volume_ne o n d) (hp.2.2 j hj) (o.unit n i) (o.unit n j)
    simpa only [ratio,map_mul,map_add,map_pow,map_one] using congrArg σ hh
  · have hh := hm i j
    simp only [residual,s.degree_one hd hi,s.degree_one hd hj,hne,hne.symm,ite_false,
      tsub_zero,Nat.cast_one,one_mul] at hh
    have ha := mixed_eq hh (hq.2.2 j hj) (o.unit n i) (o.unit n j)
    simpa only [ratio,map_mul,map_add,map_one] using congrArg σ ha

theorem Track.unique (s : Track o d) (hd : Distinct σ o.t)
    (hi : 0 < d i) (hj : 0 < d j) : i = j := by
  by_contra hne
  exact incompatible _ _ (fun n => ratio σ (s.p n) i j)
    (fun n => hd.nonneg n i) (fun n => hd.nonneg n j) (hd.finite i) (hd.finite j)
    ((hd.separate i j hne).mono fun n hn => σ.injective.ne hn)
    (s.compatible hd hi hj hne)

end TruthMines.GeometricFractions
