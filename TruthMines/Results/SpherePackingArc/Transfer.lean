module

public import TruthMines.Results.SpherePackingArc.Periodize
public import TruthMines.Results.SpherePackingArc.Atom
public import TruthMines.Results.SpherePackingArc.Uniform

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open SpherePackingPW

namespace SpherePackingArc

open Real

private lemma dilated_sep {n d : ℕ} {L : Submodule ℤ (Euc n)}
    {S : Finset (Euc n)} {r u : ℝ} (e : Indices d ≃+ L) (hr : 0 < r)
    (hs : sep L S r) (hu : 0 < u) (a b : Indices d × S) (hne : a ≠ b) :
    u*r^2 ≤ ‖centers (period e (√u)) (motif S (√u)) a -
      centers (period e (√u)) (motif S (√u)) b‖ ^ 2 := by
  let v := e (a.1 - b.1)
  have hd : (v : Euc n) ≠ 0 ∨ (a.2 : Euc n) ≠ b.2 := by
    by_contra! h
    have hz : e (a.1 - b.1) = 0 := Subtype.ext h.1
    exact hne (Prod.ext (sub_eq_zero.mp (e.map_eq_zero_iff.mp hz)) (Subtype.ext h.2))
  have h := hs v v.property _ a.2.property _ b.2.property hd
  have he : centers (period e (√u)) (motif S (√u)) a -
      centers (period e (√u)) (motif S (√u)) b =
      √u • ((v:Euc n) + a.2 - b.2) := by
    simp only [centers, period, AddMonoidHom.coe_mk, ZeroHom.coe_mk, motif, v,
      map_sub, Submodule.coe_sub, smul_sub, smul_add]
    abel
  rw [he, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hu.le]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le h 2) hu.le

/-- The analytic input for all normalized periodic configurations close
to the one-sided endpoint. The fiber size and periods are arbitrary. -/
theorem periodic_normalized_arc :
    ∃ δ M : ℝ, 0 < δ ∧
      ∀ {n : ℕ} (hn : 1 ≤ n) {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L)
        {S : Finset (Euc n)} (hS : S.Nonempty) {r : ℝ} (hr : 0 < r) (hs : sep L S r),
        let m := (n:ℝ)/2
        let P := periodicCrossingPair hn hL hS hr hs
        M ≤ m → pCrit-δ ≤ P.supM ^ (1/m) * (π*r^2/m) → ∀ z ∈ window,
          z.re ^ m * ‖laplaceComplex m P.normalize.μ z‖ ≤ Real.exp (-(m*(saving/4))) := by
  obtain ⟨δ,M,hδ,_,_,H⟩ := uniform_periodic_arc.{0,0} pw_gap
  refine ⟨δ,M,hδ,?_⟩
  intro n hn L hL S hS r hr hs m P hm hq z hz
  let : DiscreteTopology L := hL.1
  let : IsZLattice ℝ L := hL.2
  let e := (Module.finBasis ℤ L).equivFun.symm.toAddEquiv
  let u := P.supM ^ (1/m)
  have hu : 0 < u := Real.rpow_pos_of_pos P.supM_pos _
  have hsep (a b) (hne : a ≠ b) :
      m*(pCrit-δ) ≤ π*‖centers (period e (√u)) (motif S (√u)) a -
        centers (period e (√u)) (motif S (√u)) b‖ ^ 2 := by
    have hmpos : 0 < m := P.hm
    calc
      _ ≤ m*(u*(π*r^2/m)) := mul_le_mul_of_nonneg_left hq hmpos.le
      _ = π*(u*r^2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (dilated_sep e hr hs hu a b hne) pi_pos.le
  have ha : 0 < z.re := lt_trans (by norm_num) hz.1
  have h := (H (n := n) hm (by simp [Euc]) (period e (√u)) (motif S (√u)) hsep z hz).2
  have he := period_formula hn hL hS hr hs e ha
  change (∑' g, cellSum (period e (√u)) (motif S (√u)) (complexGauss z) g) -
    (S.card:ℂ) = (S.card:ℂ) * laplaceComplex m P.normalize.μ z at he
  rw [Fintype.card_coe, he, norm_mul, Complex.norm_natCast, mul_left_comm] at h
  exact le_of_mul_le_mul_left h (Nat.cast_pos.mpr (Finset.card_pos.mpr hS))

end SpherePackingArc
