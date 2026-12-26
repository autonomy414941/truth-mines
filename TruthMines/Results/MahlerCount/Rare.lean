module

public import TruthMines.Results.MahlerCount.Sample

/-!
# The few indices at which information is stored separately
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.MahlerCount
open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter


variable {d S : ℕ}

def loud (z : Fin d → ℂ) (S : ℕ) (w : Word d S) :=
  (range (d+1)).filter (fun k => (d:ℝ)/S^2 < ‖coeff k (mask z S * residual z S w)‖)

def rare (z : Fin d → ℂ) (S : ℕ) (w : Word d S) :=
  range (slots d S) ∪ loud z S w

theorem loud_card (hS : 1 ≤ S) (hd : 0 < d)
    {z : Fin d → ℂ} {w : Word d S} (hw : IsSample z S w) :
    (loud z S w).card ≤ 100*S^8 := by
  let L := loud z S w
  let v := mask z S * residual z S w
  have hh : (L.card:ℝ) * ((d:ℝ)/(S:ℝ)^2)^2 ≤ (10*(d:ℝ)*S^2)^2 := by
    calc
      _ = ∑ _i ∈ L, ((d:ℝ)/(S:ℝ)^2)^2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ L, ‖coeff i v‖^2 := by
        exact sum_le_sum fun i hi => (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr
          (mem_filter.mp hi).2.le
      _ ≤ energy d v := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
        sq_nonneg _
      _ ≤ _ := (mask_contractive z hS d _).trans hw.2
  have h : (L.card:ℝ) ≤ 100*(S:ℝ)^8 := by
    have hs0 : 0 < (S:ℝ) := by exact_mod_cast hS
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < ((d:ℝ)/(S:ℝ)^2)^2 by positivity)
    exact hh.trans (le_of_eq (by field_simp; ring))
  exact_mod_cast h

theorem rare_card (hS : 1 ≤ S) (hs : S^9 ≤ d)
    {z : Fin d → ℂ} {w : Word d S} (hw : IsSample z S w) :
    (rare z S w).card ≤ 101 * slots d S := by
  have hd : 0 < d := (pow_pos hS _).trans_le hs
  have h : S^8 ≤ d/S := (Nat.le_div_iff_mul_le hS).mpr (by rw [← pow_succ]; exact hs)
  apply (card_union_le ..).trans
  rw [card_range]
  have hl := loud_card hS hd hw
  unfold slots
  omega

def patch (p : Polynomial ℤ) (z : Fin d → ℂ) (S : ℕ) (w : Word d S) : Finset (ℕ × ℤ) :=
  (rare z S w).image (fun n => (n,p.coeff (d-n) % (d:ℤ)^6))

def patchRange (d : ℕ) : Finset (ℕ × ℤ) :=
  range (d+1) ×ˢ ints (d^6)

theorem patch_subset (hd : 0 < d) (p : Polynomial ℤ) (z : Fin d → ℂ) (S : ℕ) (w : Word d S) :
    patch p z S w ⊆ patchRange d := by
  intro t ht
  obtain ⟨n, hn, rfl⟩ := mem_image.mp ht
  apply mem_product.mpr
  constructor
  · rcases mem_union.mp hn with h|h
    · exact range_mono (Nat.succ_le_succ (Nat.div_le_self _ _)) h
    · exact (mem_filter.mp h).1
  · have hpos : 0 < (d:ℤ)^6 := by positivity
    rw [ints, mem_Icc]
    push_cast
    exact ⟨(neg_nonpos.mpr hpos.le).trans (Int.emod_nonneg _ hpos.ne'),
      (Int.emod_lt_of_pos _ hpos).le⟩

theorem rare_eq_of_patch {p q : Polynomial ℤ} {z z' : Fin d → ℂ} {w : Word d S}
    (h : patch p z S w = patch q z' S w) :
    rare z S w = rare z' S w := by
  have hh := congrArg (image Prod.fst) h
  simpa [patch, image_image, Function.comp_def] using hh

theorem patch_lower {p q : Polynomial ℤ} {z z' : Fin d → ℂ} {w : Word d S}
    (h : patch p z S w = patch q z' S w) {n : ℕ} (hn : n ∈ rare z S w)
    (hne : p.coeff (d-n) ≠ q.coeff (d-n)) :
    (d:ℝ)^6 ≤ |((p.coeff (d-n) - q.coeff (d-n) : ℤ) : ℝ)| := by
  have hp : (n,p.coeff (d-n) % (d:ℤ)^6) ∈ patch p z S w := mem_image_of_mem _ hn
  rw [h] at hp
  obtain ⟨i, _, he⟩ := mem_image.mp hp
  have hij := congrArg Prod.fst he
  change i = n at hij
  subst i
  have hc : q.coeff (d-n) ≡ p.coeff (d-n) [ZMOD (d:ℤ)^6] := congrArg Prod.snd he
  have hh : (d:ℤ)^6 ≤ |p.coeff (d-n) - q.coeff (d-n)| :=
    Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hne)) (by
      rcases le_total 0 (p.coeff (d-n) - q.coeff (d-n)) with h0|h0
      · rw [abs_of_nonneg h0]; exact hc.dvd
      rw [abs_of_nonpos h0]; exact dvd_neg.mpr hc.dvd)
  exact_mod_cast hh

end TruthMines.Results.MahlerCount
