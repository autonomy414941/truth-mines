module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Finite transportation duality by separation
-/

@[expose] public section

open Set

noncomputable section

namespace TruthMines.Results.NegativeSimplex

open Finset
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
local notation "T" => (ι → ℝ) × (κ → ℝ) × ℝ

private def table (c : ι → κ → ℝ) : ((ι × κ) → ℝ) →ₗ[ℝ] T where
  toFun w := (fun i => ∑ j, w (i,j), fun j => ∑ i, w (i,j), ∑ i, ∑ j, w (i,j) * c i j)
  map_add' x y := by
    ext <;> simp [add_mul, sum_add_distrib]
  map_smul' a x := by
    ext <;> simp [mul_sum, mul_assoc]

private theorem table_single [DecidableEq ι] [DecidableEq κ] (c : ι → κ → ℝ)
    (i : ι) (j : κ) :
    table c (Pi.single (i,j) 1) = (Pi.single i 1, Pi.single j 1, c i j) := by
  ext <;> simp [table, Pi.single_apply, ite_and, ite_mul, sum_ite_irrel]

private theorem slots [DecidableEq ι] [DecidableEq κ] (p : ι → ℝ) (q : κ → ℝ)
    (r : ℝ) (L : StrongDual ℝ T) :
    L (p,q,r) = (∑ i, p i * L (Pi.single i 1,0,0)) +
      (∑ j, q j * L (0,Pi.single j 1,0)) + r * L (0,0,1) := by
  have he : (p,q,r) = (∑ i, p i • ((Pi.single i 1,0,0) : T)) +
      (∑ j, q j • ((0,Pi.single j 1,0) : T)) + r • ((0,0,1) : T) := by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [he, map_add, map_add, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul]

private theorem div_sum (g : ι → ℝ) (d : ℝ) : ∑ i, g i / d = (∑ i, g i) / d := by
  simp only [div_eq_mul_inv, sum_mul]

/-- A bound for the dual objective yields a joint law with those marginals. -/
theorem finite_plan {p : ι → ℝ} {q : κ → ℝ} {c : ι → κ → ℝ} {B : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (sp : ∑ i, p i = 1) (sq : ∑ j, q j = 1)
    (h : ∀ a : ι → ℝ, ∀ b : κ → ℝ, (∀ i j, a i + b j ≤ c i j) →
      (∑ i, p i * a i) + (∑ j, q j * b j) ≤ B) :
    ∃ w : ι → κ → ℝ, (∀ i j, 0 ≤ w i j) ∧ (∀ i, ∑ j, w i j = p i) ∧
      (∀ j, ∑ i, w i j = q j) ∧ (∑ i, ∑ j, w i j * c i j) ≤ B := by
  classical
  let S : Set T := {p} ×ˢ ({q} ×ˢ Iic B)
  let D := Icc (0 : (ι × κ) → ℝ) 1 ∩ {w | ∑ x, w x = (1 : ℝ)}
  have hD : Convex ℝ D := by
    refine (convex_Icc _ _).inter ?_
    rintro x (hx : ∑ i, x i = 1) y (hy : ∑ i, y i = 1) a b _ _ hab
    simp [← mul_sum, sum_add_distrib, hx, hy, hab]
  have hK : IsCompact D := isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)
  have hS (i : ι) (j : κ) : Pi.single (i,j) 1 ∈ D := by
    refine ⟨⟨fun z => ?_, fun z => ?_⟩, Fintype.sum_pi_single' _ _⟩ <;>
      simp [Pi.single_apply] <;> split <;> norm_num
  let U := (table c) '' D
  by_cases hd : Disjoint S U
  · have hs : Convex ℝ S := (convex_singleton _).prod
      ((convex_singleton _).prod (convex_Iic _))
    have hc : IsClosed S := isClosed_singleton.prod (isClosed_singleton.prod isClosed_Iic)
    obtain ⟨L,u,v,hu,huv,hv⟩ := geometric_hahn_banach_closed_compact hs hc
      (hD.linear_image (table c))
      (hK.image (table c).continuous_of_finiteDimensional) hd
    let a (i : ι) := L (Pi.single i 1,0,0)
    let b (j : κ) := L (0,Pi.single j 1,0)
    let d := L (0,0,1)
    let M := (∑ i, p i * a i) + ∑ j, q j * b j
    have hr (r : ℝ) (hr : r ≤ B) : M + r*d < u := by
      have hh := hu (p,q,r) ⟨rfl,rfl,hr⟩
      rw [slots] at hh
      exact hh
    have he (i j) : v < a i + b j + c i j * d := by
      have hh := hv _ (mem_image_of_mem (table c) (hS i j))
      rw [table_single, slots] at hh
      simpa [a,b,d,Pi.single_apply,ite_mul] using hh
    have hb := hr B le_rfl
    have hd0 : 0 ≤ d := by
      by_contra! hneg
      have hx : (u-M)/d ≤ B := (div_le_iff_of_neg hneg).mpr (by linarith)
      have hy := hr _ hx
      rw [div_mul_cancel₀ _ hneg.ne] at hy
      linarith
    have hd1 : 0 < d := by
      rcases hd0.eq_or_lt with hz | hz
      · have hv' (i j) : v ≤ a i + b j := by simpa [← hz] using (he i j).le
        have h1 (i) := sum_le_sum (s := univ) (fun j _ =>
          mul_le_mul_of_nonneg_left (hv' i j) (hq j))
        simp only [mul_add, sum_add_distrib, ← sum_mul, sq, one_mul] at h1
        have h2 := sum_le_sum (s := univ) (fun i _ =>
          mul_le_mul_of_nonneg_left (h1 i) (hp i))
        simp only [mul_add, sum_add_distrib, ← sum_mul, sp, one_mul] at h2
        rw [← hz, mul_zero, add_zero] at hb
        exact False.elim ((huv.trans_le (show v ≤ M from h2)).not_ge hb.le)
      · exact hz
    have ha := h (fun i => (v-a i)/d) (fun j => -b j/d) fun i j => by
      rw [← add_div, div_le_iff₀ hd1]
      linarith [he i j]
    simp only [← mul_div_assoc, div_sum, ← add_div, mul_sub, sum_sub_distrib,
      ← sum_mul, sp, one_mul, mul_neg, sum_neg_distrib, div_le_iff₀ hd1] at ha
    unfold M at hb
    linarith
  obtain ⟨_,hs,w,hw,rfl⟩ := Set.not_disjoint_iff.mp hd
  exact ⟨fun i j => w (i,j), fun _ _ => hw.1.1 (_,_), fun i => congrFun hs.1 i,
    fun j => congrFun hs.2.1 j, hs.2.2⟩
