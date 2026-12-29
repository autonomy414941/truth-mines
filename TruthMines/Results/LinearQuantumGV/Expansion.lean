module
public import TruthMines.Results.LinearQuantumGV.Compressor
public import TruthMines.Results.LinearQuantumGV.Amplifier

@[expose] public section
namespace TruthMines.Results.LinearQuantumGV

open Finset Matrix

noncomputable def expansionRate : ℝ := encoderRate/8

theorem expansionRate_pos : 0<expansionRate := by norm_num [expansionRate,encoderRate]
theorem expansionRate_le_one : expansionRate≤1 := by norm_num [expansionRate,encoderRate]

/-- A single constant sample count is used at every level and for every
physical register size; its size does not affect the asymptotic claim. -/
noncomputable def expansionSamples : ℕ :=
  Classical.choose (sample_count_exists expansionRate expansionRate_pos expansionRate_le_one)

theorem expansionSamples_spec :
    (1-expansionRate/2)^expansionSamples≤(1/2:ℝ)^64 :=
  Classical.choose_spec (sample_count_exists expansionRate expansionRate_pos expansionRate_le_one)

theorem amplifier_exists (m l : ℕ) (hm : 64≤m) (hl : l=m/16) :
    ∃ R : SparseMap (l+l) m, R.depth≤33*expansionSamples ∧
      ∀ z : Word (l+l), encoderRate*l≤(hammingNorm z:ℝ) →
        (m:ℝ)/16 < hammingNorm (R.matrix.mulVec z) := by
  classical
  have hd : 0<l+l := by omega
  let S := balancedShape (l+l) m hd
  let Ω := SamplePerms S expansionSamples × SampleCoeffs expansionSamples m
  let W : Finset (Word (l+l)) := univ.filter (fun z => encoderRate*l≤(hammingNorm z:ℝ))
  let E (z : Word (l+l)) (p : Ω) : Prop :=
    (hammingNorm ((randomSparse S p.1 p.2).matrix.mulVec z):ℝ)≤(m:ℝ)/16
  have hE (z : Word (l+l)) (hz : z∈W) :
      fraction (E z)≤(1/2:ℝ)^((m:ℝ)/4) := by
    have hz' : expansionRate*(l+l:ℕ)≤(hammingNorm z:ℝ) := by
      have h := (Finset.mem_filter.mp hz).2
      unfold expansionRate
      push_cast
      linarith
    have h := sparse_shift_weight_le S hd z expansionRate expansionRate_pos
      expansionRate_le_one hz' expansionSamples_spec 0 ((m:ℝ)/16)
    exact (by simpa [E] using h : fraction (E z)≤
      (1/2:ℝ)^(7*m)+(2:ℝ)^((m:ℝ)/16)*(3/4:ℝ)^((7:ℝ)*m/8)).trans
      (shift_weight_rate m hm)
  have hbad : fraction (fun p : Ω => ∃ z∈W,E z p)<1 := by
    calc
      _ ≤ ∑ z∈W,fraction (E z) := fraction_union_le _ _
      _ ≤ ∑ _z∈W,(1/2:ℝ)^((m:ℝ)/4) := Finset.sum_le_sum hE
      _ = (W.card:ℝ)*(1/2:ℝ)^((m:ℝ)/4) := by simp
      _ ≤ (2:ℝ)^(l+l)*(1/2:ℝ)^((m:ℝ)/4) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (show W.card≤2^(l+l) by
          simpa [Fintype.card_fun,ZMod.card] using Finset.card_le_univ W)
      _ < 1 := by
        rw [← Real.rpow_natCast]
        nth_rw 1 [show (2:ℝ)=(1/2:ℝ)⁻¹ by norm_num]
        rw [Real.inv_rpow (by norm_num),← Real.rpow_neg (by norm_num),
          ← Real.rpow_add (by norm_num : 0<(1/2:ℝ))]
        apply Real.rpow_lt_one (by norm_num) (by norm_num)
        have hh : (l+l:ℕ)<m/4 := by omega
        have hh' : (l+l:ℝ)<(m:ℝ)/4 := by
          have hrr : (8*l:ℕ)<m := by omega
          have hrr' : (8:ℝ)*l<m := by exact_mod_cast hrr
          linarith
        push_cast
        linarith
  obtain ⟨p,hp⟩ := fraction_exists_of_lt_one hbad
  refine ⟨randomSparse S p.1 p.2,?_,?_⟩
  · rw [randomSparse_depth,S.N_eq,max_eq_right (by omega : l+l≤m)]
    have h : m/(l+l)≤32 := by
      apply Nat.div_le_of_le_mul
      omega
    calc
      expansionSamples*(m/(l+l)+1) ≤ expansionSamples*33 := Nat.mul_le_mul_left _ (by omega)
      _ = _ := Nat.mul_comm _ _
  · intro z hz
    apply lt_of_not_ge
    intro he
    exact hp ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩,he⟩

theorem hammingNorm_complement {m : ℕ} (z : Word m) :
    hammingNorm ((fun _=>1)+z)=m-hammingNorm z := by
  classical
  unfold hammingNorm
  have h : (univ.filter fun i => ((fun _=>1)+z : Word m) i≠0) =
      (univ.filter fun i => z i≠0)ᶜ := by
    ext i
    rcases bit_cases (z i) with hi | hi <;> simp [Pi.add_apply,hi,show (1:Bit)+1=0 by decide]
  rw [h,Finset.card_compl,Fintype.card_fin]

def StrictBalanced {m : ℕ} (z : Word m) : Prop :=
  (m:ℝ)/3<hammingNorm z ∧ (hammingNorm z:ℝ)<(2:ℝ)*m/3

/-- Fixed shifts of either sign are permitted: the balancing probability
is uniform in that shift. -/
theorem sparse_balance_failure {d m : ℕ} (S : SamplingShape d m) (hd : 0<d)
    (hm : 240≤m) (z : Word d) (hz : expansionRate*d≤(hammingNorm z:ℝ))
    (v : Word m) :
    fraction (fun p : SamplePerms S expansionSamples × SampleCoeffs expansionSamples m =>
      ¬StrictBalanced (v+(randomSparse S p.1 p.2).matrix.mulVec z)) ≤
      2*(1/2:ℝ)^((m:ℝ)/120) := by
  classical
  let Ω := SamplePerms S expansionSamples × SampleCoeffs expansionSamples m
  let E (b : Bool) (p : Ω) : Prop :=
    (hammingNorm ((if b then (fun _=>1)+v else v)+(randomSparse S p.1 p.2).matrix.mulVec z):ℝ)≤(m:ℝ)/3
  have he (p : Ω) : ¬StrictBalanced (v+(randomSparse S p.1 p.2).matrix.mulVec z) →
      ∃ b∈(univ : Finset Bool), E b p := by
    intro h
    unfold StrictBalanced at h
    push_neg at h
    by_cases hh : (hammingNorm (v+(randomSparse S p.1 p.2).matrix.mulVec z):ℝ)≤(m:ℝ)/3
    · exact ⟨false,mem_univ _,hh⟩
    · refine ⟨true,mem_univ _,?_⟩
      have hu := h (lt_of_not_ge hh)
      change (hammingNorm (((fun _=>1)+v)+(randomSparse S p.1 p.2).matrix.mulVec z):ℝ)≤_
      rw [add_assoc,hammingNorm_complement,Nat.cast_sub]
      · linarith
      · simpa [hammingNorm] using Finset.card_le_univ
          (univ.filter fun i : Fin m => (v+(randomSparse S p.1 p.2).matrix.mulVec z) i≠0)
  have hb (b : Bool) : fraction (E b)≤(1/2:ℝ)^((m:ℝ)/120) :=
    (sparse_shift_weight_le S hd z expansionRate expansionRate_pos expansionRate_le_one
      hz expansionSamples_spec (if b then (fun _=>1)+v else v) ((m:ℝ)/3)).trans
      (shift_balance_rate m hm)
  calc
    _ ≤ fraction (fun p : Ω => ∃ b∈(univ : Finset Bool),E b p) := fraction_mono he
    _ ≤ ∑ b : Bool,fraction (E b) := fraction_union_le _ _
    _ ≤ ∑ _b : Bool,(1/2:ℝ)^((m:ℝ)/120) := Finset.sum_le_sum fun b _ => hb b
    _ = _ := by simp

end TruthMines.Results.LinearQuantumGV
