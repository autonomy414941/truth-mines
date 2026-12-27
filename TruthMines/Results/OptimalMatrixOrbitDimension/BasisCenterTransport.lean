module

public import TruthMines.Results.OptimalMatrixOrbitDimension.BasisCenters

/-! # Quantitative transport of the centers on consecutive radial shells -/

@[expose] public section

open scoped BigOperators InnerProductSpace
namespace TruthMines.Results.OptimalMatrixOrbitDimension

theorem meanPoint_sub_bound {ι H : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (v z : ι → H) {K : ℝ}
    (hb : ∀ i, ‖v i-z i‖≤K) : ‖meanPoint v-meanPoint z‖≤K := by
  classical
  let N : ℝ := Fintype.card ι
  have hN : 0<N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  change ‖N⁻¹ • (∑ i, v i)-N⁻¹ • (∑ i, z i)‖ ≤ K
  rw [← smul_sub,← Finset.sum_sub_distrib,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hN.le),
    ← div_eq_inv_mul,div_le_iff₀ hN]
  calc
    _ ≤ ∑ i, ‖v i-z i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : ι, K := Finset.sum_le_sum (fun i _ => hb i)
    _ = _ := by simp [N,mul_comm]

variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ} [NeZero n] {F : RowSpace 𝕜 n → Coordinates m}

theorem RowBounds.basisCenter_radial {e r s : ℝ} (h : RowBounds F e)
    (hrs : r≤s) (b : RowBasis 𝕜 n) : ‖basisCenter F b s-basisCenter F b r‖≤s-r :=
  meanPoint_sub_bound _ _ fun i => h.radial_delta hrs (b.orthonormal.norm_eq_one i)

theorem RowBounds.basisCenter_member {t r s : ℝ} (h : RowBounds F ((t^6)^3))
    (ht : 0<t) (ht' : t≤1/16) (ht6 : t^6≤1/16) (hr : 0≤r) (hs : s≤1)
    (hstep : s-r=t^2) (b : RowBasis 𝕜 n) (i : Fin n) :
    |⟪basisCenter F b s-basisCenter F b r,atRadius F s (b i)-basisCenter F b s⟫_ℝ|
        ≤ 600*t^3 := by
  classical
  let Y := fun (a : ℝ) (j : Fin n) => atRadius F a (b j)
  let c := fun a => basisCenter F b a
  let z := fun a j => Y a j-c a
  let D := c s-c r
  let d := fun j => z s j-z r j
  have hrs : r≤s := by linarith [sq_nonneg t]
  have hs0 := hr.trans hrs
  have hD : ‖D‖≤t^2 := (h.basisCenter_radial hrs b).trans hstep.le
  have hd (j) : ‖d j‖≤2*t^2 := by
    have h1 := (h.radial_delta hrs (b.orthonormal.norm_eq_one j)).trans hstep.le
    have he : d j=Y s j-Y r j-D := by dsimp only [d,z,D]; abel
    rw [he]; exact (norm_sub_le _ _).trans (by linarith only [h1,hD])
  have hsq (j) : ‖d j‖^2≤4*t^4 := by
    have h' := (sq_le_sq₀ (norm_nonneg _) (by positivity : (0:ℝ)≤2*t^2)).mpr (hd j)
    nlinarith only [h']
  have hss (a : ℝ) (ha : 0≤a) (ha' : a≤1) (j k : Fin n) :
      |‖z a j‖^2-‖z a k‖^2| ≤ 256*t^6 := by
    have h0 := simplex_centered_differences (Y a) (h.basis_squares ht ht6 ha b) j k
    have h1 : a^2 ≤ 1 := by nlinarith [mul_nonneg (by linarith : 0≤1+a) (sub_nonneg.mpr ha')]
    change |‖z a j‖^2-‖z a k‖^2|≤ _ at h0
    nlinarith only [h0,mul_le_mul_of_nonneg_right h1 (pow_nonneg ht.le 6)]
  have hp (j : Fin n) : |⟪(2:ℝ) • D+d i+d j,z s i-z s j⟫_ℝ| ≤ 500*t^3 := by
    by_cases hij : i=j
    · subst j; simp; positivity
    have hh := h.pair_radial ht ht' ht6 hr hs hstep (b i) (b j)
      (b.orthonormal.norm_eq_one _) (b.orthonormal.norm_eq_one _) (b.orthonormal.2 hij)
    change |⟪(Y s i-Y r i)+(Y s j-Y r j),Y s i-Y s j⟫_ℝ|≤ _ at hh
    have hleft : (2:ℝ) • D+d i+d j=(Y s i-Y r i)+(Y s j-Y r j) := by
      dsimp only [d,z,D]; rw [two_smul]; abel
    have hright : z s i-z s j=Y s i-Y s j := by dsimp only [z]; abel
    rwa [hleft,hright]
  have hq (j : Fin n) : |⟪d i,z s i⟫_ℝ-⟪d j,z s j⟫_ℝ|≤256*t^6+4*t^4 :=
    centered_products_close _ _ _ _ (hss s hs0 hs i j) (hss r hr (hrs.trans hs) i j)
      (hsq i) (hsq j)
  have hz (a) : ∑ j, z a j=0 := sum_centered (Y a)
  have hdz : ∑ j, d j=0 := by simp only [d,Finset.sum_sub_distrib,hz,sub_self]
  have hh := center_motion_inner d (z s) D i hdz (hz s) hp hq
  have ht1 : t ≤ 1 := by linarith
  have h4 := pow_le_pow_of_le_one ht.le ht1 (by decide : 3≤4)
  have h6 := pow_le_pow_of_le_one ht.le ht1 (by decide : 3≤6)
  change |⟪D,z s i⟫_ℝ| ≤ _
  linarith only [hh,h4,h6,pow_nonneg ht.le 3]

/-- The direction need not belong to the reference basis. Compare its own
basis center at both ends of the radial increment. -/
theorem RowBounds.center_any_direction {t r s : ℝ} (h : RowBounds F ((t^6)^3))
    (ht : 0<t) (ht' : t≤1/16) (ht6 : t^6≤1/16) (hr : 0≤r) (hs : s≤1)
    (hstep : s-r=t^2) (b : RowBasis 𝕜 n) (u : RowSpace 𝕜 n) (hu : ‖u‖=1) :
    |⟪basisCenter F b s-basisCenter F b r,atRadius F s u-basisCenter F b s⟫_ℝ|
      ≤ 800*t^3 := by
  classical
  obtain ⟨a,ha⟩ := basis_through_unit u hu
  let C := basisCenter F b
  let A := basisCenter F a
  let y := atRadius F s u
  have hrs : r≤s := by linarith [sq_nonneg t]
  have hs0 := hr.trans hrs
  have hclose (q : ℝ) (h0 : 0≤q) (hq : q≤1) : ‖C q-A q‖≤16*t^3 := by
    have hh := h.basis_centers_close ht ht6 h0 b a
    nlinarith only [hh,mul_nonneg (sub_nonneg.mpr hq) (pow_nonneg ht.le 3)]
  have hpoint : ‖y-A s‖≤2 := by
    have hr1 : ‖y-atRadius F 0 u‖≤s := by simpa [y] using h.radial_delta hs0 hu
    have hr2 : ‖A s-A 0‖≤s := by simpa [A] using h.basisCenter_radial hs0 a
    have he0 : A 0=atRadius F 0 u := by
      have hn : (n:ℝ)≠0 := by exact_mod_cast (NeZero.ne n)
      simp [A,basisCenter,atRadius,meanPoint,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,hn]
    have hh := norm_sub_le (y-atRadius F 0 u) (A s-A 0)
    rw [he0,show y-atRadius F 0 u-(A s-atRadius F 0 u)=y-A s by abel] at hh
    rw [he0] at hr2
    linarith only [hr1,hr2,hs,hh]
  have hinc : ‖(C s-C r)-(A s-A r)‖≤32*t^3 := by
    have he : (C s-C r)-(A s-A r)=(C s-A s)-(C r-A r) := by abel
    rw [he]; exact (norm_sub_le _ _).trans (by linarith only [hclose s hs0 hs,hclose r hr (hrs.trans hs)])
  have hdelta : ‖C s-C r‖≤1 := (h.basisCenter_radial hrs b).trans (by linarith)
  have p := h.basisCenter_member ht ht' ht6 hr hs hstep a (0 : Fin n)
  rw [ha] at p
  change |⟪A s-A r,y-A s⟫_ℝ|≤ _ at p
  have q : |⟪(C s-C r)-(A s-A r),y-A s⟫_ℝ|≤64*t^3 :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul hinc hpoint (norm_nonneg _) (by positivity)).trans
      (le_of_eq (by ring)))
  have z : |⟪C s-C r,C s-A s⟫_ℝ|≤16*t^3 :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul hdelta (hclose s hs0 hs) (norm_nonneg _) (by norm_num)).trans
      (le_of_eq (one_mul _)))
  change |⟪C s-C r,y-C s⟫_ℝ| ≤ _
  rw [show y-C s=(y-A s)-(C s-A s) by abel,inner_sub_right]
  rw [inner_sub_left] at q
  refine (abs_sub _ _).trans ?_
  linarith only [(abs_le.mp q).1,(abs_le.mp q).2,(abs_le.mp p).1,(abs_le.mp p).2,
    abs_le.mpr (show -(664*t^3)≤⟪C s-C r,y-A s⟫_ℝ ∧ ⟪C s-C r,y-A s⟫_ℝ≤664*t^3 by
      constructor <;> linarith only [(abs_le.mp q).1,(abs_le.mp q).2,(abs_le.mp p).1,(abs_le.mp p).2]),
    z,pow_nonneg ht.le 3]

end TruthMines.Results.OptimalMatrixOrbitDimension
