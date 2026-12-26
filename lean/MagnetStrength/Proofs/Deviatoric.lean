-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MagnetStrength.Proofs.Cutoff

/-!
# Theorem 3: 3D Deviatoric-Stress Global Energy Law

Proves Theorem 3 (Eqs. 3.13–3.14 and the `f_⊥` anisotropy energy ceilings) directly from
Lemma 1 and `SpectralBounds`, with zero external hypotheses, plus a concrete non-vacuous
witness showing all standing hypotheses (H1)–(H4) hold together.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace MagnetStrength

/-- `vDev n` is a continuous linear map, hence globally Lipschitz with linear growth. -/
lemma isLinearGrowthLip_vDev (n : E3) (_hn : ‖n‖ = 1) : IsLinearGrowthLip (vDev n) := by
  let L : E3 →L[ℝ] E3 :=
    (3 : ℝ) • ((innerSL ℝ n).smulRight n) - ContinuousLinearMap.id ℝ E3
  have hLv : ∀ x, vDev n x = L x := by
    intro x
    simp [vDev, L, real_inner_comm, mul_smul]
  have hLip : LipschitzWith ‖L‖₊ (vDev n) := by
    simpa [funext hLv] using L.lipschitz
  refine ⟨fun R _ => ⟨‖L‖₊, fun x _ y _ => hLip x y⟩, max ‖L‖ 1, 1, by positivity, zero_lt_one, ?_⟩
  refine ae_of_all _ fun x _ => ?_
  have hfd : fderiv ℝ (vDev n) x = L := by
    have : vDev n = L := funext hLv
    rw [this]; exact L.fderiv
  refine ⟨?_, ?_⟩
  · rw [hLv x]
    calc ‖L x‖ ≤ ‖L‖ * ‖x‖ := L.le_opNorm x
      _ ≤ max ‖L‖ 1 * (1 + ‖x‖) := by
          have h1 : ‖L‖ ≤ max ‖L‖ 1 := le_max_left _ _
          have h2 : 0 ≤ max ‖L‖ 1 := le_trans zero_le_one (le_max_right _ _)
          nlinarith [norm_nonneg x]
  · rw [hfd]; exact le_max_left _ _

/-- Explicit symmetric gradient of `vDev n`: `D(vDev n) = 3 (n ⊗ n) - I`. -/
lemma symGrad_vDev (n x : E3) :
    symGrad (vDev n) x = Matrix.of fun i j => 3 * n i * n j - (if i = j then 1 else 0) := by
  let L : E3 →L[ℝ] E3 :=
    (3 : ℝ) • ((innerSL ℝ n).smulRight n) - ContinuousLinearMap.id ℝ E3
  have hLv : vDev n = L := funext fun y => by simp [vDev, L, real_inner_comm, mul_smul]
  have hfd : fderiv ℝ (vDev n) x = L := by rw [hLv]; exact L.fderiv
  have hinner : ∀ k : Fin 3, inner ℝ n (EuclideanSpace.single k (1 : ℝ)) = n k := by
    intro k
    rw [real_inner_comm, EuclideanSpace.inner_single_left]
    simp
  ext i j
  simp only [symGrad, Matrix.of_apply, hfd, L]
  simp [hinner]
  fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.single, PiLp.single_apply] <;> ring

/-- `vDev n` is globally divergence-free for any unit vector `n`. -/
lemma divV_vDev {n : E3} (hn : ‖n‖ = 1) (x : E3) : divV (vDev n) x = 0 := by
  have hnsq : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq n
    rw [hn, one_pow] at h
    simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using h.symm
  simp only [divV, symGrad_vDev, Matrix.trace, Matrix.diag, Matrix.of_apply, Fin.sum_univ_three,
    ↓reduceIte]
  nlinarith

/-- Maxwell contraction for `vDev n`: `-T_M : D(vDev n) = (‖B_⊥‖² - 2 B_∥²) / μ₀`. -/
lemma neg_frobInner_maxwell_vDev {μ₀ : ℝ} (hμ : 0 < μ₀) {n : E3} (hn : ‖n‖ = 1) (B x : E3) :
    -frobInner (maxwellTensor μ₀ B) (symGrad (vDev n) x) =
      (‖B - (inner ℝ B n) • n‖ ^ 2 - 2 * (inner ℝ B n) ^ 2) / μ₀ := by
  have hnsq : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq n
    rw [hn, one_pow] at h
    simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using h.symm
  have hBsq : ‖B‖ ^ 2 = B 0 ^ 2 + B 1 ^ 2 + B 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have hperp : ‖B - (inner ℝ B n) • n‖ ^ 2 = ‖B‖ ^ 2 - (inner ℝ B n) ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs, inner_smul_right]
    ring
  have hBn : inner ℝ B n = B 0 * n 0 + B 1 * n 1 + B 2 * n 2 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
  rw [hperp, symGrad_vDev]
  simp only [frobInner, maxwellTensor, Matrix.of_apply, Fin.sum_univ_three]
  norm_num
  rw [hBsq, hBn]
  field_simp [hμ.ne']
  nlinarith

/-- Stress contraction for `vDev n`: `σ : D(vDev n) = 3 nᵀ σ n - tr(σ)`. -/
lemma frobInner_stress_vDev (A : Mat3) (n x : E3) :
    frobInner A (symGrad (vDev n) x) = 3 * quadForm A n n - Matrix.trace A := by
  rw [symGrad_vDev]
  simp only [frobInner, quadForm, Matrix.trace, Matrix.diag, Matrix.of_apply, Fin.sum_univ_three]
  norm_num
  ring

/-- Squared Frobenius norm of `D(vDev n)` is `6` for any unit vector `n`. -/
lemma frobNormSq_symGrad_vDev {n : E3} (hn : ‖n‖ = 1) (x : E3) :
    frobNormSq (symGrad (vDev n) x) = 6 := by
  have hnsq : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq n
    rw [hn, one_pow] at h
    simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using h.symm
  rw [frobNormSq, symGrad_vDev]
  simp only [frobInner, Matrix.of_apply, Fin.sum_univ_three]
  norm_num
  have h4 : (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) ^ 2 = 1 := by rw [hnsq]; norm_num
  nlinarith [hnsq, h4]

/-- Pointwise Tresca bound: `|3 nᵀ σ n - tr(σ)| ≤ 2 σ_Y^Tresca`. -/
lemma abs_deviatoric_le_tresca {A : Mat3} {σY : ℝ} (hT : ObeysTresca A σY)
    {n : E3} (hn : ‖n‖ = 1) :
    |3 * quadForm A n n - Matrix.trace A| ≤ 2 * σY := by
  obtain ⟨hA, hE⟩ := hT
  have htr : Matrix.trace A = ∑ i : Fin 3, hA.eigenvalues i := hA.trace_eq_sum_eigenvalues
  obtain ⟨⟨i_min, hi_min⟩, ⟨j_max, hj_max⟩⟩ := quadForm_self_bounds hA n hn
  rw [htr, Fin.sum_univ_three, abs_le]
  constructor
  · fin_cases i_min <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi_min;
       linarith [hE 0 1, hE 0 2, hE 1 0, hE 1 2, hE 2 0, hE 2 1])
  · fin_cases j_max <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj_max;
       linarith [hE 0 1, hE 0 2, hE 1 0, hE 1 2, hE 2 0, hE 2 1])

/-- Pointwise von Mises bound: `|3 nᵀ σ n - tr(σ)| ≤ 2 σ_Y^vM`. -/
lemma abs_deviatoric_le_vonMises {A : Mat3} {σY : ℝ} (hVM : ObeysVonMises A σY)
    {n : E3} (hn : ‖n‖ = 1) :
    |3 * quadForm A n n - Matrix.trace A| ≤ 2 * σY := by
  have h1 := abs_frobInner_le_vonMises (A := A) (D := symGrad (vDev n) 0) (divV_vDev hn 0)
  rw [frobInner_stress_vDev, frobNormSq_symGrad_vDev hn] at h1
  have hsq : Real.sqrt (2 / 3 : ℝ) * Real.sqrt 6 = 2 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 3),
      show (2 / 3 : ℝ) * 6 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2 : Real.sqrt (2 / 3 : ℝ) * vonMisesStress A * Real.sqrt 6 = 2 * vonMisesStress A := by
    calc Real.sqrt (2 / 3 : ℝ) * vonMisesStress A * Real.sqrt 6
        = (Real.sqrt (2 / 3 : ℝ) * Real.sqrt 6) * vonMisesStress A := by ring
      _ = 2 * vonMisesStress A := by rw [hsq]
  rw [h2] at h1
  linarith [hVM.2]

/-- **Theorem 3 (Identity, Eq. 3.13):** Exact deviatoric-stress global virial identity for any
unit axis `n ∈ S²`, valid under static equilibrium (H1)–(H3) with arbitrary signed `p ∈ L¹`. -/
theorem thm_3_deviatoric_identity {μ₀ : ℝ} {Ωs : Set E3} {σ : E3 → Mat3} {B : E3 → E3}
    {p : E3 → ℝ} (h : StaticEquilibrium μ₀ Ωs σ B p) {n : E3} (hn : ‖n‖ = 1) :
    ∫ x, (‖B x - (inner ℝ (B x) n) • n‖ ^ 2 - 2 * (inner ℝ (B x) n) ^ 2) / μ₀ =
      ∫ x in Ωs, (3 * quadForm (σ x) n n - Matrix.trace (σ x)) := by
  have hcut := lemma1_cutoff h (isLinearGrowthLip_vDev n hn)
  have hdiv : ∫ x, p x * divV (vDev n) x = 0 := by
    simp [divV_vDev hn]
  rw [hdiv, add_zero] at hcut
  have hL : -(∫ x, frobInner (maxwellTensor μ₀ (B x)) (symGrad (vDev n) x)) =
      ∫ x, (‖B x - (inner ℝ (B x) n) • n‖ ^ 2 - 2 * (inner ℝ (B x) n) ^ 2) / μ₀ := by
    rw [← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun x => neg_frobInner_maxwell_vDev h.hμ₀ hn (B x) x)
  have hR : ∫ x in Ωs, frobInner (σ x) (symGrad (vDev n) x) =
      ∫ x in Ωs, (3 * quadForm (σ x) n n - Matrix.trace (σ x)) :=
    integral_congr_ae (ae_of_all _ fun x => frobInner_stress_vDev (σ x) n x)
  rw [← hL, ← hR]
  exact hcut

/-- **Theorem 3 (Main Energy Anisotropy Bound, Eq. 3.14):** Under either Tresca or von Mises
yield `σY` (with no tensile bound, invariant under arbitrary hydrostatic stress and arbitrary
`p ∈ L¹`), `|E_⊥ - 2 E_∥| ≤ ∫_{Ωs} σY dV`. -/
theorem thm_3_deviatoric_energy {μ₀ : ℝ} {Ωs : Set E3} {σ : E3 → Mat3} {B : E3 → E3}
    {p : E3 → ℝ} (h : StaticEquilibrium μ₀ Ωs σ B p) {n : E3} (hn : ‖n‖ = 1)
    {σY : E3 → ℝ} (hσY_int : IntegrableOn σY Ωs volume)
    (hyield : ∀ᵐ x ∂(volume.restrict Ωs), ObeysTresca (σ x) (σY x) ∨ ObeysVonMises (σ x) (σY x)) :
    |perpEnergy μ₀ B n - 2 * parallelEnergy μ₀ B n| ≤ ∫ x in Ωs, σY x := by
  have hμ := h.hμ₀
  have hid := thm_3_deviatoric_identity h hn
  have hpar_meas : AEStronglyMeasurable (fun x => inner ℝ (B x) n) volume := by
    have h1 := (innerSL ℝ n).continuous.comp_aestronglyMeasurable h.hB_L2.aestronglyMeasurable
    exact h1.congr (ae_of_all _ fun x => (real_inner_comm n (B x)).symm)
  have hpar_int : Integrable (fun x => (inner ℝ (B x) n) ^ 2 / (2 * μ₀)) volume := by
    have hsq := integrable_norm_sq_of_memLp h.hB_L2
    have hm : AEStronglyMeasurable (fun x => (inner ℝ (B x) n) ^ 2 / (2 * μ₀)) volume :=
      ((hpar_meas.pow 2).mul aestronglyMeasurable_const).congr
        (ae_of_all _ fun x => (div_eq_mul_inv _ _).symm)
    refine (hsq.div_const (2 * μ₀)).mono' hm (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hcs : |inner ℝ (B x) n| ≤ ‖B x‖ := by
      simpa [hn, mul_one] using abs_real_inner_le_norm (B x) n
    have hsq_le : (inner ℝ (B x) n) ^ 2 ≤ ‖B x‖ ^ 2 := by
      nlinarith [abs_nonneg (inner ℝ (B x) n), norm_nonneg (B x), sq_abs (inner ℝ (B x) n)]
    exact div_le_div_of_nonneg_right hsq_le (by positivity)
  have hperp_int : Integrable (fun x => ‖B x - (inner ℝ (B x) n) • n‖ ^ 2 / (2 * μ₀)) volume := by
    have hsq := integrable_norm_sq_of_memLp h.hB_L2
    have hm : AEStronglyMeasurable (fun x => ‖B x - (inner ℝ (B x) n) • n‖ ^ 2 / (2 * μ₀)) volume :=
      (((((h.hB_L2.aestronglyMeasurable.sub (hpar_meas.smul aestronglyMeasurable_const)).norm).pow 2).mul
        aestronglyMeasurable_const)).congr (ae_of_all _ fun x => (div_eq_mul_inv _ _).symm)
    refine (hsq.div_const (2 * μ₀)).mono' hm (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hpyth : ‖B x - (inner ℝ (B x) n) • n‖ ^ 2 = ‖B x‖ ^ 2 - (inner ℝ (B x) n) ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs, inner_smul_right]
      ring
    rw [hpyth]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (inner ℝ (B x) n)]) (by positivity)
  have hE : perpEnergy μ₀ B n - 2 * parallelEnergy μ₀ B n =
      (1 / 2 : ℝ) * ∫ x, (‖B x - (inner ℝ (B x) n) • n‖ ^ 2 - 2 * (inner ℝ (B x) n) ^ 2) / μ₀ := by
    unfold perpEnergy parallelEnergy
    rw [← integral_const_mul, ← integral_sub hperp_int (hpar_int.const_mul 2), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    field_simp [h.hμ₀.ne']
  rw [hE, hid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hpt : ∀ᵐ x ∂(volume.restrict Ωs),
      ‖3 * quadForm (σ x) n n - Matrix.trace (σ x)‖ ≤ 2 * σY x := by
    filter_upwards [hyield] with x hx
    rw [Real.norm_eq_abs]
    rcases hx with hT | hVM
    · exact abs_deviatoric_le_tresca hT hn
    · exact abs_deviatoric_le_vonMises hVM hn
  have hbound := norm_integral_le_of_norm_le (hσY_int.const_mul 2) hpt
  rw [Real.norm_eq_abs, integral_const_mul] at hbound
  linarith

/-- Corollary of Theorem 3: `E_mag ≤ σY * V_s / |2 - 3 f_⊥|` whenever `f_⊥ ≠ 2/3`,
yielding `E_mag ≤ σY V_s` for purely toroidal/transverse fields (`E_∥ = 0`) and
`E_mag ≤ (1/2) σY V_s` for purely axial fields (`E_⊥ = 0`). -/
theorem thm_3_energy_anisotropy_ratio {μ₀ : ℝ} {Ωs : Set E3} {σ : E3 → Mat3} {B : E3 → E3}
    {p : E3 → ℝ} (h : StaticEquilibrium μ₀ Ωs σ B p) {n : E3} (hn : ‖n‖ = 1)
    {σY : ℝ} (hσY : 0 ≤ σY)
    (hyield : ∀ᵐ x ∂(volume.restrict Ωs), ObeysTresca (σ x) σY ∨ ObeysVonMises (σ x) σY) :
    |perpEnergy μ₀ B n - 2 * parallelEnergy μ₀ B n| ≤ σY * volume.real Ωs ∧
    (parallelEnergy μ₀ B n = 0 → magEnergy μ₀ B ≤ σY * volume.real Ωs) ∧
    (perpEnergy μ₀ B n = 0 → magEnergy μ₀ B ≤ (1 / 2 : ℝ) * σY * volume.real Ωs) := by
  have hfin : volume Ωs < ⊤ := by
    obtain ⟨R₀, hR₀⟩ := h.hΩ_bdd.subset_closedBall (0 : E3)
    exact lt_of_le_of_lt (measure_mono hR₀) (measure_closedBall_lt_top (x := (0 : E3)))
  have hint : IntegrableOn (fun _ : E3 => σY) Ωs volume :=
    integrableOn_const (C := σY) (hs := hfin.ne)
  have h1 := thm_3_deviatoric_energy h hn hint hyield
  have hconst : ∫ _x in Ωs, σY = σY * volume.real Ωs := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [hconst] at h1
  have hμ := h.hμ₀
  have hpar_meas : AEStronglyMeasurable (fun x => inner ℝ (B x) n) volume := by
    have ha := (innerSL ℝ n).continuous.comp_aestronglyMeasurable h.hB_L2.aestronglyMeasurable
    exact ha.congr (ae_of_all _ fun x => (real_inner_comm n (B x)).symm)
  have hpar_int : Integrable (fun x => (inner ℝ (B x) n) ^ 2 / (2 * μ₀)) volume := by
    have hsq := integrable_norm_sq_of_memLp h.hB_L2
    have hm : AEStronglyMeasurable (fun x => (inner ℝ (B x) n) ^ 2 / (2 * μ₀)) volume :=
      ((hpar_meas.pow 2).mul aestronglyMeasurable_const).congr
        (ae_of_all _ fun x => (div_eq_mul_inv _ _).symm)
    refine (hsq.div_const (2 * μ₀)).mono' hm (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hcs : |inner ℝ (B x) n| ≤ ‖B x‖ := by simpa [hn, mul_one] using abs_real_inner_le_norm (B x) n
    have hle : (inner ℝ (B x) n) ^ 2 ≤ ‖B x‖ ^ 2 := by
      nlinarith [abs_nonneg (inner ℝ (B x) n), norm_nonneg (B x), sq_abs (inner ℝ (B x) n)]
    exact div_le_div_of_nonneg_right hle (by positivity)
  have hperp_int : Integrable (fun x => ‖B x - (inner ℝ (B x) n) • n‖ ^ 2 / (2 * μ₀)) volume := by
    have hsq := integrable_norm_sq_of_memLp h.hB_L2
    have hm : AEStronglyMeasurable (fun x => ‖B x - (inner ℝ (B x) n) • n‖ ^ 2 / (2 * μ₀)) volume :=
      (((((h.hB_L2.aestronglyMeasurable.sub (hpar_meas.smul aestronglyMeasurable_const)).norm).pow 2).mul
        aestronglyMeasurable_const)).congr (ae_of_all _ fun x => (div_eq_mul_inv _ _).symm)
    refine (hsq.div_const (2 * μ₀)).mono' hm (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hpyth : ‖B x - (inner ℝ (B x) n) • n‖ ^ 2 = ‖B x‖ ^ 2 - (inner ℝ (B x) n) ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs, inner_smul_right]; ring
    rw [hpyth]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (inner ℝ (B x) n)]) (by positivity)
  have hsum : magEnergy μ₀ B = perpEnergy μ₀ B n + parallelEnergy μ₀ B n := by
    unfold magEnergy perpEnergy parallelEnergy
    rw [← integral_add hperp_int hpar_int]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    have hpyth : ‖B x - (inner ℝ (B x) n) • n‖ ^ 2 = ‖B x‖ ^ 2 - (inner ℝ (B x) n) ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs, inner_smul_right]; ring
    rw [hpyth]; ring
  have hmag_nn : 0 ≤ magEnergy μ₀ B := integral_nonneg fun x => by positivity
  refine ⟨h1, ?_, ?_⟩
  · intro hpar0
    rw [hpar0, mul_zero, sub_zero] at h1
    rw [hpar0, add_zero] at hsum
    rw [← hsum, abs_of_nonneg hmag_nn] at h1
    exact h1
  · intro hperp0
    rw [hperp0, zero_sub, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    rw [hperp0, zero_add] at hsum
    rw [← hsum, abs_of_nonneg hmag_nn] at h1
    linarith

/-- Non-vacuous consistency witness: a bounded ball with uniform hydrostatic stress
`σ = I` on `Ωs = closedBall 0 1`, `p = 1_{Ωs}`, `B = 0` satisfies `StaticEquilibrium`,
`ObeysTresca σ 0`, and `ObeysVonMises σ 0` simultaneously. -/
theorem witness_staticEquilibrium_consistent :
    open Classical in
    let Ωs : Set E3 := Metric.closedBall 0 1
    let σ : E3 → Mat3 := fun x => if x ∈ Ωs then (1 : Mat3) else 0
    let p : E3 → ℝ := fun x => if x ∈ Ωs then 1 else 0
    StaticEquilibrium 1 Ωs σ (fun _ => 0) p ∧
      (∀ x ∈ Ωs, ObeysTresca (σ x) 0 ∧ ObeysVonMises (σ x) 0) := by
  classical
  dsimp only
  have hmeas : MeasurableSet (Metric.closedBall (0 : E3) 1) := measurableSet_closedBall
  have hfin : volume (Metric.closedBall (0 : E3) 1) < ⊤ := measure_closedBall_lt_top
  refine ⟨⟨zero_lt_one, hmeas, Metric.isBounded_closedBall, ?_, ?_, ?_, ?_, ?_,
    integrable_zero _ _ _, ⟨∅, Bornology.isBounded_empty, ae_of_all _ fun _ _ => rfl⟩, ?_⟩, ?_⟩
  · intro i j
    by_cases hij : i = j
    · subst hij
      exact (integrableOn_const (C := (1 : ℝ)) (hs := hfin.ne)).integrable_indicator hmeas |>.congr
        (ae_of_all _ fun x => by by_cases hx : x ∈ Metric.closedBall (0 : E3) 1 <;> simp [Set.indicator, hx])
    · exact (integrable_zero _ _ _).congr
        (ae_of_all _ fun x => by by_cases hx : x ∈ Metric.closedBall (0 : E3) 1 <;> simp [hx, hij])
  · refine ae_of_all _ fun x => ?_
    split_ifs
    · exact Matrix.isHermitian_one
    · exact Matrix.isHermitian_zero
  · exact ae_of_all _ fun x hx => if_neg hx
  · exact MemLp.zero
  · exact (integrableOn_const (C := (1 : ℝ)) (hs := hfin.ne)).integrable_indicator hmeas |>.congr
      (ae_of_all _ fun x => by by_cases hx : x ∈ Metric.closedBall (0 : E3) 1 <;> simp [Set.indicator, hx])
  · intro φ _ _
    have hzero : ∀ x,
        (if x ∈ Metric.closedBall (0 : E3) 1 then (1 : Mat3) else 0) -
          (if x ∈ Metric.closedBall (0 : E3) 1 then (1 : ℝ) else 0) • (1 : Mat3) +
          maxwellTensor 1 0 = 0 := by
      intro x
      have hM : maxwellTensor 1 0 = 0 := by
        ext i j; simp [maxwellTensor]
      rw [hM, add_zero]
      split_ifs <;> simp
    have hfn : (fun x => frobInner ((if x ∈ Metric.closedBall (0 : E3) 1 then (1 : Mat3) else 0) -
        (if x ∈ Metric.closedBall (0 : E3) 1 then (1 : ℝ) else 0) • (1 : Mat3) +
        maxwellTensor 1 0) (symGrad φ x)) = fun _ => 0 := by
      ext x; rw [hzero x]; simp [frobInner]
    rw [hfn, integral_zero]
    simp
  · intro x hx
    simp only [if_pos hx]
    refine ⟨⟨Matrix.isHermitian_one, fun i j => ?_⟩, Matrix.isHermitian_one, ?_⟩
    · have heig : ∀ k : Fin 3, (Matrix.isHermitian_one (n := Fin 3) (α := ℝ)).eigenvalues k = 1 := by
        intro k
        have h := (Matrix.isHermitian_one (n := Fin 3) (α := ℝ)).mulVec_eigenvectorBasis k
        simp only [Matrix.one_mulVec] at h
        have hne : (Matrix.isHermitian_one (n := Fin 3) (α := ℝ)).eigenvectorBasis k ≠ 0 :=
          ((Matrix.isHermitian_one (n := Fin 3) (α := ℝ)).eigenvectorBasis.orthonormal.ne_zero k)
        have hv : (1 : ℝ) • (Matrix.isHermitian_one (n := Fin 3) (α := ℝ)).eigenvectorBasis k =
            (Matrix.isHermitian_one (n := Fin 3) (α := ℝ)).eigenvalues k •
              (Matrix.isHermitian_one (n := Fin 3) (α := ℝ)).eigenvectorBasis k := by
          ext m
          simpa using congrFun h m
        exact (smul_left_injective ℝ hne hv).symm
      rw [heig i, heig j, sub_self]
    · unfold vonMisesStress devPart frobNormSq frobInner
      have htr : Matrix.trace (1 : Mat3) = 3 := by simp [Matrix.trace]
      rw [htr]
      norm_num [Fin.sum_univ_three]

end MagnetStrength
