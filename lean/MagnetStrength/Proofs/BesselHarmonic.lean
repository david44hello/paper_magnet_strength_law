-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MagnetStrength.Proofs.Bessel
public import MagnetStrength.Proofs.HarmonicMeanValue
public import MagnetStrength.Proofs.Corollaries
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Theorem 1(b): Unconditional 3D Harmonic Fourier–Bessel Central-Field Ceiling (Eqs. 3.4 & 3.6)

Proves directly from 3D harmonicity `Δu = 0` and square-integrability `u ∈ L²(cylBore R_in)`
(with ZERO external Fourier–Bessel hypotheses `hFourierBessel`, ZERO `K₀` singularities, and
ZERO 3D Green's second identity on cylinders):

1. `besselI0` and `besselI1` are `C^∞` on `ℝ` via the shift hierarchy `I_k'(x) = (x/2) I_{k+1}(x)`.
2. Every `C²` harmonic `u ∈ L²(cylBore R_in)` equals its convolution `u * φ_δ` on `cylBore R'`
   (`R' < R_in`) with a smooth radial mollifier `φ_δ`, yielding uniform `L^∞`, uniform `L²(ℝ_z)`,
   and `|z| → ∞` vanishing bounds for `u`, `∂_k u`, and `∂_j ∂_k u`.
3. The azimuthal average `U(ρ, z) = (1/(2π)) ∫₀^{2π} u(ρ cos θ, ρ sin θ, z) dθ` solves the
   axisymmetric Laplace PDE `ρ ∂_ρ² U + ∂_ρ U + ρ ∂_z² U = 0`.
4. For every `η ∈ C^∞_c(ℝ, ℂ)` with harmonic kernel `K_η(ρ, ·) = 𝓕⁻(I₀(2π · ρ) η)`, the
   Wronskian `W_η(ρ) = ρ ∫_ℝ (∂_ρ U · K_η - U · ∂_ρ K_η) dz` satisfies `W_η'(ρ) = 0` and
   `W_η(0) = 0`, hence `W_η(ρ) = 0`.
5. Differentiating the Fourier-quotient pairing `Q_η(ρ) = ⟪Uhat(ρ), (η / I₀(2π · ρ))⟫` gives
   `Q_η'(ρ₀) = (1/ρ₀) W_{η / I₀²}(ρ₀) = 0`, hence `Uhat(ρ) = I₀(2π · ρ) Uhat(0)` a.e.
6. Plancherel + Tonelli + `lommel_integral` + Fourier inversion + `thm_1b_bessel_cauchy_schwarz`
   and `R' → R_in⁻` yield Eq. (3.4) unconditionally:
   `cCyl * R_in * u 0 ^ 2 ≤ ∫ x in cylBore R_in, u x ^ 2 / (π R_in²)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Real FourierTransform SchwartzMap
open scoped ContDiff RealInnerProductSpace

namespace MagnetStrength

/-! ## Section 1: Smoothness (`C^∞`) and ODE of `besselI0` and `besselI1` -/

/-- Auxiliary Bessel series `I_k(x) = ∑' n, (x/2)^{2n} / (n! (n + k)!)`, satisfying
`I_0 = besselI0`, `besselI1 x = (x/2) I_1(x)`, and `I_k'(x) = (x/2) I_{k+1}(x)` everywhere. -/
private def besselAux (k : ℕ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, (x / 2) ^ (2 * n) / ((Nat.factorial n : ℝ) * (Nat.factorial (n + k) : ℝ))

private lemma summable_besselAux (k : ℕ) (x : ℝ) :
    Summable fun n : ℕ =>
      (x / 2) ^ (2 * n) / ((Nat.factorial n : ℝ) * (Nat.factorial (n + k) : ℝ)) := by
  have h1 : Summable fun n : ℕ => ((|x| / 2) ^ 2) ^ n / (Nat.factorial n : ℝ) :=
    Real.summable_pow_div_factorial _
  refine Summable.of_norm_bounded h1 fun n => ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Nat.factorial n : ℝ) * (Nat.factorial (n + k) : ℝ)),
    pow_mul]
  have hge1 : (1 : ℝ) ≤ (Nat.factorial (n + k) : ℝ) := by exact_mod_cast Nat.factorial_pos (n + k)
  have hfac : (Nat.factorial n : ℝ) ≤ (Nat.factorial n : ℝ) * (Nat.factorial (n + k) : ℝ) := by
    nlinarith [show (0 : ℝ) ≤ (Nat.factorial n : ℝ) by positivity]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac

private lemma besselAux_zero_eq : besselAux 0 = besselI0 := by
  ext x; unfold besselAux besselI0
  refine tsum_congr fun n => ?_
  simp [sq]

private lemma besselI1_eq_half_mul_besselAux_one (x : ℝ) :
    besselI1 x = (x / 2) * besselAux 1 x := by
  unfold besselI1 besselAux
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [pow_succ]; ring

private lemma hasDerivAt_besselAux (k : ℕ) (x : ℝ) :
    HasDerivAt (besselAux k) ((x / 2) * besselAux (k + 1) x) x := by
  let R := |x| + 1
  let f : ℕ → ℝ → ℝ := fun n y =>
    (y / 2) ^ (2 * n) / ((Nat.factorial n : ℝ) * (Nat.factorial (n + k) : ℝ))
  let f' : ℕ → ℝ → ℝ := fun n y =>
    if n = 0 then 0 else
      (y / 2) * ((y / 2) ^ (2 * (n - 1)) /
        ((Nat.factorial (n - 1) : ℝ) * (Nat.factorial ((n - 1) + (k + 1)) : ℝ)))
  have hf_deriv : ∀ n y, HasDerivAt (f n) (f' n y) y := by
    intro n y
    cases n with
    | zero =>
      simp only [f, f', mul_zero, pow_zero, ↓reduceIte]
      exact hasDerivAt_const y _
    | succ m =>
      simp only [f, f', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) y := by
        simpa using (hasDerivAt_id' y).div_const (2 : ℝ)
      have h2 := (h1.pow (2 * (m + 1))).div_const
        ((Nat.factorial (m + 1) : ℝ) * (Nat.factorial (m + 1 + k) : ℝ))
      convert h2 using 1
      have hfac : (Nat.factorial (m + 1) : ℝ) = ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hidx : m + (k + 1) = m + 1 + k := by omega
      have hpow : (y / 2) ^ (2 * (m + 1) - 1) = (y / 2) * (y / 2) ^ (2 * m) := by
        have : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
        rw [this, pow_succ]; ring
      rw [hidx, hfac, hpow]
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hfm : (Nat.factorial m : ℝ) ≠ 0 := by positivity
      have hfk : (Nat.factorial (m + 1 + k) : ℝ) ≠ 0 := by positivity
      field_simp [hm1, hfm, hfk]
      push_cast; ring
  let u : ℕ → ℝ := fun n =>
    if n = 0 then 0 else
      (R / 2) * ((R / 2) ^ (2 * (n - 1)) /
        ((Nat.factorial (n - 1) : ℝ) * (Nat.factorial ((n - 1) + (k + 1)) : ℝ)))
  have hu_sum : Summable u := by
    rw [← summable_nat_add_iff 1]
    have hfn : (fun n : ℕ => u (n + 1)) = fun n : ℕ =>
        (R / 2) * ((R / 2) ^ (2 * n) /
          ((Nat.factorial n : ℝ) * (Nat.factorial (n + (k + 1)) : ℝ))) := by
      ext n; simp [u]
    rw [hfn]; exact (summable_besselAux (k + 1) R).mul_left (R / 2)
  have hbound : ∀ n, ∀ y ∈ Metric.ball x 1, ‖f' n y‖ ≤ u n := by
    intro n y hy
    cases n with
    | zero => simp [f', u]
    | succ m =>
      have hyR : |y| ≤ R := by
        have hdist : |y - x| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hy
        have htri := abs_add_le (y - x) x; rw [sub_add_cancel] at htri
        dsimp only [R]; linarith
      simp only [f', u, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Real.norm_eq_abs, abs_mul,
        abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Nat.factorial m : ℝ) * (Nat.factorial (m + (k + 1)) : ℝ))]
      exact mul_le_mul (div_le_div_of_nonneg_right hyR (by norm_num))
        (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hyR (by norm_num)) _)
          (by positivity))
        (by positivity) (by positivity)
  have htsum_eq : ∑' n : ℕ, f' n x = (x / 2) * besselAux (k + 1) x := by
    have hs := Summable.of_norm_bounded hu_sum fun n => hbound n x (Metric.mem_ball_self zero_lt_one)
    rw [hs.tsum_eq_zero_add]
    simp only [f', ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel, zero_add]
    unfold besselAux; rw [tsum_mul_left]
  have hmain := hasDerivAt_tsum_of_isPreconnected hu_sum Metric.isOpen_ball
    (convex_ball x 1).isPreconnected (fun n y _ => hf_deriv n y) hbound
    (Metric.mem_ball_self zero_lt_one) (summable_besselAux k x) (Metric.mem_ball_self zero_lt_one)
  rw [htsum_eq] at hmain
  exact hmain

private lemma contDiff_nat_besselAux : ∀ (m k : ℕ), ContDiff ℝ m (besselAux k) := by
  intro m
  induction m with
  | zero =>
    intro k
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_besselAux k x).continuousAt)
  | succ m ih =>
    intro k
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun x => (hasDerivAt_besselAux k x).differentiableAt, ?_, ?_⟩
    · simp
    · have hder : deriv (besselAux k) = fun x => (x / 2) * besselAux (k + 1) x :=
        funext fun x => (hasDerivAt_besselAux k x).deriv
      rw [hder]
      exact (contDiff_id.div_const 2).mul (ih (k + 1))

theorem contDiff_besselI0 : ContDiff ℝ ∞ besselI0 := by
  rw [← besselAux_zero_eq, contDiff_infty]
  exact fun m => contDiff_nat_besselAux m 0

theorem contDiff_besselI1 : ContDiff ℝ ∞ besselI1 := by
  have hfn : besselI1 = fun x => (x / 2) * besselAux 1 x := funext besselI1_eq_half_mul_besselAux_one
  rw [hfn]
  exact (contDiff_id.div_const 2).mul (contDiff_infty.mpr fun m => contDiff_nat_besselAux m 1)

theorem besselI0_even (x : ℝ) : besselI0 (-x) = besselI0 x := by
  unfold besselI0
  refine tsum_congr fun n => ?_
  have h1 : (-x / 2) ^ (2 * n) = (x / 2) ^ (2 * n) := by
    rw [neg_div, pow_mul, neg_sq, ← pow_mul]
  rw [h1]

theorem besselI0_ode (t : ℝ) :
    t * deriv besselI1 t + besselI1 t = t * besselI0 t := by
  have h1 := hasDerivAt_mul_besselI1 t
  have h2 := (hasDerivAt_id' t).mul (contDiff_besselI1.differentiable (by simp) t).hasDerivAt
  have heq := h1.unique h2
  linarith

/-! ## Section 2: Uniform `C / (1 + (2π z)²)` Decay for Compactly Supported `C²` Inverse Fourier Transforms -/

/-- For any `h : ℝ → ℂ` of class `C²` supported inside `[-K, K]` (`K > 0`), its inverse Fourier
transform `𝓕⁻ h z = ∫ ξ, exp(2π i ξ z) * h ξ` satisfies the universal pointwise decay bound
`‖𝓕⁻ h z‖ ≤ (2 K * (sup |h| + sup |h''|)) / (1 + (2π z)²)`. -/
lemma norm_fourierInv_le_inv_one_add_sq {h : ℝ → ℂ} {K M0 M2 : ℝ}
    (hK : 0 < K) (_hM0 : 0 ≤ M0) (hM2 : 0 ≤ M2)
    (hh_cd : ContDiff ℝ 2 h)
    (hh_supp : ∀ ξ : ℝ, K ≤ |ξ| → h ξ = 0)
    (hb0 : ∀ ξ ∈ Set.Icc (-K) K, ‖h ξ‖ ≤ M0)
    (hb2 : ∀ ξ ∈ Set.Icc (-K) K, ‖deriv (deriv h) ξ‖ ≤ M2)
    (z : ℝ) :
    ‖𝓕⁻ h z‖ ≤ (2 * K * (M0 + M2)) / (1 + (2 * Real.pi * z) ^ 2) := by
  have hh_cs : HasCompactSupport h :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -K) (b := K)) fun ξ hξ => by
      by_contra hnot
      simp only [Set.mem_Icc, not_and_or, not_le] at hnot
      exact hξ (hh_supp ξ (by rcases hnot with h1 | h2 <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]] <;> linarith))
  have hh'_zero : ∀ ξ : ℝ, K < |ξ| → deriv h ξ = 0 := fun ξ hξ => by
    have hev : h =ᶠ[𝓝 ξ] fun _ => (0 : ℂ) := by
      have hopen : IsOpen {t : ℝ | K < |t|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds hξ] with t ht
      exact hh_supp t ht.le
    rw [hev.deriv_eq, deriv_const]
  have hh'_cont : Continuous (deriv h) := hh_cd.continuous_deriv (by norm_num)
  have hh'_K : deriv h K = 0 ∧ deriv h (-K) = 0 := by
    constructor
    · have htend : Tendsto (deriv h) (𝓝[>] K) (𝓝 (deriv h K)) :=
        hh'_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h0 : Tendsto (deriv h) (𝓝[>] K) (𝓝 0) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with t ht
          exact (hh'_zero t (by rw [abs_of_pos (lt_trans hK ht)]; exact ht)).symm)
      exact tendsto_nhds_unique htend h0
    · have htend : Tendsto (deriv h) (𝓝[<] (-K)) (𝓝 (deriv h (-K))) :=
        hh'_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h0 : Tendsto (deriv h) (𝓝[<] (-K)) (𝓝 0) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with t ht
          have hlt : t < -K := ht
          exact (hh'_zero t (by rw [abs_of_neg (by linarith)]; linarith)).symm)
      exact tendsto_nhds_unique htend h0
  have hh_K : h K = 0 ∧ h (-K) = 0 :=
    ⟨hh_supp K (by rw [abs_of_pos hK]), hh_supp (-K) (by rw [abs_neg, abs_of_pos hK])⟩
  have hF_eq : 𝓕⁻ h z = ∫ ξ in (-K)..K, Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (z : ℂ))) * h ξ := by
    rw [Real.fourierInv_eq']
    have hcongr : ∀ ξ : ℝ, Complex.exp (↑(2 * Real.pi * inner ℝ ξ z) * Complex.I) • h ξ =
        Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (z : ℂ))) * h ξ := fun ξ => by
      simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, Complex.ofReal_mul]
      congr 2; push_cast; ring
    simp_rw [hcongr]
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    dsimp only
    by_cases hmem : ξ ∈ Set.Ioc (-K) K
    · rw [Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem]
      have h0 : h ξ = 0 := by
        apply hh_supp
        simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hmem
        rcases hmem with h1 | h2
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [h0, mul_zero]
  have hnorm_exp : ∀ ξ : ℝ, ‖Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (z : ℂ)))‖ = 1 := fun ξ => by
    have hre : (2 * Real.pi * Complex.I * ((ξ : ℂ) * (z : ℂ))).re = 0 := by
      simp [Complex.mul_re, Complex.I_re, Complex.I_im]
    rw [Complex.norm_exp, hre, Real.exp_zero]
  have hB0 : ‖𝓕⁻ h z‖ ≤ 2 * K * M0 := by
    rw [hF_eq]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun ξ : ℝ => Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (z : ℂ))) * h ξ)
      (C := M0) (a := -K) (b := K) fun ξ hξ => by
      rw [Set.uIoc_of_le (by linarith)] at hξ
      rw [norm_mul, hnorm_exp ξ, one_mul]
      exact hb0 ξ ⟨hξ.1.le, hξ.2⟩
    have habs : |K - -K| = 2 * K := by rw [abs_of_pos (by linarith)]; ring
    rw [habs] at hle; linarith
  have hB2 : (2 * Real.pi * z) ^ 2 * ‖𝓕⁻ h z‖ ≤ 2 * K * M2 := by
    by_cases hz : z = 0
    · subst hz; simp [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * K) hM2]
    · let c : ℂ := 2 * Real.pi * Complex.I * (z : ℂ)
      have hc_norm : ‖c‖ = 2 * Real.pi * |z| := by
        dsimp only [c]
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have hexp_d : ∀ ξ : ℝ,
          HasDerivAt (fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * ((t : ℂ) * (z : ℂ))))
            (c * Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (z : ℂ)))) ξ := fun ξ => by
        have hlin : HasDerivAt (fun t : ℝ => 2 * Real.pi * Complex.I * ((t : ℂ) * (z : ℂ))) c ξ := by
          have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) ξ := Complex.ofRealCLM.hasDerivAt
          convert ((h1.mul_const (z : ℂ)).const_mul (2 * Real.pi * Complex.I)) using 1
          dsimp only [c]; ring
        have h2 := hlin.cexp
        convert h2 using 1
        ring
      have hh'_cd : ContDiff ℝ 1 (deriv h) :=
        (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) h from hh_cd)).2.2
      have hh'_d : ∀ ξ : ℝ, HasDerivAt h (deriv h ξ) ξ := fun ξ =>
        (hh_cd.differentiable (by norm_num) ξ).hasDerivAt
      have hh''_d : ∀ ξ : ℝ, HasDerivAt (deriv h) (deriv (deriv h) ξ) ξ := fun ξ =>
        (hh'_cd.differentiable (by norm_num) ξ).hasDerivAt
      have hh''_cont : Continuous (deriv (deriv h)) :=
        hh'_cd.continuous_deriv (by norm_num)
      have hexp_cont : Continuous (fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * ((t : ℂ) * (z : ℂ)))) :=
        Complex.continuous_exp.comp (continuous_const.mul ((Complex.continuous_ofReal).mul continuous_const))
      -- First IBP: `c * ∫ exp * h = -∫ exp * h'`
      have hibp1 : c * (∫ ξ in (-K)..K, Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (z : ℂ))) * h ξ) =
          -(∫ ξ in (-K)..K, Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (z : ℂ))) * deriv h ξ) := by
        have hi1 : IntervalIntegrable (fun ξ : ℝ => c * Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (z : ℂ))) * h ξ)
            volume (-K) K :=
          ((continuous_const.mul hexp_cont).mul hh_cd.continuous).intervalIntegrable (-K) K
        have hi2 : IntervalIntegrable (fun ξ : ℝ => Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (z : ℂ))) * deriv h ξ)
            volume (-K) K :=
          (hexp_cont.mul hh'_cont).intervalIntegrable (-K) K
        have hsum : ∫ ξ in (-K)..K,
            (c * Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (z : ℂ))) * h ξ +
              Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (z : ℂ))) * deriv h ξ) = 0 := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun t => Complex.exp (2 * Real.pi * Complex.I * ((t : ℂ) * (z : ℂ))) * h t)
            (fun ξ _ => (hexp_d ξ).mul (hh'_d ξ)) (hi1.add hi2)]
          simp [hh_K.1, hh_K.2]
        rw [intervalIntegral.integral_add hi1 hi2] at hsum
        have hpull : ∫ ξ in (-K)..K, c * Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (z : ℂ))) * h ξ =
            c * ∫ ξ in (-K)..K, Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (z : ℂ))) * h ξ := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun ξ _ => by ring
        rw [hpull] at hsum
        exact eq_neg_of_add_eq_zero_left hsum
      -- Second IBP: `c * ∫ exp * h' = -∫ exp * h''`
      have hibp2 : c * (∫ ξ in (-K)..K, Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (z : ℂ))) * deriv h ξ) =
          -(∫ ξ in (-K)..K, Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (z : ℂ))) * deriv (deriv h) ξ) := by
        have hi1 : IntervalIntegrable (fun ξ : ℝ => c * Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (z : ℂ))) * deriv h ξ)
            volume (-K) K :=
          ((continuous_const.mul hexp_cont).mul hh'_cont).intervalIntegrable (-K) K
        have hi2 : IntervalIntegrable (fun ξ : ℝ => Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (z : ℂ))) * deriv (deriv h) ξ)
            volume (-K) K :=
          (hexp_cont.mul hh''_cont).intervalIntegrable (-K) K
        have hsum : ∫ ξ in (-K)..K,
            (c * Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (z : ℂ))) * deriv h ξ +
              Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (z : ℂ))) * deriv (deriv h) ξ) = 0 := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun t => Complex.exp (2 * Real.pi * Complex.I * ((t : ℂ) * (z : ℂ))) * deriv h t)
            (fun ξ _ => (hexp_d ξ).mul (hh''_d ξ)) (hi1.add hi2)]
          simp [hh'_K.1, hh'_K.2]
        rw [intervalIntegral.integral_add hi1 hi2] at hsum
        have hpull : ∫ ξ in (-K)..K, c * Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (z : ℂ))) * deriv h ξ =
            c * ∫ ξ in (-K)..K, Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (z : ℂ))) * deriv h ξ := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun ξ _ => by ring
        rw [hpull] at hsum
        exact eq_neg_of_add_eq_zero_left hsum
      have hcomb : c ^ 2 * 𝓕⁻ h z =
          ∫ ξ in (-K)..K, Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (z : ℂ))) * deriv (deriv h) ξ := by
        rw [hF_eq, sq, mul_assoc, hibp1, mul_neg, hibp2, neg_neg]
      have hnorm_eq : ‖c ^ 2 * 𝓕⁻ h z‖ = (2 * Real.pi * z) ^ 2 * ‖𝓕⁻ h z‖ := by
        rw [norm_mul, norm_pow, hc_norm, mul_pow, sq_abs]; ring
      rw [← hnorm_eq, hcomb]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun ξ : ℝ => Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (z : ℂ))) * deriv (deriv h) ξ)
        (C := M2) (a := -K) (b := K) fun ξ hξ => by
        rw [Set.uIoc_of_le (by linarith)] at hξ
        rw [norm_mul, hnorm_exp ξ, one_mul]
        exact hb2 ξ ⟨hξ.1.le, hξ.2⟩
      have habs : |K - -K| = 2 * K := by rw [abs_of_pos (by linarith)]; ring
      rw [habs] at hle; linarith
  have hden : 0 < 1 + (2 * Real.pi * z) ^ 2 := by positivity
  rw [le_div_iff₀ hden]
  linarith

/-! ## Section 3: Smooth Radial Mollifier Representation & Uniform `L^∞` / `L²(ℝ_z)` Bounds for Harmonic `u` -/

/-- Triangle inequality for the cylindrical radius `cylRho`. -/
lemma cylRho_add_le (x y : E3) : cylRho (x + y) ≤ cylRho x + cylRho y := by
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then x 0 else x 1)
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then y 0 else y 1)
  have hp : cylRho x = ‖p‖ := by
    unfold cylRho; rw [EuclideanSpace.norm_eq]; simp [p, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hq : cylRho y = ‖q‖ := by
    unfold cylRho; rw [EuclideanSpace.norm_eq]; simp [q, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hpq : cylRho (x + y) = ‖p + q‖ := by
    unfold cylRho; rw [EuclideanSpace.norm_eq]
    simp [p, q, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  rw [hp, hq, hpq]; exact norm_add_le p q

lemma cylRho_le_norm (x : E3) : cylRho x ≤ ‖x‖ := by
  have hsq : cylRho x ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [cylRho_sq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    linarith [sq_nonneg (x 2)]
  exact le_of_sq_le_sq hsq (norm_nonneg x)

/-- Shifted spherical mean-value identity: for any `C²` harmonic function `u` on `cylBore R_in`,
any center `x` and radius `r > 0` with `cylRho x + r < R_in`,
`∫ uS : sphere 0 1, u (x + r • uS) ∂volume.toSphere = 4π * u x`. -/
lemma meanValue_sphere_of_harmonic_at {R_in : ℝ} {u : E3 → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u (cylBore R_in))
    (hu_harm : ∀ y ∈ cylBore R_in, lap3 u y = 0)
    {x : E3} {r : ℝ} (hr : 0 < r) (hx : cylRho x + r < R_in) :
    ∫ uS : Metric.sphere (0 : E3) 1, u (x + r • uS.val) ∂(volume : Measure E3).toSphere =
      4 * Real.pi * u x := by
  let δ := R_in - cylRho x
  have hδ : r < δ := by dsimp only [δ]; linarith
  have hδ_pos : 0 < δ := lt_trans hr hδ
  have hball_sub : ∀ s : ℝ, 0 < s → s < δ → ∀ y ∈ sphBall s, x + y ∈ cylBore R_in := fun s _ hs y hy => by
    have h1 : cylRho (x + y) ≤ cylRho x + cylRho y := cylRho_add_le x y
    have h2 : cylRho y ≤ ‖y‖ := cylRho_le_norm y
    have h3 : ‖y‖ < s := hy
    change cylRho (x + y) < R_in; dsimp only [δ] at hs; linarith
  have hball_mv : ∀ s ∈ Set.Ioo (0 : ℝ) δ,
      ∫ y in sphBall s, u (x + y) = (4 / 3 : ℝ) * Real.pi * s ^ 3 * u x := fun s hs => by
    let v : E3 → ℝ := fun y => u (x + y)
    have hv_cd : ContDiffOn ℝ 2 v (sphBall s) :=
      hu_cd.comp (contDiff_const.add contDiff_id).contDiffOn (hball_sub s hs.1 hs.2)
    have hv_harm : ∀ y ∈ sphBall s, lap3 v y = 0 := fun y hy => by
      have hshift_p : ∀ (k : Fin 3) (f : E3 → ℝ) (z : E3),
          partialDeriv k (fun w => f (x + w)) z = partialDeriv k f (x + z) := fun k f z => by
        unfold partialDeriv
        rw [fderiv_comp_add_left]
      have hv_lap : lap3 v y = lap3 u (x + y) := by
        unfold lap3
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1 : partialDeriv k v = fun w => partialDeriv k u (x + w) := funext (hshift_p k u)
        rw [h1, hshift_p k (partialDeriv k u) y]
      rw [hv_lap, hu_harm (x + y) (hball_sub s hs.1 hs.2 y hy)]
    have hv_int : IntegrableOn v (sphBall s) volume := by
      have hcb_sub : Metric.closedBall (0 : E3) s ⊆ {y : E3 | x + y ∈ cylBore R_in} := fun y hy => by
        have h1 := cylRho_add_le x y
        have h2 := cylRho_le_norm y
        have h3 : ‖y‖ ≤ s := mem_closedBall_zero_iff.mp hy
        change cylRho (x + y) < R_in; dsimp only [δ] at hs; linarith [hs.2]
      have hball_eq : sphBall s = Metric.ball (0 : E3) s := by ext y; simp [sphBall]
      rw [hball_eq]
      exact ((hu_cd.continuousOn.comp (continuous_const.add continuous_id).continuousOn hcb_sub).integrableOn_compact
        (isCompact_closedBall (0 : E3) s)).mono_set Metric.ball_subset_closedBall
    have hmv := meanValue_ball_of_harmonic hs.1 hv_cd hv_int hv_harm
    have hv0 : v 0 = u x := by simp [v]
    rw [hv0, volume_real_sphBall hs.1.le] at hmv
    have hV : 0 < (4 / 3 : ℝ) * Real.pi * s ^ 3 := by
      have hs_pos : 0 < s := hs.1
      positivity
    have h1 := congrArg (fun t => ((4 / 3 : ℝ) * Real.pi * s ^ 3) * t) hmv
    have h2 : ((4 / 3 : ℝ) * Real.pi * s ^ 3) * (1 / ((4 / 3 : ℝ) * Real.pi * s ^ 3) * ∫ y in sphBall s, v y) =
        ∫ y in sphBall s, v y := by field_simp [hV.ne', hs.1.ne']
    linarith [h1, h2]
  -- Express `F(s) = ∫_{sphBall s} u(x + y)` as `∫_{0..s} t² S(t) dt` and differentiate at `r`!
  let μS : Measure (Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere
  have : IsFiniteMeasure μS := by
    refine ⟨?_⟩; rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin]
    exact ENNReal.mul_lt_top (by simp) measure_ball_lt_top
  let S : ℝ → ℝ := fun t => ∫ uS : Metric.sphere (0 : E3) 1, u (x + t • uS.val) ∂μS
  have hS_cont : ContinuousOn S (Set.Ioo (0 : ℝ) δ) := by
    intro t0 ht0
    let ε := min (t0 / 2) ((δ - t0) / 2)
    have hε_pos : 0 < ε := lt_min (by linarith [ht0.1]) (by linarith [ht0.2])
    have hK_sub : ∀ p ∈ Set.Icc (t0 - ε) (t0 + ε) ×ˢ Metric.sphere (0 : E3) 1,
        x + p.1 • p.2 ∈ cylBore R_in := fun ⟨t, w⟩ ⟨ht, hw⟩ => by
      have h1 : cylRho (x + t • w) ≤ cylRho x + cylRho (t • w) := cylRho_add_le _ _
      have h2 : cylRho (t • w) ≤ ‖t • w‖ := cylRho_le_norm _
      have ht_pos : 0 < t := by linarith [ht.1, min_le_left (t0 / 2) ((δ - t0) / 2)]
      have ht_lt : t < δ := by linarith [ht.2, min_le_right (t0 / 2) ((δ - t0) / 2)]
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le, mem_sphere_zero_iff_norm.mp hw, mul_one] at h2
      change cylRho (x + t • w) < R_in; dsimp only [δ] at ht_lt; linarith
    have hcomp_cont : ContinuousOn (fun p : ℝ × E3 => u (x + p.1 • p.2))
        (Set.Icc (t0 - ε) (t0 + ε) ×ˢ Metric.sphere (0 : E3) 1) :=
      hu_cd.continuousOn.comp
        (continuousOn_const.add (continuousOn_fst.smul continuousOn_snd)) hK_sub
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_sphere (0 : E3) 1)).exists_bound_of_continuousOn hcomp_cont
    have hc_icc : ContinuousOn S (Set.Icc (t0 - ε) (t0 + ε)) := by
      refine continuousOn_of_dominated (bound := fun _ => M)
        (fun t ht => by
          have hc : Continuous (fun uS : Metric.sphere (0 : E3) 1 => x + t • uS.val) :=
            continuous_const.add (continuous_subtypeVal.const_smul t)
          exact (hu_cd.continuousOn.comp_continuous hc fun uS => hK_sub (t, uS.val) ⟨ht, uS.property⟩).aestronglyMeasurable)
        (fun t ht => ae_of_all _ fun uS => hM (t, uS.val) ⟨ht, uS.property⟩)
        (integrable_const M)
        (ae_of_all _ fun uS => hu_cd.continuousOn.comp
          (continuousOn_const.add (continuousOn_id.smul continuousOn_const))
          fun t ht => hK_sub (t, uS.val) ⟨ht, uS.property⟩)
    exact (hc_icc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).continuousWithinAt
  have hF_eq : ∀ s ∈ Set.Ioo (0 : ℝ) δ,
      ∫ y in sphBall s, u (x + y) = ∫ t in (0 : ℝ)..s, t ^ 2 * S t := fun s hs => by
    have hs_pos : 0 < s := hs.1
    have hball_eq : sphBall s = Metric.ball (0 : E3) s := by ext y; simp [sphBall]
    have hball_meas : MeasurableSet (sphBall s) := (isOpen_lt continuous_norm continuous_const).measurableSet
    have hcb_sub : Metric.closedBall (0 : E3) s ⊆ {y : E3 | x + y ∈ cylBore R_in} := fun y hy => by
      have h1 : cylRho (x + y) ≤ cylRho x + cylRho y := cylRho_add_le _ _
      have h2 : cylRho y ≤ ‖y‖ := cylRho_le_norm _
      have h3 : ‖y‖ ≤ s := mem_closedBall_zero_iff.mp hy
      change cylRho (x + y) < R_in; dsimp only [δ] at hs; linarith [hs.2]
    have hcont_cb : ContinuousOn (fun y : E3 => u (x + y)) (Metric.closedBall 0 s) :=
      hu_cd.continuousOn.comp (continuous_const.add continuous_id).continuousOn hcb_sub
    have hint : Integrable ((sphBall s).indicator fun y : E3 => u (x + y)) volume := by
      rw [integrable_indicator_iff hball_meas, hball_eq]
      exact (hcont_cb.integrableOn_compact (isCompact_closedBall (0 : E3) s)).mono_set Metric.ball_subset_closedBall
    rw [← integral_indicator hball_meas, integral_eq_integral_toSphere hint]
    have hslice : ∀ t ∈ Set.Ioi (0 : ℝ),
        t ^ 2 * ∫ uS : Metric.sphere (0 : E3) 1, (sphBall s).indicator (fun y => u (x + y)) (t • uS.val) ∂μS =
          (Set.Iio s).indicator (fun τ => τ ^ 2 * S τ) t := fun t ht => by
      have ht_pos : 0 < t := ht
      have hnorm : ∀ uS : Metric.sphere (0 : E3) 1, ‖t • uS.val‖ = t := fun uS => by
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le, mem_sphere_zero_iff_norm.mp uS.property, mul_one]
      by_cases hlt : t < s
      · rw [Set.indicator_of_mem (s := Set.Iio s) hlt]
        have hcongr : ∀ uS : Metric.sphere (0 : E3) 1,
            (sphBall s).indicator (fun y => u (x + y)) (t • uS.val) = u (x + t • uS.val) := fun uS =>
          Set.indicator_of_mem (by change ‖t • uS.val‖ < s; rw [hnorm uS]; exact hlt) _
        simp_rw [hcongr]; rfl
      · rw [Set.indicator_of_notMem (s := Set.Iio s) hlt]
        have hcongr : ∀ uS : Metric.sphere (0 : E3) 1,
            (sphBall s).indicator (fun y => u (x + y)) (t • uS.val) = 0 := fun uS =>
          Set.indicator_of_notMem (by change ¬ ‖t • uS.val‖ < s; rw [hnorm uS]; exact hlt) _
        simp_rw [hcongr, integral_zero, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hslice,
      setIntegral_indicator measurableSet_Iio,
      show Set.Ioi (0 : ℝ) ∩ Set.Iio s = Set.Ioo 0 s from rfl,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hs_pos.le]
  -- Differentiate `s ↦ ∫_{0..s} t² S t dt = (4π/3) s³ u x` at `s = r`!
  let G : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..s, t ^ 2 * S t
  have hG_eq : G =ᶠ[𝓝 r] fun s => (4 / 3 : ℝ) * Real.pi * s ^ 3 * u x := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hr, hδ⟩] with s hs
    dsimp only [G]; rw [← hF_eq s hs, hball_mv s hs]
  have hG_d1 : HasDerivAt G (4 * Real.pi * r ^ 2 * u x) r := by
    have hd : HasDerivAt (fun s : ℝ => (4 / 3 : ℝ) * Real.pi * s ^ 3 * u x)
        (4 * Real.pi * r ^ 2 * u x) r := by
      convert (((hasDerivAt_pow 3 r).const_mul ((4 / 3 : ℝ) * Real.pi)).mul_const (u x)) using 1; ring
    exact hd.congr_of_eventuallyEq hG_eq
  have hG_d2 : HasDerivAt G (r ^ 2 * S r) r := by
    have hcont_r : ContinuousAt (fun t : ℝ => t ^ 2 * S t) r :=
      (continuous_pow 2).continuousAt.mul ((hS_cont.continuousAt (isOpen_Ioo.mem_nhds ⟨hr, hδ⟩)))
    have hint_loc : ∀ᶠ s in 𝓝 r, IntervalIntegrable (fun t : ℝ => t ^ 2 * S t) volume 0 s := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hr, hδ⟩] with s hs
      have hcb_sub : Metric.closedBall (0 : E3) s ⊆ {y : E3 | x + y ∈ cylBore R_in} := fun y hy => by
        have h1 : cylRho (x + y) ≤ cylRho x + cylRho y := cylRho_add_le _ _
        have h2 : cylRho y ≤ ‖y‖ := cylRho_le_norm _
        have h3 : ‖y‖ ≤ s := mem_closedBall_zero_iff.mp hy
        change cylRho (x + y) < R_in; dsimp only [δ] at hs; linarith [hs.2]
      have hcont_cb : ContinuousOn (fun y : E3 => u (x + y)) (Metric.closedBall 0 s) :=
        hu_cd.continuousOn.comp (continuous_const.add continuous_id).continuousOn hcb_sub
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E3) s).exists_bound_of_continuousOn hcont_cb
      have hS_fin : IsFiniteMeasure μS := by
        refine ⟨?_⟩; rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin]
        exact ENNReal.mul_lt_top (by simp) measure_ball_lt_top
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1.le]
      have hmeas : AEStronglyMeasurable (fun t : ℝ => t ^ 2 * S t) (volume.restrict (Set.Ioo 0 s)) :=
        ((continuousOn_pow 2).mul (hS_cont.mono (show Set.Ioo 0 s ⊆ Set.Ioo 0 δ from fun t ht => ⟨ht.1, lt_trans ht.2 hs.2⟩))).aestronglyMeasurable
          measurableSet_Ioo
      refine (integrableOn_const (C := s ^ 2 * (4 * Real.pi * M)) (hs := measure_Ioo_lt_top.ne)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg t)]
      have hSn : |S t| ≤ 4 * Real.pi * M := by
        have h1 := norm_integral_le_of_norm_le_const (μ := μS) (C := M)
          (f := fun uS : Metric.sphere (0 : E3) 1 => u (x + t • uS.val))
          (ae_of_all _ fun uS => hM (t • uS.val) (by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ht.1.le,
              mem_sphere_zero_iff_norm.mp uS.property, mul_one]; exact ht.2.le))
        rw [Real.norm_eq_abs, toSphere_real_univ_E3] at h1; linarith
      have ht2 : t ^ 2 ≤ s ^ 2 := by nlinarith [ht.1, ht.2]
      have hMnn : 0 ≤ M := by
        have h0 := hM 0 (Metric.mem_closedBall_self hs.1.le)
        exact le_trans (norm_nonneg _) h0
      exact mul_le_mul ht2 hSn (abs_nonneg _) (by positivity)
    exact intervalIntegral.integral_hasDerivAt_right (hint_loc.self_of_nhds)
      ⟨Set.Ioo 0 δ, isOpen_Ioo.mem_nhds ⟨hr, hδ⟩, ((continuousOn_pow 2).mul hS_cont).aestronglyMeasurable measurableSet_Ioo⟩
      hcont_r
  have heq := hG_d2.unique hG_d1
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  apply mul_left_cancel₀ hr2
  linarith

/-- Smooth normalized radial mollifier `φ : E3 → ℝ` supported inside `closedBall 0 rOut` (`rOut > 0`). -/
private lemma exists_radial_mollifier {rOut : ℝ} (hr : 0 < rOut) :
    ∃ φ : E3 → ℝ,
      ContDiff ℝ ∞ φ ∧
      (∀ y : E3, rOut ≤ ‖y‖ → φ y = 0) ∧
      (∀ y : E3, φ (-y) = φ y) ∧
      (∀ y z : E3, ‖y‖ = ‖z‖ → φ y = φ z) ∧
      (∫ y : E3, φ y = 1) ∧
      (∀ y : E3, 0 ≤ φ y) := by
  let b : ContDiffBump (0 : ℝ) := ⟨rOut / 2, rOut, by linarith, by linarith⟩
  let ψ : E3 → ℝ := fun y => b ‖y‖
  have hψ_cd : ContDiff ℝ ∞ ψ := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : ‖y‖ < rOut / 2
    · have hopen : IsOpen {z : E3 | ‖z‖ < rOut / 2} := isOpen_lt continuous_norm continuous_const
      have hev : ψ =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
        filter_upwards [hopen.mem_nhds hy] with z hz
        dsimp only [ψ]
        exact b.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg z)]
          exact hz.le)
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hy_ne : y ≠ 0 := by intro h0; subst h0; simp at hy; linarith
      have hnorm_cd : ContDiffAt ℝ ∞ (fun z : E3 => ‖z‖) y := by
        have hsq : ContDiffAt ℝ ∞ (fun z : E3 => inner ℝ z z) y := contDiffAt_id.inner ℝ contDiffAt_id
        have hpos : inner ℝ y y ≠ 0 := by rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hy_ne)
        have hrt := hsq.sqrt hpos
        refine hrt.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
        dsimp only; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg z)]
      exact b.contDiff.contDiffAt.comp y hnorm_cd
  have hψ_supp : ∀ y : E3, rOut ≤ ‖y‖ → ψ y = 0 := fun y hy => by
    dsimp only [ψ]
    exact b.zero_of_le_dist (by rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg y)]; exact hy)
  have hψ_cs : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) rOut) fun y hy => by
      by_contra hnot; rw [mem_closedBall_zero_iff, not_le] at hnot
      exact hy (hψ_supp y hnot.le)
  have hψ_int : Integrable ψ volume := hψ_cd.continuous.integrable_of_hasCompactSupport hψ_cs
  have hI_pos : 0 < ∫ y : E3, ψ y := by
    have hball_eq : sphBall (rOut / 2) = Metric.ball (0 : E3) (rOut / 2) := by ext y; simp [sphBall]
    have hball_meas : MeasurableSet (sphBall (rOut / 2)) :=
      (isOpen_lt continuous_norm continuous_const).measurableSet
    have hball_fin : volume (sphBall (rOut / 2)) < ⊤ := by rw [hball_eq]; exact measure_ball_lt_top
    have h1 : ∫ y in sphBall (rOut / 2), (1 : ℝ) ≤ ∫ y in sphBall (rOut / 2), ψ y := by
      refine setIntegral_mono_on (integrableOn_const (hs := hball_fin.ne))
        hψ_int.integrableOn hball_meas fun y hy => ?_
      have hb1 : ψ y = 1 := b.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg y)]
        exact (show ‖y‖ < rOut / 2 from hy).le)
      rw [hb1]
    have h2 : ∫ y in sphBall (rOut / 2), ψ y ≤ ∫ y : E3, ψ y :=
      setIntegral_le_integral hψ_int (ae_of_all _ fun y => b.nonneg)
    have hvol : 0 < ∫ _y in sphBall (rOut / 2), (1 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, mul_one, volume_real_sphBall (by linarith)]; positivity
    linarith
  let c₀ := (∫ y : E3, ψ y)⁻¹
  refine ⟨fun y => c₀ * ψ y, contDiff_const.mul hψ_cd,
    fun y hy => by dsimp only; rw [hψ_supp y hy, mul_zero],
    fun y => by simp [ψ],
    fun y z h => by simp [ψ, h],
    by rw [integral_const_mul, inv_mul_cancel₀ hI_pos.ne'],
    fun y => mul_nonneg (inv_nonneg.mpr hI_pos.le) b.nonneg⟩

/-- Convolution representation of a `C²` harmonic function `u` on `cylBore R_in`:
for any `0 < R' < R_in`, letting `δ = (R_in - R') / 2`, there exists a smooth radial mollifier
`φ ∈ C^∞_c(closedBall 0 (δ/2))` such that for EVERY `x ∈ cylBore (R' + δ / 2)`:
`u x = ∫ y : E3, (cylBore R_in).indicator u y * φ (x - y)`. -/
lemma harmonic_mollifier_repr {R_in R' : ℝ} (_hR' : 0 < R') (hRlt : R' < R_in)
    {u : E3 → ℝ} (hu_cd : ContDiffOn ℝ 2 u (cylBore R_in))
    (hu_harm : ∀ x ∈ cylBore R_in, lap3 u x = 0) :
    let δ := (R_in - R') / 2
    ∃ φ : E3 → ℝ,
      ContDiff ℝ ∞ φ ∧
      (∀ y : E3, δ / 2 ≤ ‖y‖ → φ y = 0) ∧
      (∀ x ∈ cylBore (R' + δ / 2), u x = ∫ y : E3, (cylBore R_in).indicator u y * φ (x - y)) := by
  dsimp only
  let δ := (R_in - R') / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨φ, hφ_cd, hφ_supp, hφ_even, hφ_rad, hφ_int1, hφ_nn⟩ := exists_radial_mollifier (rOut := δ / 2) (by linarith)
  refine ⟨φ, hφ_cd, hφ_supp, fun x hx => ?_⟩
  have hx_lt : cylRho x < R' + δ / 2 := hx
  -- Translate `y ↦ x + y` and use `φ (-y) = φ y`
  have htrans : ∫ y : E3, (cylBore R_in).indicator u y * φ (x - y) =
      ∫ y : E3, (cylBore R_in).indicator u (x + y) * φ y := by
    rw [← integral_add_left_eq_self (fun y => (cylBore R_in).indicator u y * φ (x - y)) x]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    have hsub : x - (x + y) = -y := by abel
    rw [hsub, hφ_even]
  rw [htrans]
  have hcb_sub : ∀ y ∈ Metric.closedBall (0 : E3) (δ / 2), x + y ∈ cylBore R_in := fun y hy => by
    have h1 := cylRho_add_le x y
    have h2 := cylRho_le_norm y
    have h3 : ‖y‖ ≤ δ / 2 := mem_closedBall_zero_iff.mp hy
    change cylRho (x + y) < R_in; dsimp only [δ] at *; linarith
  have hg_int : Integrable (fun y : E3 => (cylBore R_in).indicator u (x + y) * φ y) volume := by
    have hcb_meas : MeasurableSet (Metric.closedBall (0 : E3) (δ / 2)) := Metric.isClosed_closedBall.measurableSet
    have hcont : ContinuousOn (fun y : E3 => u (x + y) * φ y) (Metric.closedBall 0 (δ / 2)) :=
      (hu_cd.continuousOn.comp (continuous_const.add continuous_id).continuousOn hcb_sub).mul
        hφ_cd.continuous.continuousOn
    have h1 : Integrable ((Metric.closedBall (0 : E3) (δ / 2)).indicator fun y => u (x + y) * φ y) volume :=
      (hcont.integrableOn_compact (isCompact_closedBall (0 : E3) (δ / 2))).integrable_indicator hcb_meas
    refine h1.congr (ae_of_all _ fun y => ?_)
    dsimp only
    by_cases hy : y ∈ Metric.closedBall (0 : E3) (δ / 2)
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hcb_sub y hy)]
    · rw [Set.indicator_of_notMem hy]
      have hgt : δ / 2 < ‖y‖ := by simpa [mem_closedBall_zero_iff] using hy
      rw [hφ_supp y hgt.le, mul_zero]
  have hφ_int : Integrable φ volume :=
    hφ_cd.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (δ / 2)) fun y hy => by
        by_contra hnot; rw [mem_closedBall_zero_iff, not_le] at hnot; exact hy (hφ_supp y hnot.le))
  rw [integral_eq_integral_toSphere hg_int]
  have hφ_pol := integral_eq_integral_toSphere hφ_int
  rw [hφ_int1] at hφ_pol
  let e0 : E3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hslice : ∀ r ∈ Set.Ioi (0 : ℝ),
      r ^ 2 * ∫ uS : Metric.sphere (0 : E3) 1, (cylBore R_in).indicator u (x + r • uS.val) * φ (r • uS.val)
        ∂(volume : Measure E3).toSphere =
      u x * (r ^ 2 * ∫ uS : Metric.sphere (0 : E3) 1, φ (r • uS.val) ∂(volume : Measure E3).toSphere) := fun r hr => by
    have hr_pos : 0 < r := hr
    have hnorm : ∀ uS : Metric.sphere (0 : E3) 1, ‖r • uS.val‖ = r := fun uS => by
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le, mem_sphere_zero_iff_norm.mp uS.property, mul_one]
    have hφ_const : ∀ uS : Metric.sphere (0 : E3) 1, φ (r • uS.val) = φ (r • e0) := fun uS =>
      hφ_rad _ _ (by rw [hnorm uS, norm_smul, Real.norm_of_nonneg hr_pos.le, he0, mul_one])
    by_cases hlt : r < δ / 2
    · have hmem : ∀ uS : Metric.sphere (0 : E3) 1, x + r • uS.val ∈ cylBore R_in := fun uS =>
        hcb_sub (r • uS.val) (by rw [mem_closedBall_zero_iff, hnorm uS]; exact hlt.le)
      have hL : ∫ uS : Metric.sphere (0 : E3) 1, (cylBore R_in).indicator u (x + r • uS.val) * φ (r • uS.val)
          ∂(volume : Measure E3).toSphere = φ (r • e0) * (4 * Real.pi * u x) := by
        have hcongr : ∀ uS : Metric.sphere (0 : E3) 1,
            (cylBore R_in).indicator u (x + r • uS.val) * φ (r • uS.val) =
              φ (r • e0) * u (x + r • uS.val) := fun uS => by
          rw [Set.indicator_of_mem (hmem uS), hφ_const uS, mul_comm]
        simp_rw [hcongr, integral_const_mul]
        rw [meanValue_sphere_of_harmonic_at hu_cd hu_harm hr_pos (by dsimp only [δ] at *; linarith)]
      have hR : ∫ uS : Metric.sphere (0 : E3) 1, φ (r • uS.val) ∂(volume : Measure E3).toSphere =
          4 * Real.pi * φ (r • e0) := by
        simp_rw [hφ_const, integral_const, toSphere_real_univ_E3, smul_eq_mul]
      rw [hL, hR]; ring
    · have hge : δ / 2 ≤ r := le_of_not_gt hlt
      have h0 : ∀ uS : Metric.sphere (0 : E3) 1, φ (r • uS.val) = 0 := fun uS =>
        hφ_supp _ (by rw [hnorm uS]; exact hge)
      simp_rw [h0, mul_zero, integral_zero, mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hslice, integral_const_mul, ← hφ_pol, mul_one]

/-- Uniform `L^∞`, uniform `L²(ℝ_z)`, and `|z| → ∞` vanishing bounds for any convolution
`T ψ x = ∫ y, (cylBore R_in).indicator u y * ψ (x - y)` where `u ∈ L²(cylBore R_in)` and
`ψ ∈ C^∞_c(closedBall 0 r0)`. -/
lemma conv_cyl_bounds {R_in R' r0 : ℝ} (_hR' : 0 < R') (hr0 : 0 < r0) (_hsum : R' + r0 < R_in)
    {u : E3 → ℝ} (hu_L2 : MemLp u 2 (volume.restrict (cylBore R_in)))
    {ψ : E3 → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_supp : ∀ y : E3, r0 ≤ ‖y‖ → ψ y = 0) :
    let T : E3 → ℝ := fun x => ∫ y : E3, (cylBore R_in).indicator u y * ψ (x - y)
    let Cψ := ∫ w : E3, ψ w ^ 2
    let E_u := ∫ y in cylBore R_in, u y ^ 2
    (∀ k : Fin 3, ∀ x : E3,
      HasDerivAt (fun t : ℝ => T (x + t • EuclideanSpace.single k 1))
        (∫ y : E3, (cylBore R_in).indicator u y * partialDeriv k ψ (x - y)) 0) ∧
    (∀ x : E3, T x ^ 2 ≤ Cψ * ∫ y in Metric.ball x r0, (cylBore R_in).indicator (fun w => u w ^ 2) y) ∧
    (∀ x : E3, |T x| ≤ Real.sqrt (Cψ * E_u)) ∧
    (∀ (x0 x1 : ℝ),
      Integrable (fun z : ℝ => T (WithLp.toLp 2 (fun i : Fin 3 => if i = 0 then x0 else if i = 1 then x1 else z)) ^ 2) volume ∧
      Tendsto (fun z : ℝ => T (WithLp.toLp 2 (fun i : Fin 3 => if i = 0 then x0 else if i = 1 then x1 else z)))
        atTop (𝓝 0) ∧
      Tendsto (fun z : ℝ => T (WithLp.toLp 2 (fun i : Fin 3 => if i = 0 then x0 else if i = 1 then x1 else z)))
        atBot (𝓝 0)) := by
  dsimp only
  let T : E3 → ℝ := fun x => ∫ y : E3, (cylBore R_in).indicator u y * ψ (x - y)
  let Cψ := ∫ w : E3, ψ w ^ 2
  let E_u := ∫ y in cylBore R_in, u y ^ 2
  have hcb_meas : MeasurableSet (cylBore R_in) := by
    have hc : Continuous cylRho :=
      Real.continuous_sqrt.comp (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.pow 2))
    exact (isOpen_lt hc continuous_const).measurableSet
  have hu2_int : Integrable ((cylBore R_in).indicator fun w : E3 => u w ^ 2) volume := by
    rw [integrable_indicator_iff hcb_meas]
    exact hu_L2.integrable_sq
  have hu_L2_all : MemLp ((cylBore R_in).indicator u) 2 volume := by
    have hmeas : AEStronglyMeasurable ((cylBore R_in).indicator u) volume :=
      (aestronglyMeasurable_indicator_iff hcb_meas).mpr hu_L2.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hmeas]
    refine hu2_int.congr (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ cylBore R_in <;> simp [hx]
  have hEu_nn : 0 ≤ E_u := integral_nonneg fun y => sq_nonneg (u y)
  have hψ_cs : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r0) fun y hy => by
      by_contra hnot; rw [mem_closedBall_zero_iff, not_le] at hnot; exact hy (hψ_supp y hnot.le)
  have hψ2_int : Integrable (fun w : E3 => ψ w ^ 2) volume := by
    have hsq : HasCompactSupport (fun w : E3 => ψ w ^ 2) := by
      have heq : (fun w : E3 => ψ w ^ 2) = fun w => ψ w * ψ w := funext fun w => sq (ψ w)
      rw [heq]; exact hψ_cs.mul_left
    exact (hψ_cd.continuous.pow 2).integrable_of_hasCompactSupport hsq
  have hCψ_nn : 0 ≤ Cψ := integral_nonneg fun w => sq_nonneg (ψ w)
  have hu_loc_int : ∀ x : E3, ∀ ρ : ℝ, IntegrableOn ((cylBore R_in).indicator u) (Metric.closedBall x ρ) volume := by
    intro x ρ
    have : IsFiniteMeasure (volume.restrict (Metric.closedBall x ρ)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    exact (hu_L2_all.restrict (Metric.closedBall x ρ)).integrable one_le_two
  -- Part 1: Differentiation under the integral sign in direction `e_k`
  have hderiv : ∀ k : Fin 3, ∀ x : E3,
      HasDerivAt (fun t : ℝ => T (x + t • EuclideanSpace.single k 1))
        (∫ y : E3, (cylBore R_in).indicator u y * partialDeriv k ψ (x - y)) 0 := by
    intro k x
    have hdk_cd : ContDiff ℝ ∞ (partialDeriv k ψ) :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).contDiff.comp
        (hψ_cd.fderiv_right (by simp))
    have hdk_cs : HasCompactSupport (partialDeriv k ψ) :=
      (hψ_cs.fderiv ℝ).comp_left (g := fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single k 1)) rfl
    obtain ⟨M1, hM1⟩ := hdk_cd.continuous.bounded_above_of_compact_support hdk_cs
    have hdk_supp : ∀ y : E3, r0 < ‖y‖ → partialDeriv k ψ y = 0 := fun y hy => by
      have hev : ψ =ᶠ[𝓝 y] Function.const E3 (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
        exact hψ_supp z hz.le
      unfold partialDeriv; rw [hev.fderiv_eq, fderiv_const]; simp
    let B := Metric.closedBall x (r0 + 1)
    have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
    have hbound_int : Integrable (fun y : E3 => B.indicator (fun y => |(cylBore R_in).indicator u y| * M1) y) volume := by
      rw [integrable_indicator_iff hB_meas]
      exact (hu_loc_int x (r0 + 1)).abs.mul_const M1
    have hF_meas : ∀ t : ℝ, AEStronglyMeasurable
        (fun y : E3 => (cylBore R_in).indicator u y * ψ (x + t • EuclideanSpace.single k 1 - y)) volume := fun t =>
      hu_L2_all.aestronglyMeasurable.mul
        (hψ_cd.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    have hF_int : Integrable (fun y : E3 => (cylBore R_in).indicator u y * ψ (x + (0 : ℝ) • EuclideanSpace.single k 1 - y)) volume := by
      obtain ⟨M0, hM0⟩ := hψ_cd.continuous.bounded_above_of_compact_support hψ_cs
      have hdom0 : Integrable ((Metric.closedBall x r0).indicator fun y => |(cylBore R_in).indicator u y| * M0) volume :=
        (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr ((hu_loc_int x r0).abs.mul_const M0)
      refine hdom0.mono' (hF_meas 0) (ae_of_all _ fun y => ?_)
      simp only [zero_smul, add_zero, Real.norm_eq_abs, abs_mul]
      by_cases hy : y ∈ Metric.closedBall x r0
      · rw [Set.indicator_of_mem hy]
        exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hM0 (x - y)) (abs_nonneg _)
      · rw [Set.indicator_of_notMem hy]
        have hgt : r0 < ‖x - y‖ := by
          rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hy; rwa [norm_sub_rev]
        rw [hψ_supp (x - y) hgt.le, abs_zero, mul_zero]
    have hF'_meas : AEStronglyMeasurable
        (fun y : E3 => (cylBore R_in).indicator u y * partialDeriv k ψ (x + (0 : ℝ) • EuclideanSpace.single k 1 - y)) volume :=
      hu_L2_all.aestronglyMeasurable.mul
        (hdk_cd.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    have hns : ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by simp
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball (0 : ℝ) 1)
      (Metric.ball_mem_nhds 0 zero_lt_one)
      (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas
      (ae_of_all _ fun y t ht => by
        rw [Real.norm_eq_abs, abs_mul]
        by_cases hyB : y ∈ B
        · rw [Set.indicator_of_mem hyB]
          have h1 : |partialDeriv k ψ (x + t • EuclideanSpace.single k 1 - y)| ≤ M1 := by
            simpa [Real.norm_eq_abs] using hM1 (x + t • EuclideanSpace.single k 1 - y)
          exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        · rw [Set.indicator_of_notMem hyB]
          have hlt1 : |t| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp ht
          have hgtB : r0 + 1 < ‖y - x‖ := by
            rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hyB; exact hyB
          have hgt : r0 < ‖x + t • EuclideanSpace.single k 1 - y‖ := by
            have htri := norm_add_le (y - (x + t • EuclideanSpace.single k 1)) (t • EuclideanSpace.single k 1)
            have heq : y - (x + t • EuclideanSpace.single k 1) + t • EuclideanSpace.single k 1 = y - x := by abel
            rw [heq, norm_sub_rev y (x + t • EuclideanSpace.single k 1), norm_smul, Real.norm_eq_abs, hns, mul_one] at htri
            linarith
          rw [hdk_supp _ hgt, abs_zero, mul_zero])
      hbound_int
      (ae_of_all _ fun y t _ => by
        have hlin : HasDerivAt (fun s : ℝ => x + s • EuclideanSpace.single k 1 - y)
            (EuclideanSpace.single k 1) t := by
          have h1 := ((hasDerivAt_id' t).smul_const (EuclideanSpace.single k (1 : ℝ))).const_add x
          simpa using h1.sub_const y
        have hcomp := (hψ_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hlin
        exact hcomp.const_mul ((cylBore R_in).indicator u y))
    simpa [T] using hres.2
  -- Part 2: Pointwise Cauchy–Schwarz bound on `B(x, r0)`
  have hcs_pt : ∀ x : E3,
      T x ^ 2 ≤ Cψ * ∫ y in Metric.ball x r0, (cylBore R_in).indicator (fun w => u w ^ 2) y := by
    intro x
    have hball_m : MeasurableSet (Metric.ball x r0) := Metric.isOpen_ball.measurableSet
    have hψ_shift_int : Integrable (fun y : E3 => ψ (x - y) ^ 2) volume := by
      have h1 : Integrable (fun y : E3 => ψ (-(y - x)) ^ 2) volume := by
        have hneg : Integrable (fun y : E3 => ψ (-y) ^ 2) volume := hψ2_int.comp_neg
        exact hneg.comp_sub_right x
      exact h1.congr (ae_of_all _ fun y => by dsimp only; rw [neg_sub])
    have hψ_shift_eq : ∫ y : E3, ψ (x - y) ^ 2 = Cψ := by
      have h1 : ∫ y : E3, ψ (x - y) ^ 2 = ∫ y : E3, ψ (-(y - x)) ^ 2 :=
        integral_congr_ae (ae_of_all _ fun y => by dsimp only; rw [neg_sub])
      rw [h1, integral_sub_right_eq_self (fun y => ψ (-y) ^ 2) x, integral_neg_eq_self (fun y => ψ y ^ 2)]
    have hT_ball : T x = ∫ y in Metric.ball x r0, (cylBore R_in).indicator u y * ψ (x - y) := by
      rw [← integral_indicator hball_m]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      by_cases hy : y ∈ Metric.ball x r0
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy]
        have hge : r0 ≤ ‖x - y‖ := by rw [Metric.mem_ball, dist_eq_norm, not_lt] at hy; rwa [norm_sub_rev]
        rw [hψ_supp (x - y) hge, mul_zero]
    -- Quadratic discriminant CS on `Metric.ball x r0`: `∀ t, 0 ≤ ∫ (t * u_ind - ψ(x - y))²`
    let A := ∫ y in Metric.ball x r0, (cylBore R_in).indicator (fun w => u w ^ 2) y
    have hA_nn : 0 ≤ A := integral_nonneg fun y => by
      by_cases hy : y ∈ cylBore R_in <;> simp [hy, sq_nonneg]
    have hprod_int : IntegrableOn (fun y : E3 => (cylBore R_in).indicator u y * ψ (x - y)) (Metric.ball x r0) volume := by
      obtain ⟨M0, hM0⟩ := hψ_cd.continuous.bounded_above_of_compact_support hψ_cs
      have hsub : Metric.ball x r0 ⊆ Metric.closedBall x r0 := Metric.ball_subset_closedBall
      refine ((hu_loc_int x r0).mono_set hsub).abs.mul_const M0 |>.mono'
        (hu_L2_all.aestronglyMeasurable.mul
          (hψ_cd.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).restrict
        (ae_of_all _ fun y => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hM0 (x - y)) (abs_nonneg _))
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * T x + Cψ := by
      intro t
      have hψ_le : ∫ y in Metric.ball x r0, ψ (x - y) ^ 2 ≤ Cψ := by
        rw [← hψ_shift_eq]
        exact setIntegral_le_integral hψ_shift_int (ae_of_all _ fun y => sq_nonneg _)
      have hint_sq : 0 ≤ ∫ y in Metric.ball x r0, (t * (cylBore R_in).indicator u y - ψ (x - y)) ^ 2 :=
        integral_nonneg fun y => sq_nonneg _
      have hexp : ∀ y : E3, (t * (cylBore R_in).indicator u y - ψ (x - y)) ^ 2 =
          (t ^ 2 * (cylBore R_in).indicator (fun w => u w ^ 2) y -
            2 * t * ((cylBore R_in).indicator u y * ψ (x - y))) + ψ (x - y) ^ 2 := fun y => by
        by_cases hy : y ∈ cylBore R_in
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]; ring
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]; ring
      have h1 : IntegrableOn (fun y => t ^ 2 * (cylBore R_in).indicator (fun w => u w ^ 2) y) (Metric.ball x r0) volume :=
        hu2_int.integrableOn.const_mul (t ^ 2)
      have h2 : IntegrableOn (fun y => 2 * t * ((cylBore R_in).indicator u y * ψ (x - y))) (Metric.ball x r0) volume :=
        hprod_int.const_mul (2 * t)
      have h12 : IntegrableOn (fun y => t ^ 2 * (cylBore R_in).indicator (fun w => u w ^ 2) y -
          2 * t * ((cylBore R_in).indicator u y * ψ (x - y))) (Metric.ball x r0) volume := h1.sub h2
      have hsplit : ∫ y in Metric.ball x r0, (t * (cylBore R_in).indicator u y - ψ (x - y)) ^ 2 =
          t ^ 2 * A - 2 * t * T x + ∫ y in Metric.ball x r0, ψ (x - y) ^ 2 := by
        rw [integral_congr_ae (ae_of_all _ hexp), integral_add h12 hψ_shift_int.integrableOn,
          integral_sub h1 h2, integral_const_mul, integral_const_mul, ← hT_ball]
      linarith
    change T x ^ 2 ≤ Cψ * A
    by_cases hA0 : A = 0
    · have hT0 : T x = 0 := by
        by_contra hne
        have hq := hquad ((Cψ + 1) / (2 * T x))
        rw [hA0, mul_zero, zero_sub] at hq
        have hs : 2 * ((Cψ + 1) / (2 * T x)) * T x = Cψ + 1 := by field_simp [hne]
        linarith
      rw [hT0, hA0]; norm_num
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have hq := hquad (T x / A)
      have hs : (T x / A) ^ 2 * A - 2 * (T x / A) * T x + Cψ = (Cψ * A - T x ^ 2) / A := by
        field_simp [hA_pos.ne']; ring
      rw [hs, div_nonneg_iff] at hq
      rcases hq with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  -- Part 3: Uniform `L^∞` bound
  have hLinf : ∀ x : E3, |T x| ≤ Real.sqrt (Cψ * E_u) := fun x => by
    have h1 := hcs_pt x
    have h2 : ∫ y in Metric.ball x r0, (cylBore R_in).indicator (fun w => u w ^ 2) y ≤ E_u := by
      have hle := setIntegral_le_integral (s := Metric.ball x r0) hu2_int (ae_of_all _ fun y => by
        by_cases hy : y ∈ cylBore R_in <;> simp [hy, sq_nonneg])
      exact hle.trans_eq (integral_indicator hcb_meas)
    have hsq : |T x| ^ 2 ≤ Real.sqrt (Cψ * E_u) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt (mul_nonneg hCψ_nn hEu_nn)]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hCψ_nn)
    exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
  -- Part 4: Uniform `L²(ℝ_z)` integrability and `|z| → ∞` vanishing
  refine ⟨hderiv, hcs_pt, hLinf, fun x0 x1 => ?_⟩
  let pt : ℝ → E3 := fun z => WithLp.toLp 2 (fun i : Fin 3 => if i = 0 then x0 else if i = 1 then x1 else z)
  have hpt_cont : Continuous pt :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i
      · exact continuous_const
      · exact continuous_const
      · exact continuous_id)
  have hT_cont : Continuous (fun z : ℝ => T (pt z)) := by
    refine continuous_iff_continuousAt.mpr fun z0 => ?_
    obtain ⟨M0, hM0⟩ := hψ_cd.continuous.bounded_above_of_compact_support hψ_cs
    let B := Metric.closedBall (pt z0) (r0 + 1)
    have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
    have hdom_int : Integrable (fun y : E3 => B.indicator (fun y => |(cylBore R_in).indicator u y| * M0) y) volume := by
      rw [integrable_indicator_iff hB_meas]
      exact (hu_loc_int (pt z0) (r0 + 1)).abs.mul_const M0
    have hcont_on : ContinuousOn (fun z : ℝ => T (pt z)) (Metric.ball z0 1) := by
      refine continuousOn_of_dominated (bound := fun y => B.indicator (fun y => |(cylBore R_in).indicator u y| * M0) y)
        (fun z _ => hu_L2_all.aestronglyMeasurable.mul
          (hψ_cd.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (fun z hz => ae_of_all _ fun y => by
          rw [Real.norm_eq_abs, abs_mul]
          by_cases hyB : y ∈ B
          · rw [Set.indicator_of_mem hyB]
            exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hM0 _) (abs_nonneg _)
          · rw [Set.indicator_of_notMem hyB]
            have hz1 : ‖pt z - pt z0‖ < 1 := by
              have hsq : ‖pt z - pt z0‖ ^ 2 = (z - z0) ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq]; simp [pt, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
              have hlt : |z - z0| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hz
              have h1 : ‖pt z - pt z0‖ ^ 2 < 1 ^ 2 := by rw [hsq, ← sq_abs (z - z0)]; nlinarith [abs_nonneg (z - z0)]
              nlinarith [norm_nonneg (pt z - pt z0)]
            have hgtB : r0 + 1 < ‖y - pt z0‖ := by
              rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hyB; exact hyB
            have hgt : r0 < ‖pt z - y‖ := by
              have htri := norm_add_le (y - pt z) (pt z - pt z0)
              have heq : y - pt z + (pt z - pt z0) = y - pt z0 := by abel
              rw [heq, norm_sub_rev y (pt z)] at htri
              linarith
            rw [hψ_supp (pt z - y) hgt.le, abs_zero, mul_zero])
        hdom_int
        (ae_of_all _ fun y => continuousOn_const.mul
          (hψ_cd.continuous.comp (hpt_cont.sub continuous_const)).continuousOn)
    exact hcont_on.continuousAt (Metric.ball_mem_nhds z0 zero_lt_one)
  -- For `L²(ℝ_z)` bound, use Tonelli on `∫ z, ∫ y, 1_{|y 2 - z| < r0} * (cylBore R_in).indicator u² y`!
  have hpt_bd_slab : ∀ z : ℝ,
      T (pt z) ^ 2 ≤ Cψ * ∫ y : E3, (Set.Ioo (z - r0) (z + r0)).indicator (fun _ => (1 : ℝ)) (y 2) *
        (cylBore R_in).indicator (fun w => u w ^ 2) y := fun z => by
    have hslab : ∀ y ∈ Metric.ball (pt z) r0, y 2 ∈ Set.Ioo (z - r0) (z + r0) := fun y hy => by
      have hlt : ‖y - pt z‖ < r0 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have hcoord : |y 2 - z| ≤ ‖y - pt z‖ := by
        have hsq : |y 2 - z| ^ 2 ≤ ‖y - pt z‖ ^ 2 := by
          rw [sq_abs, EuclideanSpace.norm_sq_eq]; simp [pt, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
          nlinarith [sq_nonneg (y 0 - x0), sq_nonneg (y 1 - x1)]
        exact le_of_sq_le_sq hsq (norm_nonneg _)
      have habs : |y 2 - z| < r0 := lt_of_le_of_lt hcoord hlt
      rw [abs_sub_lt_iff] at habs
      exact ⟨by linarith [habs.2], by linarith [habs.1]⟩
    have hball_le_slab : ∫ y in Metric.ball (pt z) r0, (cylBore R_in).indicator (fun w => u w ^ 2) y ≤
        ∫ y : E3, (Set.Ioo (z - r0) (z + r0)).indicator (fun _ => (1 : ℝ)) (y 2) *
          (cylBore R_in).indicator (fun w => u w ^ 2) y := by
      rw [← integral_indicator Metric.isOpen_ball.measurableSet]
      have hint_slab : Integrable (fun y : E3 =>
          (Set.Ioo (z - r0) (z + r0)).indicator (fun _ => (1 : ℝ)) (y 2) *
            (cylBore R_in).indicator (fun w => u w ^ 2) y) volume := by
        refine hu2_int.mono'
          (((measurable_const.indicator measurableSet_Ioo).comp
            (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.measurable).aestronglyMeasurable.mul
            hu2_int.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
        have hu2_nn : 0 ≤ (cylBore R_in).indicator (fun w => u w ^ 2) y := by
          by_cases h : y ∈ cylBore R_in <;> simp [h, sq_nonneg]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hu2_nn]
        have hind_le : |(Set.Ioo (z - r0) (z + r0)).indicator (fun _ => (1 : ℝ)) (y 2)| ≤ 1 := by
          by_cases h : y 2 ∈ Set.Ioo (z - r0) (z + r0) <;> simp [h]
        exact (mul_le_mul_of_nonneg_right hind_le hu2_nn).trans (by rw [one_mul])
      refine integral_mono (hu2_int.indicator Metric.isOpen_ball.measurableSet) hint_slab fun y => ?_
      have hu2_nn : 0 ≤ (cylBore R_in).indicator (fun w => u w ^ 2) y := by
        by_cases h : y ∈ cylBore R_in <;> simp [h, sq_nonneg]
      by_cases hy : y ∈ Metric.ball (pt z) r0
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hslab y hy), one_mul]
      · rw [Set.indicator_of_notMem hy]
        refine mul_nonneg ?_ hu2_nn
        by_cases h : y 2 ∈ Set.Ioo (z - r0) (z + r0) <;> simp [h]
    exact (hcs_pt (pt z)).trans (mul_le_mul_of_nonneg_left hball_le_slab hCψ_nn)
  refine ⟨?_, ?_, ?_⟩
  · -- `Integrable (fun z => T (pt z) ^ 2) volume` by Tonelli on the slab bound!
    have hslab_int : Integrable (fun z : ℝ =>
        ∫ y : E3, (Set.Ioo (z - r0) (z + r0)).indicator (fun _ => (1 : ℝ)) (y 2) *
          (cylBore R_in).indicator (fun w => u w ^ 2) y) volume := by
      let F : ℝ × E3 → ℝ := fun p =>
        (Set.Ioo (p.1 - r0) (p.1 + r0)).indicator (fun _ => (1 : ℝ)) (p.2 2) *
          (cylBore R_in).indicator (fun w => u w ^ 2) p.2
      have hset_m : MeasurableSet {p : ℝ × E3 | p.1 - r0 < p.2 2 ∧ p.2 2 < p.1 + r0} :=
        (isOpen_lt (continuous_fst.sub continuous_const)
          ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_snd)).measurableSet.inter
          (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_snd)
            (continuous_fst.add continuous_const)).measurableSet
      have hF_meas : AEStronglyMeasurable F (volume.prod volume) := by
        have h1 : F = fun p : ℝ × E3 =>
            ({q : ℝ × E3 | q.1 - r0 < q.2 2 ∧ q.2 2 < q.1 + r0}.indicator (fun _ => (1 : ℝ)) p) *
              (cylBore R_in).indicator (fun w => u w ^ 2) p.2 := by
          ext ⟨z, y⟩; dsimp only [F]
          by_cases h : z - r0 < y 2 ∧ y 2 < z + r0
          · rw [Set.indicator_of_mem (s := Set.Ioo (z - r0) (z + r0)) h,
              Set.indicator_of_mem (s := {q : ℝ × E3 | q.1 - r0 < q.2 2 ∧ q.2 2 < q.1 + r0}) h]
          · rw [Set.indicator_of_notMem (s := Set.Ioo (z - r0) (z + r0)) h,
              Set.indicator_of_notMem (s := {q : ℝ × E3 | q.1 - r0 < q.2 2 ∧ q.2 2 < q.1 + r0}) h]
        rw [h1]
        exact (measurable_const.indicator hset_m).aestronglyMeasurable.mul
          hu2_int.aestronglyMeasurable.comp_snd
      have hF_int : Integrable F (volume.prod volume) := by
        rw [integrable_prod_iff' hF_meas]
        refine ⟨ae_of_all _ fun y => ?_, ?_⟩
        · have heq : (fun z : ℝ => F (z, y)) =
              (Set.Ioo (y 2 - r0) (y 2 + r0)).indicator (fun _ => (cylBore R_in).indicator (fun w => u w ^ 2) y) := by
            ext z; dsimp only [F]
            by_cases h : z ∈ Set.Ioo (y 2 - r0) (y 2 + r0)
            · rw [Set.indicator_of_mem h,
                Set.indicator_of_mem (s := Set.Ioo (z - r0) (z + r0)) ⟨by linarith [h.2], by linarith [h.1]⟩, one_mul]
            · rw [Set.indicator_of_notMem h,
                Set.indicator_of_notMem (s := Set.Ioo (z - r0) (z + r0)) (fun hm => h ⟨by linarith [hm.2], by linarith [hm.1]⟩), zero_mul]
          rw [heq, integrable_indicator_iff measurableSet_Ioo]
          exact integrableOn_const (hs := measure_Ioo_lt_top.ne)
        · have heq : (fun y : E3 => ∫ z : ℝ, ‖F (z, y)‖) =
              fun y => (2 * r0) * (cylBore R_in).indicator (fun w => u w ^ 2) y := by
            ext y
            have hnn : 0 ≤ (cylBore R_in).indicator (fun w => u w ^ 2) y := by
              by_cases h : y ∈ cylBore R_in <;> simp [h, sq_nonneg]
            have hcongr : (fun z : ℝ => ‖F (z, y)‖) =
                (Set.Ioo (y 2 - r0) (y 2 + r0)).indicator (fun _ => (cylBore R_in).indicator (fun w => u w ^ 2) y) := by
              ext z; dsimp only [F]
              by_cases h : z ∈ Set.Ioo (y 2 - r0) (y 2 + r0)
              · rw [Set.indicator_of_mem h,
                  Set.indicator_of_mem (s := Set.Ioo (z - r0) (z + r0)) ⟨by linarith [h.2], by linarith [h.1]⟩,
                  one_mul, Real.norm_of_nonneg hnn]
              · rw [Set.indicator_of_notMem h,
                  Set.indicator_of_notMem (s := Set.Ioo (z - r0) (z + r0)) (fun hm => h ⟨by linarith [hm.2], by linarith [hm.1]⟩),
                  zero_mul, norm_zero]
            rw [hcongr, integral_indicator measurableSet_Ioo, setIntegral_const,
              Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
            ring
          rw [heq]; exact hu2_int.const_mul (2 * r0)
      exact hF_int.integral_prod_left
    exact (hslab_int.const_mul Cψ).mono' (hT_cont.pow 2).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_bd_slab z)
  · -- `Tendsto (fun z => T (pt z)) atTop (𝓝 0)` via DCT on the slab integral!
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq_tend : Tendsto (fun z : ℝ => T (pt z) ^ 2) atTop (𝓝 0) := by
      have hslab_tend : Tendsto (fun z : ℝ =>
          ∫ y : E3, (Set.Ioo (z - r0) (z + r0)).indicator (fun _ => (1 : ℝ)) (y 2) *
            (cylBore R_in).indicator (fun w => u w ^ 2) y) atTop (𝓝 0) := by
        rw [← integral_zero E3 ℝ]
        refine tendsto_integral_filter_of_dominated_convergence
          (bound := fun y => (cylBore R_in).indicator (fun w => u w ^ 2) y)
          (Eventually.of_forall fun z =>
            (((measurable_const.indicator measurableSet_Ioo).comp
              (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.measurable).aestronglyMeasurable.mul
              hu2_int.aestronglyMeasurable))
          (Eventually.of_forall fun z => ae_of_all _ fun y => by
            have hnn : 0 ≤ (cylBore R_in).indicator (fun w => u w ^ 2) y := by
              by_cases h : y ∈ cylBore R_in <;> simp [h, sq_nonneg]
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
            by_cases h : y 2 ∈ Set.Ioo (z - r0) (z + r0) <;> simp [h, hnn])
          hu2_int
          (ae_of_all _ fun y => tendsto_const_nhds.congr' (by
            filter_upwards [Filter.eventually_gt_atTop (y 2 + r0 + 1)] with z hz
            have hnot : y 2 ∉ Set.Ioo (z - r0) (z + r0) := fun hm => by linarith [hm.1]
            rw [Set.indicator_of_notMem hnot, zero_mul]))
      refine squeeze_zero (fun z => sq_nonneg _) hpt_bd_slab ?_
      simpa using hslab_tend.const_mul Cψ
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    simp only [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun z => by
      dsimp only [Function.comp_apply]
      rw [Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
  · -- `Tendsto (fun z => T (pt z)) atBot (𝓝 0)` via DCT on the slab integral!
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq_tend : Tendsto (fun z : ℝ => T (pt z) ^ 2) atBot (𝓝 0) := by
      have hslab_tend : Tendsto (fun z : ℝ =>
          ∫ y : E3, (Set.Ioo (z - r0) (z + r0)).indicator (fun _ => (1 : ℝ)) (y 2) *
            (cylBore R_in).indicator (fun w => u w ^ 2) y) atBot (𝓝 0) := by
        rw [← integral_zero E3 ℝ]
        refine tendsto_integral_filter_of_dominated_convergence
          (bound := fun y => (cylBore R_in).indicator (fun w => u w ^ 2) y)
          (Eventually.of_forall fun z =>
            (((measurable_const.indicator measurableSet_Ioo).comp
              (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.measurable).aestronglyMeasurable.mul
              hu2_int.aestronglyMeasurable))
          (Eventually.of_forall fun z => ae_of_all _ fun y => by
            have hnn : 0 ≤ (cylBore R_in).indicator (fun w => u w ^ 2) y := by
              by_cases h : y ∈ cylBore R_in <;> simp [h, sq_nonneg]
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
            by_cases h : y 2 ∈ Set.Ioo (z - r0) (z + r0) <;> simp [h, hnn])
          hu2_int
          (ae_of_all _ fun y => tendsto_const_nhds.congr' (by
            filter_upwards [Filter.eventually_lt_atBot (y 2 - r0 - 1)] with z hz
            have hnot : y 2 ∉ Set.Ioo (z - r0) (z + r0) := fun hm => by linarith [hm.2]
            rw [Set.indicator_of_notMem hnot, zero_mul]))
      refine squeeze_zero (fun z => sq_nonneg _) hpt_bd_slab ?_
      simpa using hslab_tend.const_mul Cψ
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    simp only [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun z => by
      dsimp only [Function.comp_apply]
      rw [Real.sqrt_sq_eq_abs, Real.norm_eq_abs]

end MagnetStrength
