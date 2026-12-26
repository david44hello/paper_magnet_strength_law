-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MagnetStrength.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Theorem 1(b): Modified Bessel Functions `I₀`, `I₁`, Lommel Integral, and Central-Field Ceiling

Proves directly from Mathlib (zero external hypotheses for all analytic Bessel/Lommel/CS steps):
1. Convergence and term-by-term differentiability of `besselI0` and `besselI1`:
   `I₀(0) = 1`, `I₁(0) = 0`, `I₀'(t) = I₁(t)`, `t I₁'(t) + I₁(t) = t I₀(t)`.
2. Exact Lommel integral (Theorem 1(b), Step 7):
   `∫₀^x t I₀(t)² dt = (x² / 2) (I₀(x)² - I₁(x)²)`.
3. Monotonicity & quadratic lower bound `W'(x) = 2 I₁(x)² / x ≥ x / 2`, hence
   `W(x) ≥ 1 + x² / 4` for all `x ≥ 0`, `1/W ∈ L¹(Ioi 0)`, and `0 < cCyl`.
4. Cauchy–Schwarz central-field inequality (Theorem 1(b), Step 8, Eq. 3.4) and
   pointwise peak central-field ceiling (Eq. 3.6).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Real

namespace MagnetStrength

/-! ## Summability and Derivatives of `besselI0` and `besselI1` -/

private lemma summable_besselI0_term (x : ℝ) :
    Summable fun n : ℕ => (x / 2) ^ (2 * n) / ((Nat.factorial n : ℝ) ^ 2) := by
  have h1 : Summable fun n : ℕ => ((|x| / 2) ^ 2) ^ n / (Nat.factorial n : ℝ) :=
    Real.summable_pow_div_factorial _
  refine Summable.of_norm_bounded h1 fun n => ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_nonneg (sq_nonneg (Nat.factorial n : ℝ)), pow_mul]
  have hfac : (Nat.factorial n : ℝ) ≤ (Nat.factorial n : ℝ) ^ 2 := by
    have hge1 : (1 : ℝ) ≤ (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
    nlinarith
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac

private lemma summable_besselI1_term (x : ℝ) :
    Summable fun n : ℕ =>
      (x / 2) ^ (2 * n + 1) / ((Nat.factorial n : ℝ) * (Nat.factorial (n + 1) : ℝ)) := by
  have h1 : Summable fun n : ℕ => (|x| / 2) * (((|x| / 2) ^ 2) ^ n / (Nat.factorial n : ℝ)) :=
    (Real.summable_pow_div_factorial _).mul_left (|x| / 2)
  refine Summable.of_norm_bounded h1 fun n => ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Nat.factorial n : ℝ) * (Nat.factorial (n + 1) : ℝ))]
  have hpow : (|x| / 2) ^ (2 * n + 1) = (|x| / 2) * ((|x| / 2) ^ 2) ^ n := by
    rw [pow_succ, pow_mul]; ring
  rw [hpow, mul_div_assoc]
  have hfac : (Nat.factorial n : ℝ) ≤ (Nat.factorial n : ℝ) * (Nat.factorial (n + 1) : ℝ) := by
    have hge1 : (1 : ℝ) ≤ (Nat.factorial (n + 1) : ℝ) := by exact_mod_cast Nat.factorial_pos (n + 1)
    have hpos : (0 : ℝ) ≤ (Nat.factorial n : ℝ) := by positivity
    nlinarith
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hfac) (by positivity)

lemma besselI0_zero : besselI0 0 = 1 := by
  unfold besselI0
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    have h2n : 2 * n ≠ 0 := by omega
    simp [zero_pow h2n]

lemma besselI1_zero : besselI1 0 = 0 := by
  unfold besselI1
  simp [zero_pow (Nat.succ_ne_zero _)]

lemma besselI0_nonneg (x : ℝ) : 1 ≤ besselI0 x := by
  unfold besselI0
  have hle := (summable_besselI0_term x).le_tsum 0 fun n _ => by
    have h2 : 0 ≤ (x / 2) ^ (2 * n) := by rw [pow_mul]; positivity
    exact div_nonneg h2 (sq_nonneg _)
  simpa using hle

lemma besselI1_ge_half {x : ℝ} (hx : 0 ≤ x) : x / 2 ≤ besselI1 x := by
  unfold besselI1
  have hle := (summable_besselI1_term x).le_tsum 0 fun n _ =>
    div_nonneg (pow_nonneg (by linarith) _) (by positivity)
  simpa using hle

/-- Derivative of `I₀`: `I₀'(x) = I₁(x)` for all `x : ℝ`. -/
lemma hasDerivAt_besselI0 (x : ℝ) : HasDerivAt besselI0 (besselI1 x) x := by
  -- Use `hasDerivAt_tsum_of_isPreconnected` on `ball x 1` (compact bound on `|y| ≤ |x| + 1`)
  let R := |x| + 1
  have hR : 0 < R := by positivity
  let f : ℕ → ℝ → ℝ := fun n y => (y / 2) ^ (2 * n) / ((Nat.factorial n : ℝ) ^ 2)
  let f' : ℕ → ℝ → ℝ := fun n y =>
    if n = 0 then 0 else (y / 2) ^ (2 * n - 1) / ((Nat.factorial (n - 1) : ℝ) * (Nat.factorial n : ℝ))
  have hf_deriv : ∀ n y, HasDerivAt (f n) (f' n y) y := by
    intro n y
    cases n with
    | zero =>
      simp only [f, f', mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, div_one,
        ↓reduceIte]
      exact hasDerivAt_const y (1 : ℝ)
    | succ k =>
      simp only [f, f', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) y := by
        simpa using (hasDerivAt_id' y).div_const (2 : ℝ)
      have h2 := (h1.pow (2 * (k + 1))).div_const ((Nat.factorial (k + 1) : ℝ) ^ 2)
      convert h2 using 1
      have hfac : (Nat.factorial (k + 1) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [hsub, hfac]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hfk : (Nat.factorial k : ℝ) ≠ 0 := by positivity
      field_simp [hk1, hfk]
      push_cast; ring
  let u : ℕ → ℝ := fun n =>
    if n = 0 then 0 else (R / 2) ^ (2 * n - 1) / ((Nat.factorial (n - 1) : ℝ) * (Nat.factorial n : ℝ))
  have hu_sum : Summable u := by
    rw [← summable_nat_add_iff 1]
    have hfn : (fun n : ℕ => u (n + 1)) = fun n : ℕ =>
        (R / 2) ^ (2 * n + 1) / ((Nat.factorial n : ℝ) * (Nat.factorial (n + 1) : ℝ)) := by
      ext n
      simp only [u, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hsub : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
      rw [hsub]
    rw [hfn]
    exact summable_besselI1_term R
  have hbound : ∀ n, ∀ y ∈ Metric.ball x 1, ‖f' n y‖ ≤ u n := by
    intro n y hy
    cases n with
    | zero => simp [f', u]
    | succ k =>
      simp only [f', u, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Real.norm_eq_abs, abs_div,
        abs_pow, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ))]
      have hyR : |y| ≤ R := by
        have hdist : |y - x| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hy
        have htri := abs_add_le (y - x) x
        rw [sub_add_cancel] at htri
        dsimp only [R]; linarith
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hyR (by norm_num)) _) (by positivity)
  have htsum_eq : ∑' n : ℕ, f' n x = besselI1 x := by
    have hs := Summable.of_norm_bounded hu_sum fun n => hbound n x (Metric.mem_ball_self zero_lt_one)
    rw [hs.tsum_eq_zero_add]
    simp only [f', ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel, zero_add, besselI1]
    have hsub : ∀ n : ℕ, 2 * (n + 1) - 1 = 2 * n + 1 := fun n => by omega
    simp only [hsub]
  have hmain := hasDerivAt_tsum_of_isPreconnected hu_sum Metric.isOpen_ball
    (convex_ball x 1).isPreconnected (fun n y _ => hf_deriv n y) hbound
    (Metric.mem_ball_self zero_lt_one) (summable_besselI0_term x) (Metric.mem_ball_self zero_lt_one)
  rw [htsum_eq] at hmain
  exact hmain

/-- Derivative of `t ↦ t * I₁(t)`: `(t I₁(t))' = t I₀(t)` for all `t : ℝ`. -/
lemma hasDerivAt_mul_besselI1 (x : ℝ) :
    HasDerivAt (fun t : ℝ => t * besselI1 t) (x * besselI0 x) x := by
  let R := |x| + 1
  have hR : 0 < R := by positivity
  let f : ℕ → ℝ → ℝ := fun n y =>
    y * ((y / 2) ^ (2 * n + 1) / ((Nat.factorial n : ℝ) * (Nat.factorial (n + 1) : ℝ)))
  let f' : ℕ → ℝ → ℝ := fun n y =>
    y * ((y / 2) ^ (2 * n) / ((Nat.factorial n : ℝ) ^ 2))
  have hf_deriv : ∀ n y, HasDerivAt (f n) (f' n y) y := by
    intro n y
    have hrew : f n = fun t : ℝ =>
        (2 / ((Nat.factorial n : ℝ) * (Nat.factorial (n + 1) : ℝ))) * (t / 2) ^ (2 * n + 2) := by
      ext t; simp only [f]; rw [pow_succ]; ring
    rw [hrew]
    have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) y := by
      simpa using (hasDerivAt_id' y).div_const (2 : ℝ)
    have h2 := (h1.pow (2 * n + 2)).const_mul (2 / ((Nat.factorial n : ℝ) * (Nat.factorial (n + 1) : ℝ)))
    convert h2 using 1
    have hfac : (Nat.factorial (n + 1) : ℝ) = ((n : ℝ) + 1) * (Nat.factorial n : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hfn : (Nat.factorial n : ℝ) ≠ 0 := by positivity
    have hsub : 2 * n + 2 - 1 = 2 * n + 1 := by omega
    simp only [f', hsub]
    have hpow : (y / 2) ^ (2 * n + 1) = (y / 2) * (y / 2) ^ (2 * n) := by rw [pow_succ]; ring
    rw [hpow]
    field_simp [hn1, hfn]
    push_cast; ring
  let u : ℕ → ℝ := fun n => R * ((R / 2) ^ (2 * n) / ((Nat.factorial n : ℝ) ^ 2))
  have hu_sum : Summable u := (summable_besselI0_term R).mul_left R
  have hbound : ∀ n, ∀ y ∈ Metric.ball x 1, ‖f' n y‖ ≤ u n := by
    intro n y hy
    simp only [f', u, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg (Nat.factorial n : ℝ))]
    have hyR : |y| ≤ R := by
      have hdist : |y - x| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hy
      have htri := abs_add_le (y - x) x; rw [sub_add_cancel] at htri
      dsimp only [R]; linarith
    exact mul_le_mul hyR
      (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hyR (by norm_num)) _)
        (sq_nonneg _))
      (by positivity) hR.le
  have hsum_f : ∀ y, ∑' n : ℕ, f n y = y * besselI1 y := fun y => by
    unfold besselI1; rw [← tsum_mul_left]
  have hsum_f' : ∑' n : ℕ, f' n x = x * besselI0 x := by
    unfold besselI0; rw [← tsum_mul_left]
  have hmain := hasDerivAt_tsum_of_isPreconnected hu_sum Metric.isOpen_ball
    (convex_ball x 1).isPreconnected (fun n y _ => hf_deriv n y) hbound
    (Metric.mem_ball_self zero_lt_one) ((summable_besselI1_term x).mul_left x)
    (Metric.mem_ball_self zero_lt_one)
  have heq_fn : (fun y => ∑' n : ℕ, f n y) = fun y => y * besselI1 y := funext hsum_f
  rw [heq_fn, hsum_f'] at hmain
  exact hmain

/-- Recurrence derivative of `I₁` away from `0`: `I₁'(t) = I₀(t) - I₁(t) / t`. -/
lemma hasDerivAt_besselI1 {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt besselI1 (besselI0 t - besselI1 t / t) t := by
  have h1 := (hasDerivAt_mul_besselI1 t).div (hasDerivAt_id' t) ht
  have heq : (fun s : ℝ => s * besselI1 s / s) =ᶠ[𝓝 t] besselI1 := by
    filter_upwards [isOpen_ne.mem_nhds ht] with s hs
    exact mul_div_cancel_left₀ (besselI1 s) hs
  have h2 := h1.congr_of_eventuallyEq heq.symm
  convert h2 using 1
  field_simp [ht]

/-! ## Exact Lommel Integral, Monotonicity, and `1/W ∈ L¹(Ioi 0)` -/

/-- **Lommel Derivative Identity (Theorem 1(b), Step 7):**
`d/dt [(t²/2)(I₀(t)² - I₁(t)²)] = t I₀(t)²` for all `t : ℝ`. -/
lemma hasDerivAt_lommel (t : ℝ) :
    HasDerivAt (fun s : ℝ => (s ^ 2 / 2) * besselW s) (t * besselI0 t ^ 2) t := by
  have hrew : (fun s : ℝ => (s ^ 2 / 2) * besselW s) =
      fun s => (1 / 2 : ℝ) * (s * besselI0 s) ^ 2 - (1 / 2 : ℝ) * (s * besselI1 s) ^ 2 := by
    ext s; unfold besselW; ring
  rw [hrew]
  have hd0 : HasDerivAt (fun s : ℝ => s * besselI0 s) (besselI0 t + t * besselI1 t) t := by
    convert (hasDerivAt_id' t).mul (hasDerivAt_besselI0 t) using 1; ring
  have hd1 : HasDerivAt (fun s : ℝ => s * besselI1 s) (t * besselI0 t) t :=
    hasDerivAt_mul_besselI1 t
  have hA := (hd0.pow 2).const_mul (1 / 2 : ℝ)
  have hB := (hd1.pow 2).const_mul (1 / 2 : ℝ)
  convert hA.sub hB using 1
  ring

/-- **Exact Lommel Integral (Theorem 1(b), Step 7):**
`∫₀^x t I₀(t)² dt = (x² / 2) W(x)` for all `x : ℝ`. -/
theorem lommel_integral (x : ℝ) :
    ∫ t in (0 : ℝ)..x, t * besselI0 t ^ 2 = (x ^ 2 / 2) * besselW x := by
  have hcont : Continuous (fun t : ℝ => t * besselI0 t ^ 2) :=
    continuous_id.mul ((continuous_iff_continuousAt.mpr fun t => (hasDerivAt_besselI0 t).continuousAt).pow 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_lommel t)
    (hcont.intervalIntegrable _ _)]
  simp

/-- Exact derivative of `W(x) = I₀(x)² - I₁(x)²`: `W'(x) = 2 I₁(x)² / x` for `x ≠ 0`. -/
lemma hasDerivAt_besselW {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt besselW (2 * besselI1 x ^ 2 / x) x := by
  unfold besselW
  have h0 := (hasDerivAt_besselI0 x).pow 2
  have h1 := (hasDerivAt_besselI1 hx).pow 2
  convert h0.sub h1 using 1
  field_simp [hx]
  ring

/-- Quadratic lower bound `W(x) ≥ 1 + x² / 4` for all `x ≥ 0`. -/
lemma besselW_ge_one_add_sq_div_four {x : ℝ} (hx : 0 ≤ x) :
    1 + x ^ 2 / 4 ≤ besselW x := by
  have hW0 : besselW 0 = 1 := by simp [besselW, besselI0_zero, besselI1_zero]
  let g : ℝ → ℝ := fun t => besselW t - (1 + t ^ 2 / 4)
  have hg_cont : ContinuousOn g (Set.Icc 0 x) := by
    have hI0c : Continuous besselI0 := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_besselI0 t).continuousAt
    have hI1c : Continuous besselI1 := by
      rw [continuous_iff_continuousAt]
      intro t
      by_cases ht : t = 0
      · subst ht
        have hsum := hasDerivAt_besselI0 0
        -- Continuity of `besselI1` via uniform convergence on `ball 0 1`
        have hloc : ContinuousOn (fun y => ∑' n : ℕ,
            (y / 2) ^ (2 * n + 1) / ((Nat.factorial n : ℝ) * (Nat.factorial (n + 1) : ℝ)))
            (Metric.ball 0 1) := by
          refine continuousOn_tsum (u := fun n => (1 / 2 : ℝ) ^ (2 * n + 1) /
              ((Nat.factorial n : ℝ) * (Nat.factorial (n + 1) : ℝ))) (fun n => ?_)
            (summable_besselI1_term 1) (fun n y hy => ?_)
          · exact ((continuous_id.div_const 2).pow _).div_const _ |>.continuousOn
          · simp only [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Nat.factorial n : ℝ) * (Nat.factorial (n + 1) : ℝ))]
            have hy1 : |y| ≤ 1 := by
              have h := mem_ball_zero_iff.mp hy
              rw [Real.norm_eq_abs] at h; exact h.le
            exact div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hy1 (by norm_num)) _)
              (by positivity)
        exact hloc.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
      · exact (hasDerivAt_besselI1 ht).continuousAt
    exact ((hI0c.pow 2).sub (hI1c.pow 2)).sub (continuous_const.add ((continuous_pow 2).div_const 4))
      |>.continuousOn
  have hg_mono : MonotoneOn g (Set.Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hg_cont ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      have ht0 : t ≠ 0 := ne_of_gt ht.1
      have hd : HasDerivAt g (2 * besselI1 t ^ 2 / t - t / 2) t := by
        have h2 : HasDerivAt (fun s : ℝ => 1 + s ^ 2 / 4) (t / 2) t := by
          convert (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_pow 2 t).div_const 4) using 1; ring
        exact (hasDerivAt_besselW ht0).sub h2
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht_pos : 0 < t := ht.1
      have hd : HasDerivAt g (2 * besselI1 t ^ 2 / t - t / 2) t := by
        have h2 : HasDerivAt (fun s : ℝ => 1 + s ^ 2 / 4) (t / 2) t := by
          convert (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_pow 2 t).div_const 4) using 1; ring
        exact (hasDerivAt_besselW ht_pos.ne').sub h2
      rw [hd.deriv]
      have hge := besselI1_ge_half ht_pos.le
      have hsq : t ^ 2 / 4 ≤ besselI1 t ^ 2 := by nlinarith
      have hdiv : t / 2 ≤ 2 * besselI1 t ^ 2 / t := by
        rw [le_div_iff₀ ht_pos]; linarith
      linarith
  have hle := hg_mono ⟨le_refl 0, hx⟩ ⟨hx, le_refl x⟩ hx
  simp only [g, hW0, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero, sub_self] at hle
  linarith

/-- `1 / W` is integrable on `(0, ∞)` and `cCyl > 0`. -/
lemma integrableOn_inv_besselW : IntegrableOn (fun x : ℝ => 1 / besselW x) (Set.Ioi (0 : ℝ)) volume := by
  have hdom : IntegrableOn (fun x : ℝ => 1 / (1 + (x / 2) ^ 2)) (Set.Ioi (0 : ℝ)) volume := by
    have h1 : Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹) volume := integrable_inv_one_add_sq
    have h2 : Integrable (fun x : ℝ => (1 + (x / 2) ^ 2)⁻¹) volume := by
      have := h1.comp_div (by norm_num : (2 : ℝ) ≠ 0)
      simpa using this
    exact (h2.congr (ae_of_all _ fun x => by simp [one_div])).integrableOn
  have hW_cont : ContinuousOn besselW (Set.Ioi (0 : ℝ)) := by
    intro t ht
    exact (hasDerivAt_besselW (ne_of_gt ht)).continuousAt.continuousWithinAt
  have hmeas : AEStronglyMeasurable (fun x : ℝ => 1 / besselW x) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hcont : ContinuousOn (fun x : ℝ => 1 / besselW x) (Set.Ioi (0 : ℝ)) :=
      continuousOn_const.div hW_cont fun t ht => by
        have := besselW_ge_one_add_sq_div_four (le_of_lt ht)
        linarith [sq_nonneg t]
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hW := besselW_ge_one_add_sq_div_four (le_of_lt hx)
  rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (by linarith [sq_nonneg x]))]
  have hrew : 1 + (x / 2) ^ 2 = 1 + x ^ 2 / 4 := by ring
  rw [hrew]
  exact one_div_le_one_div_of_le (by positivity) hW

lemma cCyl_pos : 0 < cCyl := by
  unfold cCyl
  have hW_pos : ∀ x : ℝ, 0 ≤ x → 0 < besselW x := fun x hx => by
    linarith [besselW_ge_one_add_sq_div_four hx, sq_nonneg x]
  have hW_mono : MonotoneOn besselW (Set.Icc (0 : ℝ) 1) := by
    have hcont : ContinuousOn besselW (Set.Icc (0 : ℝ) 1) := by
      have hI0c : Continuous besselI0 := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_besselI0 t).continuousAt
      have hI1c : Continuous besselI1 := by
        rw [continuous_iff_continuousAt]
        intro t
        by_cases ht : t = 0
        · subst ht
          have hloc : ContinuousOn (fun y => ∑' n : ℕ,
              (y / 2) ^ (2 * n + 1) / ((Nat.factorial n : ℝ) * (Nat.factorial (n + 1) : ℝ)))
              (Metric.ball 0 1) := by
            refine continuousOn_tsum (u := fun n => (1 / 2 : ℝ) ^ (2 * n + 1) /
                ((Nat.factorial n : ℝ) * (Nat.factorial (n + 1) : ℝ))) (fun n => ?_)
              (summable_besselI1_term 1) (fun n y hy => ?_)
            · exact ((continuous_id.div_const 2).pow _).div_const _ |>.continuousOn
            · simp only [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Nat.factorial n : ℝ) * (Nat.factorial (n + 1) : ℝ))]
              have hy1 : |y| ≤ 1 := by
                have h := mem_ball_zero_iff.mp hy
                rw [Real.norm_eq_abs] at h; exact h.le
              exact div_le_div_of_nonneg_right
                (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hy1 (by norm_num)) _)
                (by positivity)
          exact hloc.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
        · exact (hasDerivAt_besselI1 ht).continuousAt
      exact ((hI0c.pow 2).sub (hI1c.pow 2)).continuousOn
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont
      (fun t ht => (hasDerivAt_besselW (ne_of_gt (by rw [interior_Icc] at ht; exact ht.1))).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    have ht_pos : 0 < t := by rw [interior_Icc] at ht; exact ht.1
    rw [(hasDerivAt_besselW (ne_of_gt ht_pos)).deriv]
    positivity
  have hint_pos : 0 < ∫ x in Set.Ioi (0 : ℝ), (1 / besselW x) := by
    have hsub : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi (0 : ℝ) := fun _ hx => hx.1
    have h1 : ∫ x in Set.Ioc (0 : ℝ) 1, (1 / besselW 1) ≤ ∫ x in Set.Ioc (0 : ℝ) 1, (1 / besselW x) := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (integrableOn_inv_besselW.mono_set hsub) measurableSet_Ioc fun x hx => ?_
      have hle : besselW x ≤ besselW 1 := hW_mono ⟨hx.1.le, hx.2⟩ ⟨zero_le_one, le_refl 1⟩ hx.2
      exact one_div_le_one_div_of_le (hW_pos x hx.1.le) hle
    have h2 : ∫ x in Set.Ioc (0 : ℝ) 1, (1 / besselW x) ≤ ∫ x in Set.Ioi (0 : ℝ), (1 / besselW x) :=
      setIntegral_mono_set integrableOn_inv_besselW
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => (one_div_pos.mpr (hW_pos x hx.le)).le)
        (Eventually.of_forall hsub)
    have hconst : ∫ _x in Set.Ioc (0 : ℝ) 1, (1 / besselW 1) = 1 / besselW 1 := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one]; simp
    have hpos1 : 0 < 1 / besselW 1 := one_div_pos.mpr (hW_pos 1 zero_le_one)
    linarith
  exact inv_pos.mpr (mul_pos (one_div_pos.mpr Real.pi_pos) hint_pos)

/-- **Theorem 1(b), Step 8 (Cauchy–Schwarz Bessel Central-Field Inequality, Eq. 3.4):**
Given the Fourier-Bessel amplitude `a : ℝ → ℝ` with finite weighted energy
`I_bar = (1/(2π)) ∫_ℝ a(k)² W(|k| R_in) dk < ∞` and central value
`B₀ = (1/(2π)) ∫_ℝ a(k) dk`, we have
`I_bar ≥ cCyl * R_in * B₀²`! -/
theorem thm_1b_bessel_cauchy_schwarz {R_in : ℝ} (hR : 0 < R_in) {a : ℝ → ℝ}
    (ha_meas : AEStronglyMeasurable a volume)
    (ha_L2W : Integrable (fun k : ℝ => a k ^ 2 * besselW (|k| * R_in)) volume) :
    Integrable a volume ∧
    cCyl * R_in * ((1 / (2 * Real.pi)) * ∫ k : ℝ, a k) ^ 2 ≤
      (1 / (2 * Real.pi)) * ∫ k : ℝ, a k ^ 2 * besselW (|k| * R_in) := by
  have hW_pos : ∀ k : ℝ, 1 ≤ besselW (|k| * R_in) := fun k => by
    have := besselW_ge_one_add_sq_div_four (mul_nonneg (abs_nonneg k) hR.le)
    linarith [sq_nonneg (|k| * R_in)]
  -- `1 / W(|k| R_in)` is integrable on `ℝ` with exact integral `(2 / R_in) * ∫₀^∞ 1/W(x) dx = 2π / (cCyl R_in)`
  have hinvW_int : Integrable (fun k : ℝ => 1 / besselW (|k| * R_in)) volume ∧
      ∫ k : ℝ, (1 / besselW (|k| * R_in)) = (2 / R_in) * ∫ x in Set.Ioi (0 : ℝ), (1 / besselW x) := by
    have hpos_int : IntegrableOn (fun k : ℝ => 1 / besselW (k * R_in)) (Set.Ioi (0 : ℝ)) volume := by
      have h1 : Integrable (fun k : ℝ => (Set.Ioi (0 : ℝ)).indicator (fun t => 1 / besselW t) (k * R_in)) volume :=
        (integrableOn_inv_besselW.integrable_indicator measurableSet_Ioi).comp_mul_right' hR.ne'
      rw [← integrable_indicator_iff measurableSet_Ioi]
      refine h1.congr (ae_of_all _ fun k => ?_)
      by_cases hk : 0 < k
      · have hkr : 0 < k * R_in := mul_pos hk hR
        simp [Set.indicator, hk, hkr]
      · have hkr : ¬ 0 < k * R_in := fun h => hk (pos_of_mul_pos_left h hR.le)
        simp [Set.indicator, hk, hkr]
    have hpos_val : ∫ k in Set.Ioi (0 : ℝ), (1 / besselW (k * R_in)) =
        (1 / R_in) * ∫ x in Set.Ioi (0 : ℝ), (1 / besselW x) := by
      rw [MeasureTheory.integral_comp_mul_right_Ioi (fun t => 1 / besselW t) 0 hR]
      simp [one_div, smul_eq_mul]
    have hpos_int' : IntegrableOn (fun k : ℝ => 1 / besselW (|k| * R_in)) (Set.Ioi (0 : ℝ)) volume :=
      hpos_int.congr_fun (fun k hk => by rw [abs_of_pos hk]) measurableSet_Ioi
    have hneg_int : IntegrableOn (fun k : ℝ => 1 / besselW (|k| * R_in)) (Set.Iio (0 : ℝ)) volume := by
      have h1 : Integrable (fun k : ℝ => (Set.Ioi (0 : ℝ)).indicator (fun t => 1 / besselW (|t| * R_in)) (-k)) volume :=
        (hpos_int'.integrable_indicator measurableSet_Ioi).comp_neg
      rw [← integrable_indicator_iff measurableSet_Iio]
      refine h1.congr (ae_of_all _ fun k => ?_)
      by_cases hk : k < 0
      · have hnk : 0 < -k := neg_pos.mpr hk
        simp [Set.indicator, hk, hnk]
      · have hnk : ¬ 0 < -k := fun h => hk (neg_pos.mp h)
        simp [Set.indicator, hk, hnk]
    have hunion_ae : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] (Set.univ : Set ℝ) := by
      rw [ae_eq_set]
      refine ⟨measure_mono_null (Set.diff_subset_iff.mpr (by simp)) measure_empty, ?_⟩
      have hsub : (Set.univ : Set ℝ) \ (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) ⊆ {(0 : ℝ)} := by
        intro x hx
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hx.2 (Or.inl hlt)
        · exact hx.2 (Or.inr hgt)
      exact measure_mono_null hsub (measure_singleton 0)
    have hfull : Integrable (fun k : ℝ => 1 / besselW (|k| * R_in)) volume := by
      rw [← integrableOn_univ]
      have hU := hneg_int.union hpos_int'
      rwa [MeasureTheory.IntegrableOn, Measure.restrict_congr_set hunion_ae] at hU
    refine ⟨hfull, ?_⟩
    rw [← setIntegral_univ, ← setIntegral_congr_set hunion_ae,
      setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 => lt_asymm h1 h2) measurableSet_Ioi
        hneg_int hpos_int']
    have hneg_eq : ∫ k in Set.Iio (0 : ℝ), (1 / besselW (|k| * R_in)) =
        ∫ k in Set.Ioi (0 : ℝ), (1 / besselW (|k| * R_in)) := by
      rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi]
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      rw [← hmp.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun k : ℝ => (Set.Ioi (0 : ℝ)).indicator (fun t => 1 / besselW (|t| * R_in)) k)]
      refine integral_congr_ae (ae_of_all _ fun k => ?_)
      by_cases hk : k < 0
      · have hnk : 0 < -k := neg_pos.mpr hk
        simp [Set.indicator, hk, hnk]
      · have hnk : ¬ 0 < -k := fun h => hk (neg_pos.mp h)
        simp [Set.indicator, hk, hnk]
    have hpos_eq : ∫ k in Set.Ioi (0 : ℝ), (1 / besselW (|k| * R_in)) =
        ∫ k in Set.Ioi (0 : ℝ), (1 / besselW (k * R_in)) :=
      setIntegral_congr_fun measurableSet_Ioi fun k hk => by rw [abs_of_pos hk]
    rw [hneg_eq, hpos_eq, hpos_val]
    ring
  -- `a ∈ L¹(ℝ)` by AM-GM `|a(k)| ≤ (1/2)(a(k)² W(|k| R_in) + 1/W(|k| R_in))`
  have ha_int : Integrable a volume := by
    refine ((ha_L2W.add hinvW_int.1).const_mul (1 / 2 : ℝ)).mono' ha_meas (ae_of_all _ fun k => ?_)
    have hWk : 0 < besselW (|k| * R_in) := by linarith [hW_pos k]
    rw [Real.norm_eq_abs]
    have hsq : 0 ≤ (|a k| * Real.sqrt (besselW (|k| * R_in)) - 1 / Real.sqrt (besselW (|k| * R_in))) ^ 2 :=
      sq_nonneg _
    have hsq1 : Real.sqrt (besselW (|k| * R_in)) ^ 2 = besselW (|k| * R_in) := Real.sq_sqrt hWk.le
    have hsqrt_pos : 0 < Real.sqrt (besselW (|k| * R_in)) := Real.sqrt_pos.mpr hWk
    have hprod : |a k| * Real.sqrt (besselW (|k| * R_in)) * (1 / Real.sqrt (besselW (|k| * R_in))) = |a k| := by
      field_simp [hsqrt_pos.ne']
    have hinv_sq : (1 / Real.sqrt (besselW (|k| * R_in))) ^ 2 = 1 / besselW (|k| * R_in) := by
      rw [one_div_pow, hsq1]
    have hsqa : (|a k| * Real.sqrt (besselW (|k| * R_in))) ^ 2 = a k ^ 2 * besselW (|k| * R_in) := by
      rw [mul_pow, sq_abs, hsq1]
    have hexp : (|a k| * Real.sqrt (besselW (|k| * R_in)) - 1 / Real.sqrt (besselW (|k| * R_in))) ^ 2 =
        a k ^ 2 * besselW (|k| * R_in) - 2 * |a k| + 1 / besselW (|k| * R_in) := by
      calc (|a k| * Real.sqrt (besselW (|k| * R_in)) - 1 / Real.sqrt (besselW (|k| * R_in))) ^ 2
          = (|a k| * Real.sqrt (besselW (|k| * R_in))) ^ 2 -
              2 * (|a k| * Real.sqrt (besselW (|k| * R_in)) * (1 / Real.sqrt (besselW (|k| * R_in)))) +
              (1 / Real.sqrt (besselW (|k| * R_in))) ^ 2 := by ring
        _ = a k ^ 2 * besselW (|k| * R_in) - 2 * |a k| + 1 / besselW (|k| * R_in) := by
            rw [hsqa, hprod, hinv_sq]
    rw [hexp] at hsq
    change |a k| ≤ (1 / 2 : ℝ) * (a k ^ 2 * besselW (|k| * R_in) + 1 / besselW (|k| * R_in))
    linarith
  -- Cauchy–Schwarz via quadratic discriminant `∀ t : ℝ, 0 ≤ ∫ (t a √W - 1/√W)²`
  refine ⟨ha_int, ?_⟩
  let I1 := ∫ k : ℝ, a k ^ 2 * besselW (|k| * R_in)
  let I2 := ∫ k : ℝ, (1 / besselW (|k| * R_in))
  let Ia := ∫ k : ℝ, a k
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * I1 - 2 * t * Ia + I2 := by
    intro t
    have hfun : ∀ k : ℝ, t ^ 2 * (a k ^ 2 * besselW (|k| * R_in)) - 2 * t * a k +
        1 / besselW (|k| * R_in) =
        (t * a k * Real.sqrt (besselW (|k| * R_in)) - 1 / Real.sqrt (besselW (|k| * R_in))) ^ 2 := by
      intro k
      have hWk : 0 < besselW (|k| * R_in) := by linarith [hW_pos k]
      have hsqrt_pos : 0 < Real.sqrt (besselW (|k| * R_in)) := Real.sqrt_pos.mpr hWk
      have hsq1 : Real.sqrt (besselW (|k| * R_in)) ^ 2 = besselW (|k| * R_in) := Real.sq_sqrt hWk.le
      have hprod : (t * a k * Real.sqrt (besselW (|k| * R_in))) * (1 / Real.sqrt (besselW (|k| * R_in))) = t * a k := by
        field_simp [hsqrt_pos.ne']
      have hsqt : (t * a k * Real.sqrt (besselW (|k| * R_in))) ^ 2 = t ^ 2 * (a k ^ 2 * besselW (|k| * R_in)) := by
        rw [mul_pow, mul_pow, hsq1]; ring
      have hinv_sq : (1 / Real.sqrt (besselW (|k| * R_in))) ^ 2 = 1 / besselW (|k| * R_in) := by
        rw [one_div_pow, hsq1]
      calc t ^ 2 * (a k ^ 2 * besselW (|k| * R_in)) - 2 * t * a k + 1 / besselW (|k| * R_in)
          = (t * a k * Real.sqrt (besselW (|k| * R_in))) ^ 2 -
              2 * ((t * a k * Real.sqrt (besselW (|k| * R_in))) * (1 / Real.sqrt (besselW (|k| * R_in)))) +
              (1 / Real.sqrt (besselW (|k| * R_in))) ^ 2 := by rw [hsqt, hprod, hinv_sq]; ring
        _ = (t * a k * Real.sqrt (besselW (|k| * R_in)) - 1 / Real.sqrt (besselW (|k| * R_in))) ^ 2 := by ring
    have hint1 : Integrable (fun k => t ^ 2 * (a k ^ 2 * besselW (|k| * R_in))) volume :=
      ha_L2W.const_mul (t ^ 2)
    have hint2 : Integrable (fun k => 2 * t * a k) volume := ha_int.const_mul (2 * t)
    have hint12 : Integrable (fun k => t ^ 2 * (a k ^ 2 * besselW (|k| * R_in)) - 2 * t * a k) volume :=
      hint1.sub hint2
    have heq : t ^ 2 * I1 - 2 * t * Ia + I2 =
        ∫ k : ℝ, (t ^ 2 * (a k ^ 2 * besselW (|k| * R_in)) - 2 * t * a k +
          1 / besselW (|k| * R_in)) := by
      rw [integral_add hint12 hinvW_int.1, integral_sub hint1 hint2,
        integral_const_mul, integral_const_mul]
    rw [heq]
    exact integral_nonneg fun k => by
      change 0 ≤ t ^ 2 * (a k ^ 2 * besselW (|k| * R_in)) - 2 * t * a k + 1 / besselW (|k| * R_in)
      rw [hfun k]; exact sq_nonneg _
  have hI2_pos : 0 < I2 := by
    dsimp only [I2]; rw [hinvW_int.2]
    have hpos : 0 < cCyl := cCyl_pos
    unfold cCyl at hpos
    have h1 : 0 < (1 / Real.pi) * ∫ x in Set.Ioi (0 : ℝ), (1 / besselW x) := inv_pos.mp hpos
    have h2 : 0 < ∫ x in Set.Ioi (0 : ℝ), (1 / besselW x) :=
      pos_of_mul_pos_right h1 (by positivity)
    exact mul_pos (by positivity) h2
  have hcs : Ia ^ 2 ≤ I1 * I2 := by
    by_cases hI1 : I1 = 0
    · have hlin : ∀ t : ℝ, 0 ≤ -2 * t * Ia + I2 := fun t => by
        have := hquad t; rw [hI1, mul_zero, zero_sub] at this; linarith
      have hIa0 : Ia = 0 := by
        by_contra hne
        have := hlin ((I2 + 1) / (2 * Ia))
        have hsimp : 2 * ((I2 + 1) / (2 * Ia)) * Ia = I2 + 1 := by field_simp [hne]
        linarith
      rw [hIa0, hI1]; norm_num
    · have hI1_nn : 0 ≤ I1 := integral_nonneg fun k => mul_nonneg (sq_nonneg _) (by linarith [hW_pos k])
      have hI1_pos : 0 < I1 := lt_of_le_of_ne hI1_nn (Ne.symm hI1)
      have hmin := hquad (Ia / I1)
      have hsimp : (Ia / I1) ^ 2 * I1 - 2 * (Ia / I1) * Ia + I2 = (I1 * I2 - Ia ^ 2) / I1 := by
        field_simp [hI1_pos.ne']; ring
      rw [hsimp, div_nonneg_iff] at hmin
      rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · linarith
  -- Convert `Ia² ≤ I1 * I2` into `cCyl * R_in * (Ia / (2π))² ≤ I1 / (2π)`
  have hI2_ccyl : I2 = 2 * Real.pi / (cCyl * R_in) := by
    dsimp only [I2]; rw [hinvW_int.2]
    unfold cCyl
    have hpos : 0 < (1 / Real.pi) * ∫ x in Set.Ioi (0 : ℝ), (1 / besselW x) := by
      have := cCyl_pos; unfold cCyl at this; exact inv_pos.mp this
    field_simp [Real.pi_pos.ne', hR.ne', hpos.ne']
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcpos : 0 < cCyl := cCyl_pos
  rw [hI2_ccyl] at hcs
  have h1 : cCyl * R_in * Ia ^ 2 ≤ 2 * Real.pi * I1 := by
    have hden : 0 < cCyl * R_in := mul_pos hcpos hR
    have hcs' : Ia ^ 2 ≤ (I1 * (2 * Real.pi)) / (cCyl * R_in) := by
      have hrew : I1 * (2 * Real.pi / (cCyl * R_in)) = (I1 * (2 * Real.pi)) / (cCyl * R_in) := by ring
      linarith
    have := (le_div_iff₀ hden).mp hcs'
    linarith
  have h2 : cCyl * R_in * ((1 / (2 * Real.pi)) * Ia) ^ 2 =
      (cCyl * R_in * Ia ^ 2) / (4 * Real.pi ^ 2) := by ring
  rw [h2]
  have h3 : (cCyl * R_in * Ia ^ 2) / (4 * Real.pi ^ 2) ≤ (2 * Real.pi * I1) / (4 * Real.pi ^ 2) :=
    div_le_div_of_nonneg_right h1 (by positivity)
  have h4 : (2 * Real.pi * I1) / (4 * Real.pi ^ 2) = (1 / (2 * Real.pi)) * I1 := by
    field_simp [hpi.ne']; ring
  exact h3.trans_eq h4

end MagnetStrength
