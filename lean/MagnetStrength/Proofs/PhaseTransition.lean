-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MagnetStrength.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Corollary 1(b): Exact Long-Solenoid Phase Transition at `α_* ≈ 1.8743`

Proves the complete analytic and zero-duality-gap theory of Corollary 1(b):
1. Existence and uniqueness of the critical aspect ratio `α_* > 1` solving `α_*² - 1 = 4 ln α_*`.
2. Properties of the principal Lambert `W` branch `lambertW0` on `[0, ∞)` and the Regime-II
   critical radius `r_c(α) = √(2 W₀((1/2) e^{α² - 1/2}))`, proving `1 < r_c(α) < α` and
   `2 ln r_c(α) + (1/2) r_c(α)² = α² - 1/2`.
3. The two-regime optimal upper bound (Eq. 3.12) obtained by minimizing the `λ ≥ 0` family
   of Eq. (3.11) in the bulk-uniform long-solenoid limit (`σ_Y ln α` for `α ≥ α_*`,
   `σ_Y ln r_c(α)` for `1 < α < α_*`).
4. Exact 1D bulk Tresca stress profiles achieving zero duality gap in both Regime I (`α ≥ α_*`)
   and Regime II (`1 < α < α_*`).
-/

@[expose] public section

noncomputable section

open Real Filter Topology Set MeasureTheory

namespace MagnetStrength

/-! ## Principal Lambert `W` Branch on `[0, ∞)` -/

/-- `w ↦ w e^w` is strictly increasing on `[-1, ∞)`. -/
lemma strictMonoOn_mul_exp : StrictMonoOn (fun w : ℝ => w * Real.exp w) (Set.Ici (-1 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici (-1)) ?_ ?_
  · exact (continuous_id.mul Real.continuous_exp).continuousOn
  · intro w hw
    rw [interior_Ici, Set.mem_Ioi] at hw
    have hd : HasDerivAt (fun t : ℝ => t * Real.exp t) ((w + 1) * Real.exp w) w := by
      have h1 : HasDerivAt (fun t : ℝ => t * Real.exp t) (1 * Real.exp w + w * Real.exp w) w :=
        (hasDerivAt_id' w).mul (Real.hasDerivAt_exp w)
      convert h1 using 1; ring
    rw [hd.deriv]
    exact mul_pos (by linarith) (Real.exp_pos w)

/-- For every `y ≥ 0`, `lambertW0 y ≥ 0` and `lambertW0 y * exp (lambertW0 y) = y`. -/
lemma lambertW0_spec {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ lambertW0 y ∧ lambertW0 y * Real.exp (lambertW0 y) = y := by
  have hcont : ContinuousOn (fun w : ℝ => w * Real.exp w) (Set.Icc 0 y) :=
    (continuous_id.mul Real.continuous_exp).continuousOn
  have h0 : (0 : ℝ) * Real.exp 0 = 0 := by simp
  have hy_le : y ≤ y * Real.exp y := by
    have h1 : 1 ≤ Real.exp y := Real.one_le_exp hy
    nlinarith
  have hmem : y ∈ Set.Icc ((0 : ℝ) * Real.exp 0) (y * Real.exp y) := ⟨by linarith, hy_le⟩
  obtain ⟨w₀, hw₀_mem, hw₀_eq⟩ := intermediate_value_Icc hy hcont hmem
  have hw₀_ici : w₀ ∈ Set.Ici (-1 : ℝ) := by
    have h0' : 0 ≤ w₀ := hw₀_mem.1
    change -1 ≤ w₀; linarith
  have hinv_eq : lambertW0 y = w₀ := by
    unfold lambertW0
    have h_inj := strictMonoOn_mul_exp.injOn
    have hmem_img : y ∈ (fun w : ℝ => w * Real.exp w) '' Set.Ici (-1 : ℝ) :=
      ⟨w₀, hw₀_ici, hw₀_eq⟩
    exact h_inj (Function.invFunOn_mem hmem_img) hw₀_ici
      ((Function.invFunOn_eq hmem_img).trans hw₀_eq.symm)
  rw [hinv_eq]
  exact ⟨hw₀_mem.1, hw₀_eq⟩

/-- Uniqueness: if `w ≥ -1` and `w * exp w = y`, then `lambertW0 y = w`. -/
lemma lambertW0_eq_of_mul_exp {w y : ℝ} (hw : -1 ≤ w) (hwy : w * Real.exp w = y) :
    lambertW0 y = w := by
  unfold lambertW0
  have hmem_img : y ∈ (fun t : ℝ => t * Real.exp t) '' Set.Ici (-1 : ℝ) := ⟨w, hw, hwy⟩
  exact strictMonoOn_mul_exp.injOn (Function.invFunOn_mem hmem_img) hw
    ((Function.invFunOn_eq hmem_img).trans hwy.symm)

/-! ## Critical Aspect Ratio `α_*` Solving `α_*² - 1 = 4 ln α_*` -/

/-- The phase-transition defect function `g(α) = α² - 1 - 4 ln α`. -/
def phaseDefect (α : ℝ) : ℝ := α ^ 2 - 1 - 4 * Real.log α

private lemma hasDerivAt_phaseDefect {x : ℝ} (hx : 0 < x) :
    HasDerivAt phaseDefect (2 * x - 4 / x) x := by
  unfold phaseDefect
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 - 1) (2 * x) x := by
    convert (hasDerivAt_pow 2 x).sub_const (1 : ℝ) using 1; ring
  have h2 : HasDerivAt (fun t : ℝ => 4 * Real.log t) (4 * x⁻¹) x :=
    (Real.hasDerivAt_log hx.ne').const_mul 4
  convert h1.sub h2 using 1
  ring

private lemma strictAntiOn_phaseDefect : StrictAntiOn phaseDefect (Set.Icc 1 (Real.sqrt 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ ?_
  · refine ((continuous_pow 2).sub continuous_const).continuousOn.sub ?_
    exact continuousOn_const.mul (Real.continuousOn_log.mono fun x hx =>
      ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1))
  · intro x hx
    rw [interior_Icc] at hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx.1
    rw [(hasDerivAt_phaseDefect hx0).deriv]
    have hx2 : x ^ 2 < 2 := by
      have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      nlinarith [hx.2, Real.sqrt_nonneg 2]
    have hfac : 2 * x - 4 / x = 2 * (x ^ 2 - 2) / x := by field_simp [hx0.ne']; ring
    rw [hfac]
    exact div_neg_of_neg_of_pos (by linarith) hx0

private lemma strictMonoOn_phaseDefect : StrictMonoOn phaseDefect (Set.Ici (Real.sqrt 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ ?_
  · refine ((continuous_pow 2).sub continuous_const).continuousOn.sub ?_
    exact continuousOn_const.mul (Real.continuousOn_log.mono fun x hx =>
      ne_of_gt (lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hx))
  · intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    have hx0 : 0 < x := lt_trans (Real.sqrt_pos.mpr (by norm_num)) hx
    rw [(hasDerivAt_phaseDefect hx0).deriv]
    have hx2 : 2 < x ^ 2 := by
      have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      nlinarith [hx, Real.sqrt_nonneg 2]
    have hfac : 2 * x - 4 / x = 2 * (x ^ 2 - 2) / x := by field_simp [hx0.ne']; ring
    rw [hfac]
    exact div_pos (by linarith) hx0

private lemma log_two_lt_three_fourths : Real.log 2 < 3 / 4 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)]
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) 3
  simp [Finset.sum_range_succ, Nat.factorial] at hsum
  linarith

/-- Existence and uniqueness of `α_* > 1` solving `α_*² - 1 = 4 ln α_*`. -/
theorem exists_unique_alphaStar :
    ∃! αStar : ℝ, 1 < αStar ∧ αStar ^ 2 - 1 = 4 * Real.log αStar := by
  have hg1 : phaseDefect 1 = 0 := by simp [phaseDefect]
  have hsq2_gt1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have hg_sq2_neg : phaseDefect (Real.sqrt 2) < 0 := by
    rw [← hg1]
    exact strictAntiOn_phaseDefect ⟨le_refl 1, hsq2_gt1.le⟩ ⟨hsq2_gt1.le, le_refl _⟩ hsq2_gt1
  have h2_gt_sq2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hg_2_pos : 0 < phaseDefect 2 := by
    unfold phaseDefect; linarith [log_two_lt_three_fourths]
  have hcont2 : ContinuousOn phaseDefect (Set.Icc (Real.sqrt 2) 2) := by
    refine ((continuous_pow 2).sub continuous_const).continuousOn.sub ?_
    exact continuousOn_const.mul (Real.continuousOn_log.mono fun x hx =>
      ne_of_gt (lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hx.1))
  obtain ⟨αStar, hα_mem, hα_zero⟩ :=
    intermediate_value_Icc h2_gt_sq2.le hcont2 ⟨hg_sq2_neg.le, hg_2_pos.le⟩
  have hα_gt1 : 1 < αStar := lt_of_lt_of_le hsq2_gt1 hα_mem.1
  have hα_eq : αStar ^ 2 - 1 = 4 * Real.log αStar := by unfold phaseDefect at hα_zero; linarith
  refine ⟨αStar, ⟨hα_gt1, hα_eq⟩, ?_⟩
  intro β ⟨hβ_gt1, hβ_eq⟩
  have hβ_zero : phaseDefect β = 0 := by unfold phaseDefect; linarith
  by_cases hβ_le : β ≤ Real.sqrt 2
  · have hlt : phaseDefect β < phaseDefect 1 :=
      strictAntiOn_phaseDefect ⟨le_refl 1, hsq2_gt1.le⟩ ⟨hβ_gt1.le, hβ_le⟩ hβ_gt1
    linarith [hg1]
  · have hβ_gt : Real.sqrt 2 < β := lt_of_not_ge hβ_le
    exact strictMonoOn_phaseDefect.injOn hβ_gt.le hα_mem.1 (hβ_zero.trans hα_zero.symm)

/-- The canonical critical aspect ratio `α_*` (unique root `> 1` of `α² - 1 = 4 ln α`). -/
def alphaStar : ℝ := Classical.choose exists_unique_alphaStar

lemma alphaStar_gt_one : 1 < alphaStar :=
  (Classical.choose_spec exists_unique_alphaStar).1.1

lemma alphaStar_eq : alphaStar ^ 2 - 1 = 4 * Real.log alphaStar :=
  (Classical.choose_spec exists_unique_alphaStar).1.2

lemma alphaStar_unique {β : ℝ} (hβ1 : 1 < β) (hβeq : β ^ 2 - 1 = 4 * Real.log β) :
    β = alphaStar :=
  (Classical.choose_spec exists_unique_alphaStar).2 β ⟨hβ1, hβeq⟩

/-- Sign of `α² - 1 - 4 ln α`: negative for `1 < α < α_*`, non-negative for `α ≥ α_*`. -/
lemma phaseDefect_sign {α : ℝ} (hα : 1 < α) :
    (α < alphaStar → α ^ 2 - 1 < 4 * Real.log α) ∧
    (alphaStar ≤ α → 4 * Real.log α ≤ α ^ 2 - 1) := by
  have hsq2_gt1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have hg1 : phaseDefect 1 = 0 := by simp [phaseDefect]
  have hga : phaseDefect alphaStar = 0 := by unfold phaseDefect; linarith [alphaStar_eq]
  have ha_gt_sq2 : Real.sqrt 2 < alphaStar := by
    by_contra hle
    have hle' : alphaStar ≤ Real.sqrt 2 := le_of_not_gt hle
    have hlt := strictAntiOn_phaseDefect ⟨le_refl 1, hsq2_gt1.le⟩ ⟨alphaStar_gt_one.le, hle'⟩
      alphaStar_gt_one
    linarith [hg1, hga]
  constructor
  · intro hlt
    by_cases hle : α ≤ Real.sqrt 2
    · have h1 := strictAntiOn_phaseDefect ⟨le_refl 1, hsq2_gt1.le⟩ ⟨hα.le, hle⟩ hα
      rw [hg1] at h1; unfold phaseDefect at h1; linarith
    · have hgt : Real.sqrt 2 < α := lt_of_not_ge hle
      have h1 := strictMonoOn_phaseDefect hgt.le ha_gt_sq2.le hlt
      rw [hga] at h1; unfold phaseDefect at h1; linarith
  · intro hge
    have h1 := strictMonoOn_phaseDefect.monotoneOn ha_gt_sq2.le (le_trans ha_gt_sq2.le hge) hge
    rw [hga] at h1; unfold phaseDefect at h1; linarith

/-! ## Regime-II Critical Radius `r_c(α)` -/

/-- Exact equation and bounds for `r_c(α)` when `1 < α < α_*`:
`1 < r_c(α) < α` and `2 ln r_c(α) + (1/2) r_c(α)² = α² - 1/2`. -/
lemma rCrit_spec {α : ℝ} (hα1 : 1 < α) (hα2 : α < alphaStar) :
    1 < rCrit α ∧ rCrit α < α ∧
      2 * Real.log (rCrit α) + (1 / 2 : ℝ) * (rCrit α) ^ 2 = α ^ 2 - 1 / 2 := by
  let y := (1 / 2 : ℝ) * Real.exp (α ^ 2 - 1 / 2)
  have hy_pos : 0 < y := by positivity
  obtain ⟨hw_nn, hw_eq⟩ := lambertW0_spec hy_pos.le
  have hw_pos : 0 < lambertW0 y := by
    by_contra hle
    have hw0 : lambertW0 y = 0 := le_antisymm (le_of_not_gt hle) hw_nn
    rw [hw0, zero_mul] at hw_eq
    linarith
  have hrc_sq : (rCrit α) ^ 2 = 2 * lambertW0 y := Real.sq_sqrt (by positivity)
  have hrc_pos : 0 < rCrit α := Real.sqrt_pos.mpr (by positivity)
  have hgt_half : (1 / 2 : ℝ) < lambertW0 y := by
    have h1 : (1 / 2 : ℝ) * Real.exp (1 / 2) < y := by
      dsimp only [y]
      have hexp : Real.exp (1 / 2) < Real.exp (α ^ 2 - 1 / 2) :=
        Real.exp_lt_exp.mpr (by nlinarith)
      linarith
    have h2 : (1 / 2 : ℝ) * Real.exp (1 / 2) < lambertW0 y * Real.exp (lambertW0 y) := by
      rwa [hw_eq]
    by_contra hle
    have hle' : lambertW0 y ≤ 1 / 2 := le_of_not_gt hle
    have hmono := strictMonoOn_mul_exp.monotoneOn
      (show (-1 : ℝ) ≤ lambertW0 y by linarith)
      (show (-1 : ℝ) ≤ 1 / 2 by norm_num) hle'
    linarith
  have hlt_half_a2 : lambertW0 y < α ^ 2 / 2 := by
    have hdef : α ^ 2 - 1 < 4 * Real.log α := (phaseDefect_sign hα1).1 hα2
    have h1 : y < (α ^ 2 / 2) * Real.exp (α ^ 2 / 2) := by
      dsimp only [y]
      have hlog_eq : Real.log (α ^ 2) = 2 * Real.log α := by
        rw [Real.log_pow]; push_cast; ring
      have hexp : Real.exp (α ^ 2 - 1 / 2) < α ^ 2 * Real.exp (α ^ 2 / 2) := by
        have hpos_a2 : 0 < α ^ 2 := by positivity
        calc Real.exp (α ^ 2 - 1 / 2)
            < Real.exp (2 * Real.log α + α ^ 2 / 2) := Real.exp_lt_exp.mpr (by linarith)
          _ = Real.exp (Real.log (α ^ 2)) * Real.exp (α ^ 2 / 2) := by rw [Real.exp_add, hlog_eq]
          _ = α ^ 2 * Real.exp (α ^ 2 / 2) := by rw [Real.exp_log hpos_a2]
      have hhalf : (1 / 2 : ℝ) * Real.exp (α ^ 2 - 1 / 2) <
          (1 / 2 : ℝ) * (α ^ 2 * Real.exp (α ^ 2 / 2)) :=
        mul_lt_mul_of_pos_left hexp (by norm_num)
      calc (1 / 2 : ℝ) * Real.exp (α ^ 2 - 1 / 2)
          < (1 / 2 : ℝ) * (α ^ 2 * Real.exp (α ^ 2 / 2)) := hhalf
        _ = α ^ 2 / 2 * Real.exp (α ^ 2 / 2) := by ring
    have h2 : lambertW0 y * Real.exp (lambertW0 y) < (α ^ 2 / 2) * Real.exp (α ^ 2 / 2) := by
      rwa [hw_eq]
    by_contra hge
    have hge' : α ^ 2 / 2 ≤ lambertW0 y := le_of_not_gt hge
    have hmono := strictMonoOn_mul_exp.monotoneOn
      (show (-1 : ℝ) ≤ α ^ 2 / 2 by nlinarith)
      (show (-1 : ℝ) ≤ lambertW0 y by linarith) hge'
    linarith
  have hrc_gt1 : 1 < rCrit α := by
    have : (1 : ℝ) < (rCrit α) ^ 2 := by linarith
    nlinarith
  have hrc_lt : rCrit α < α := by
    have : (rCrit α) ^ 2 < α ^ 2 := by linarith
    nlinarith
  have heq : 2 * Real.log (rCrit α) + (1 / 2 : ℝ) * (rCrit α) ^ 2 = α ^ 2 - 1 / 2 := by
    have hlog2 : 2 * Real.log (rCrit α) = Real.log (2 * lambertW0 y) := by
      rw [← hrc_sq, Real.log_pow]; push_cast; ring
    rw [hlog2, hrc_sq]
    have hprod : 2 * lambertW0 y * Real.exp (lambertW0 y) = Real.exp (α ^ 2 - 1 / 2) := by
      calc 2 * lambertW0 y * Real.exp (lambertW0 y)
          = 2 * (lambertW0 y * Real.exp (lambertW0 y)) := by ring
        _ = 2 * y := by rw [hw_eq]
        _ = Real.exp (α ^ 2 - 1 / 2) := by dsimp only [y]; ring
    have hlog_prod := congrArg Real.log hprod
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at hlog_prod
    linarith
  exact ⟨hrc_gt1, hrc_lt, heq⟩

/-- Uniqueness of the Regime-II critical radius `r_c(α) > 1` solving
`2 ln r + (1/2) r² = α² - 1/2`. -/
theorem exists_unique_rCrit {α : ℝ} (hα1 : 1 < α) (hα2 : α < alphaStar) :
    ∃! r : ℝ, 1 < r ∧ 2 * Real.log r + (1 / 2 : ℝ) * r ^ 2 = α ^ 2 - 1 / 2 := by
  obtain ⟨hrc1, _, hrc_eq⟩ := rCrit_spec hα1 hα2
  refine ⟨rCrit α, ⟨hrc1, hrc_eq⟩, fun r ⟨hr1, hreq⟩ => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlog : Real.log r < Real.log (rCrit α) :=
      Real.log_lt_log (lt_trans zero_lt_one hr1) hlt
    nlinarith
  · have hlog : Real.log (rCrit α) < Real.log r :=
      Real.log_lt_log (lt_trans zero_lt_one hrc1) hgt
    nlinarith

/-! ## Two-Regime Optimal Upper Bound (Eq. 3.12) -/

/-- The right-hand side integrand of Eq. (3.11) for dimensionless parameter `lhat = λ R_in² ≥ 0`:
`F(α, lhat) = (1 / (1 + 2 lhat)) ∫_1^α max(1/u² + lhat, 2 lhat) u du`. -/
def solenoidUpperBound (α lhat : ℝ) : ℝ :=
  (1 / (1 + 2 * lhat)) *
    ∫ u in (1 : ℝ)..α, max (1 / u ^ 2 + lhat) (2 * lhat) * u

/-- **Corollary 1(b) Upper Bound (Eq. 3.12):**
1. For `α ≥ α_*`, choosing `lhat = 0` gives `solenoidUpperBound α 0 = ln α`.
2. For `1 < α < α_*`, choosing `lhat = 1 / r_c(α)²` gives
   `solenoidUpperBound α (1 / r_c(α)²) = ln r_c(α) < ln α`. -/
theorem cor_1b_upper_bound {α : ℝ} (hα : 1 < α) :
    solenoidUpperBound α 0 = Real.log α ∧
    (α < alphaStar →
      solenoidUpperBound α (1 / (rCrit α) ^ 2) = Real.log (rCrit α) ∧
      Real.log (rCrit α) < Real.log α) := by
  constructor
  · unfold solenoidUpperBound
    simp only [mul_zero, add_zero, div_one, one_mul]
    have hcongr : Set.EqOn (fun u : ℝ => max (1 / u ^ 2) 0 * u) (fun u => u⁻¹) (Set.uIcc 1 α) := by
      intro u hu
      dsimp only
      rw [Set.uIcc_of_le hα.le] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
      rw [max_eq_left (by positivity : (0 : ℝ) ≤ 1 / u ^ 2)]
      field_simp [hu_pos.ne']
    rw [intervalIntegral.integral_congr hcongr,
      integral_inv_of_pos zero_lt_one (lt_trans zero_lt_one hα), div_one]
  · intro hlt
    obtain ⟨hrc1, hrca, hrc_eq⟩ := rCrit_spec hα hlt
    have hrc_pos : 0 < rCrit α := lt_trans zero_lt_one hrc1
    let rc := rCrit α
    let lhat := 1 / rc ^ 2
    have hsplit : ∫ u in (1 : ℝ)..α, max (1 / u ^ 2 + lhat) (2 * lhat) * u =
        (∫ u in (1 : ℝ)..rc, max (1 / u ^ 2 + lhat) (2 * lhat) * u) +
        (∫ u in rc..α, max (1 / u ^ 2 + lhat) (2 * lhat) * u) := by
      have hint : ∀ a b : ℝ, 1 ≤ a → a ≤ b →
          IntervalIntegrable (fun u : ℝ => max (1 / u ^ 2 + lhat) (2 * lhat) * u) volume a b := by
        intro a b ha hab
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hab]
        have hleft : ContinuousOn (fun u : ℝ => 1 / u ^ 2 + lhat) (Set.Icc a b) :=
          (continuousOn_const.div (continuousOn_pow 2) fun u hu => by
            have hu_pos : 0 < u := by linarith [hu.1]
            positivity).add continuousOn_const
        exact (hleft.sup continuousOn_const).mul continuousOn_id
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hint 1 rc (le_refl 1) hrc1.le) (hint rc α hrc1.le hrca.le)).symm
    have hI1 : ∫ u in (1 : ℝ)..rc, max (1 / u ^ 2 + lhat) (2 * lhat) * u =
        Real.log rc + lhat * (rc ^ 2 - 1) / 2 := by
      have hcongr : Set.EqOn (fun u : ℝ => max (1 / u ^ 2 + lhat) (2 * lhat) * u)
          (fun u => u⁻¹ + lhat * u) (Set.uIcc 1 rc) := by
        intro u hu
        dsimp only
        rw [Set.uIcc_of_le hrc1.le] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
        have hle : lhat ≤ 1 / u ^ 2 := by
          dsimp only [lhat]
          exact one_div_le_one_div_of_le (sq_pos_of_pos hu_pos)
            (sq_le_sq' (by linarith) hu.2)
        rw [max_eq_left (by linarith : 2 * lhat ≤ 1 / u ^ 2 + lhat)]
        field_simp [hu_pos.ne']
      rw [intervalIntegral.integral_congr hcongr]
      have h1 : IntervalIntegrable (fun u : ℝ => u⁻¹) volume 1 rc := by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hrc1.le]
        exact continuousOn_inv₀.mono fun u hu => ne_of_gt (by linarith [hu.1])
      have h2 : IntervalIntegrable (fun u : ℝ => lhat * u) volume 1 rc :=
        (continuous_const.mul continuous_id).intervalIntegrable _ _
      rw [intervalIntegral.integral_add h1 h2,
        integral_inv_of_pos zero_lt_one hrc_pos, div_one,
        intervalIntegral.integral_const_mul, integral_id]
      ring
    have hI2 : ∫ u in rc..α, max (1 / u ^ 2 + lhat) (2 * lhat) * u =
        lhat * (α ^ 2 - rc ^ 2) := by
      have hcongr : Set.EqOn (fun u : ℝ => max (1 / u ^ 2 + lhat) (2 * lhat) * u)
          (fun u => (2 * lhat) * u) (Set.uIcc rc α) := by
        intro u hu
        dsimp only
        rw [Set.uIcc_of_le hrca.le] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le hrc_pos hu.1
        have hle : 1 / u ^ 2 ≤ lhat := by
          dsimp only [lhat]
          exact one_div_le_one_div_of_le (sq_pos_of_pos hrc_pos)
            (sq_le_sq' (by linarith) hu.1)
        rw [max_eq_right (by linarith : 1 / u ^ 2 + lhat ≤ 2 * lhat)]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, integral_id]
      ring
    constructor
    · unfold solenoidUpperBound
      change (1 / (1 + 2 * lhat)) *
          (∫ u in (1 : ℝ)..α, max (1 / u ^ 2 + lhat) (2 * lhat) * u) = Real.log rc
      rw [hsplit, hI1, hI2]
      have hden : 1 + 2 * lhat ≠ 0 := by positivity
      have hnum : Real.log rc + lhat * (rc ^ 2 - 1) / 2 + lhat * (α ^ 2 - rc ^ 2) =
          (1 + 2 * lhat) * Real.log rc := by
        have hrc_eq' : 2 * α ^ 2 - rc ^ 2 - 1 = 4 * Real.log rc := by linarith [hrc_eq]
        dsimp only [lhat]
        have hstep : Real.log rc + 1 / rc ^ 2 * (rc ^ 2 - 1) / 2 + 1 / rc ^ 2 * (α ^ 2 - rc ^ 2) =
            Real.log rc + (2 * α ^ 2 - rc ^ 2 - 1) / (2 * rc ^ 2) := by
          field_simp [hrc_pos.ne']; ring
        rw [hstep, hrc_eq']
        field_simp [hrc_pos.ne']
        ring
      rw [hnum]
      field_simp [hden]
    · exact Real.log_lt_log hrc_pos hrca

/-- Closed-form evaluation of `solenoidUpperBound α lhat` across the three regimes of `lhat ≥ 0`. -/
private lemma solenoidUpperBound_region1 {α lhat : ℝ} (hα : 1 < α)
    (hl0 : 0 ≤ lhat) (hl1 : lhat ≤ 1 / α ^ 2) :
    solenoidUpperBound α lhat = (Real.log α + (lhat / 2) * (α ^ 2 - 1)) / (1 + 2 * lhat) := by
  unfold solenoidUpperBound
  have hcongr : Set.EqOn (fun u : ℝ => max (1 / u ^ 2 + lhat) (2 * lhat) * u)
      (fun u => u⁻¹ + lhat * u) (Set.uIcc 1 α) := by
    intro u hu
    dsimp only
    rw [Set.uIcc_of_le hα.le] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
    have hinv : lhat ≤ 1 / u ^ 2 :=
      hl1.trans (one_div_le_one_div_of_le (sq_pos_of_pos hu_pos)
        (sq_le_sq' (by linarith) hu.2))
    rw [max_eq_left (by linarith)]
    field_simp [hu_pos.ne']
  rw [intervalIntegral.integral_congr hcongr]
  have hint1 : IntervalIntegrable (fun u : ℝ => u⁻¹) volume 1 α :=
    intervalIntegral.intervalIntegrable_inv (fun u hu => by
      rw [Set.uIcc_of_le hα.le] at hu; exact ne_of_gt (lt_of_lt_of_le zero_lt_one hu.1)) continuousOn_id
  have hint2 : IntervalIntegrable (fun u : ℝ => lhat * u) volume 1 α :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint1 hint2,
    integral_inv_of_pos zero_lt_one (lt_trans zero_lt_one hα), div_one,
    intervalIntegral.integral_const_mul, integral_id]
  have hpos : 0 < 1 + 2 * lhat := by linarith
  field_simp [hpos.ne']

private lemma solenoidUpperBound_region2 {α r : ℝ} (_hα : 1 < α)
    (hr1 : 1 ≤ r) (hra : r ≤ α) :
    solenoidUpperBound α (1 / r ^ 2) =
      (r ^ 2 * Real.log r + α ^ 2 - (r ^ 2 + 1) / 2) / (r ^ 2 + 2) := by
  unfold solenoidUpperBound
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hcont : ContinuousOn (fun u : ℝ => max (1 / u ^ 2 + 1 / r ^ 2) (2 * (1 / r ^ 2)) * u)
      (Set.Icc 1 α) := by
    have h1 : ContinuousOn (fun u : ℝ => 1 / u ^ 2 + 1 / r ^ 2) (Set.Icc 1 α) :=
      (continuousOn_const.div (continuousOn_id.pow 2) fun (u : ℝ) (hu : u ∈ Set.Icc 1 α) =>
        ne_of_gt (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hu.1))).add continuousOn_const
    exact (h1.sup continuousOn_const).mul continuousOn_id
  have hint_l : IntervalIntegrable
      (fun u : ℝ => max (1 / u ^ 2 + 1 / r ^ 2) (2 * (1 / r ^ 2)) * u) volume 1 r :=
    (hcont.mono (by rw [Set.uIcc_of_le hr1]; exact Set.Icc_subset_Icc_right hra)).intervalIntegrable
  have hint_r : IntervalIntegrable
      (fun u : ℝ => max (1 / u ^ 2 + 1 / r ^ 2) (2 * (1 / r ^ 2)) * u) volume r α :=
    (hcont.mono (by rw [Set.uIcc_of_le hra]; exact Set.Icc_subset_Icc_left hr1)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_l hint_r]
  have h1_eq : ∫ u in (1 : ℝ)..r, max (1 / u ^ 2 + 1 / r ^ 2) (2 * (1 / r ^ 2)) * u =
      Real.log r + (r ^ 2 - 1) / (2 * r ^ 2) := by
    have hcongr : Set.EqOn (fun u : ℝ => max (1 / u ^ 2 + 1 / r ^ 2) (2 * (1 / r ^ 2)) * u)
        (fun u => u⁻¹ + (1 / r ^ 2) * u) (Set.uIcc 1 r) := by
      intro u hu
      dsimp only
      rw [Set.uIcc_of_le hr1] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
      have hinv : 1 / r ^ 2 ≤ 1 / u ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos hu_pos) (sq_le_sq' (by linarith) hu.2)
      rw [max_eq_left (by linarith)]
      field_simp [hu_pos.ne', hr_pos.ne']
    rw [intervalIntegral.integral_congr hcongr]
    have ha : IntervalIntegrable (fun u : ℝ => u⁻¹) volume 1 r :=
      intervalIntegral.intervalIntegrable_inv (fun u hu => by
        rw [Set.uIcc_of_le hr1] at hu; exact ne_of_gt (lt_of_lt_of_le zero_lt_one hu.1)) continuousOn_id
    have hb : IntervalIntegrable (fun u : ℝ => (1 / r ^ 2) * u) volume 1 r :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    rw [intervalIntegral.integral_add ha hb, integral_inv_of_pos zero_lt_one hr_pos, div_one,
      intervalIntegral.integral_const_mul, integral_id]
    field_simp [hr_pos.ne']
  have h2_eq : ∫ u in r..α, max (1 / u ^ 2 + 1 / r ^ 2) (2 * (1 / r ^ 2)) * u =
      (α ^ 2 - r ^ 2) / r ^ 2 := by
    have hcongr : Set.EqOn (fun u : ℝ => max (1 / u ^ 2 + 1 / r ^ 2) (2 * (1 / r ^ 2)) * u)
        (fun u => (2 / r ^ 2) * u) (Set.uIcc r α) := by
      intro u hu
      dsimp only
      rw [Set.uIcc_of_le hra] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le hr_pos hu.1
      have hinv : 1 / u ^ 2 ≤ 1 / r ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos hr_pos) (sq_le_sq' (by linarith) hu.1)
      rw [max_eq_right (by linarith)]
      ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, integral_id]
    field_simp [hr_pos.ne']
  rw [h1_eq, h2_eq]
  have hden : 0 < r ^ 2 + 2 := by positivity
  field_simp [hr_pos.ne', hden.ne']
  ring

private lemma solenoidUpperBound_region3 {α lhat : ℝ} (hα : 1 < α) (hl1 : 1 ≤ lhat) :
    solenoidUpperBound α lhat = lhat * (α ^ 2 - 1) / (1 + 2 * lhat) := by
  unfold solenoidUpperBound
  have hcongr : Set.EqOn (fun u : ℝ => max (1 / u ^ 2 + lhat) (2 * lhat) * u)
      (fun u => (2 * lhat) * u) (Set.uIcc 1 α) := by
    intro u hu
    dsimp only
    rw [Set.uIcc_of_le hα.le] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
    have hinv : 1 / u ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hu_pos)]; nlinarith [hu.1]
    rw [max_eq_right (by linarith)]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, integral_id]
  have hpos : 0 < 1 + 2 * lhat := by linarith
  field_simp [hpos.ne']

/-- **Global Optimality of Corollary 1(b) over all `lhat = λ R_in² ≥ 0`:**
1. In Regime I (`α ≥ α_*`), `solenoidUpperBound α lhat ≥ ln α` for EVERY `lhat ≥ 0` (attained at `0`).
2. In Regime II (`1 < α < α_*`), `solenoidUpperBound α lhat ≥ ln r_c(α)` for EVERY `lhat ≥ 0`
   (attained at `1 / r_c(α)²`). -/
theorem cor_1b_global_min {α : ℝ} (hα : 1 < α) :
    (alphaStar ≤ α → ∀ lhat : ℝ, 0 ≤ lhat → Real.log α ≤ solenoidUpperBound α lhat) ∧
    (α < alphaStar → ∀ lhat : ℝ, 0 ≤ lhat → Real.log (rCrit α) ≤ solenoidUpperBound α lhat) := by
  let G : ℝ → ℝ := fun r => (r ^ 2 * Real.log r + α ^ 2 - (r ^ 2 + 1) / 2) / (r ^ 2 + 2)
  have hG_deriv : ∀ r : ℝ, 0 < r →
      HasDerivAt G (2 * r * (2 * Real.log r + r ^ 2 / 2 - (α ^ 2 - 1 / 2)) / (r ^ 2 + 2) ^ 2) r := by
    intro r hr
    have hnum : HasDerivAt (fun t : ℝ => t ^ 2 * Real.log t + α ^ 2 - (t ^ 2 + 1) / 2)
        (2 * r * Real.log r) r := by
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2 * Real.log t) (2 * r * Real.log r + r) r := by
        convert (hasDerivAt_pow 2 r).mul (Real.hasDerivAt_log hr.ne') using 1
        field_simp [hr.ne']; ring
      have h2 : HasDerivAt (fun t : ℝ => (t ^ 2 + 1) / 2) r r := by
        convert ((hasDerivAt_pow 2 r).add_const (1 : ℝ)).div_const 2 using 1; ring
      convert (h1.add_const (α ^ 2)).sub h2 using 1; ring
    have hden : HasDerivAt (fun t : ℝ => t ^ 2 + 2) (2 * r) r := by
      convert (hasDerivAt_pow 2 r).add_const (2 : ℝ) using 1; ring
    have hq := hnum.div hden (by positivity : r ^ 2 + 2 ≠ 0)
    convert hq using 1; ring
  have hG_cont : ContinuousOn G (Set.Ici 1) := fun r hr =>
    (hG_deriv r (lt_of_lt_of_le zero_lt_one hr)).continuousAt.continuousWithinAt
  have hR3 : ∀ lhat : ℝ, 1 ≤ lhat → G 1 ≤ solenoidUpperBound α lhat := fun lhat hl1 => by
    rw [solenoidUpperBound_region3 hα hl1]
    dsimp only [G]
    rw [Real.log_one]
    have h1 : (1 / 3 : ℝ) ≤ lhat / (1 + 2 * lhat) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    have ha2 : 0 ≤ α ^ 2 - 1 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right h1 ha2
    linarith [show (1 ^ 2 * (0 : ℝ) + α ^ 2 - (1 ^ 2 + 1) / 2) / (1 ^ 2 + 2) = (1 / 3) * (α ^ 2 - 1) by ring,
      show lhat / (1 + 2 * lhat) * (α ^ 2 - 1) = lhat * (α ^ 2 - 1) / (1 + 2 * lhat) by ring]
  constructor
  · intro hge lhat hl0
    have hdef : 0 ≤ α ^ 2 - 1 - 4 * Real.log α := by
      have := (phaseDefect_sign hα).2 hge; linarith
    have hGa : Real.log α ≤ G α := by
      have h := solenoidUpperBound_region1 hα (by positivity : (0 : ℝ) ≤ 1 / α ^ 2) le_rfl
      rw [solenoidUpperBound_region2 hα hα.le le_rfl] at h
      dsimp only [G]
      rw [h, le_div_iff₀ (by positivity : 0 < 1 + 2 * (1 / α ^ 2))]
      have hmul : (1 + 2 * (1 / α ^ 2)) * Real.log α = Real.log α + (2 / α ^ 2) * Real.log α := by ring
      have hterm : (1 / α ^ 2 / 2) * (α ^ 2 - 1) ≥ (2 / α ^ 2) * Real.log α := by
        have hpos : 0 < α ^ 2 := by positivity
        have h1 : 4 * Real.log α ≤ α ^ 2 - 1 := by linarith
        have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * α ^ 2)
        have hl : 4 * Real.log α / (2 * α ^ 2) = (2 / α ^ 2) * Real.log α := by field_simp [hpos.ne']; ring
        have hr : (α ^ 2 - 1) / (2 * α ^ 2) = (1 / α ^ 2 / 2) * (α ^ 2 - 1) := by field_simp [hpos.ne']
        linarith
      linarith
    have hG_anti : AntitoneOn G (Set.Icc 1 α) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 1 α) (hG_cont.mono (fun x hx => hx.1))
        (fun x hx => by
          rw [interior_Icc] at hx
          exact (hG_deriv x (lt_trans zero_lt_one hx.1)).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      rw [interior_Icc] at hx
      have hx_pos : 0 < x := lt_trans zero_lt_one hx.1
      rw [(hG_deriv x hx_pos).deriv]
      have hlog_le : Real.log x ≤ Real.log α := Real.log_le_log hx_pos hx.2.le
      have hx2_le : x ^ 2 ≤ α ^ 2 := sq_le_sq' (by linarith) hx.2.le
      have hnum_le : 2 * Real.log x + x ^ 2 / 2 - (α ^ 2 - 1 / 2) ≤ 0 := by linarith
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hnum_le) (by positivity)
    by_cases h1 : lhat ≤ 1 / α ^ 2
    · rw [solenoidUpperBound_region1 hα hl0 h1, le_div_iff₀ (by linarith)]
      nlinarith
    · by_cases h2 : lhat ≤ 1
      · have hl_pos : 0 < lhat := lt_trans (by positivity : (0 : ℝ) < 1 / α ^ 2) (lt_of_not_ge h1)
        let r := 1 / Real.sqrt lhat
        have hr1 : 1 ≤ r := by
          dsimp only [r]; rw [le_div_iff₀ (Real.sqrt_pos.mpr hl_pos), one_mul]
          exact Real.sqrt_le_one.mpr h2
        have hra : r ≤ α := by
          dsimp only [r]; rw [div_le_iff₀ (Real.sqrt_pos.mpr hl_pos)]
          have hsq : 1 / α < Real.sqrt lhat := by
            have : (1 / α) ^ 2 < lhat := by
              rw [one_div_pow]; exact lt_of_not_ge h1
            exact (Real.lt_sqrt (by positivity)).mpr this
          have hmul := mul_le_mul_of_nonneg_left hsq.le (lt_trans zero_lt_one hα).le
          rwa [mul_one_div_cancel (lt_trans zero_lt_one hα).ne'] at hmul
        have hl_eq : lhat = 1 / r ^ 2 := by
          dsimp only [r]; rw [one_div_pow, one_div_one_div, Real.sq_sqrt hl_pos.le]
        rw [hl_eq, solenoidUpperBound_region2 hα hr1 hra]
        exact hGa.trans (hG_anti ⟨hr1, hra⟩ ⟨hα.le, le_rfl⟩ hra)
      · have hl1 : 1 ≤ lhat := le_of_not_ge h2
        exact hGa.trans ((hG_anti ⟨le_rfl, hα.le⟩ ⟨hα.le, le_rfl⟩ hα.le).trans (hR3 lhat hl1))
  · intro hlt lhat hl0
    obtain ⟨hrc1, hrca, hrc_eq⟩ := rCrit_spec hα hlt
    have hrc_pos : 0 < rCrit α := lt_trans zero_lt_one hrc1
    have hG_rc : G (rCrit α) = Real.log (rCrit α) := by
      dsimp only [G]
      rw [← solenoidUpperBound_region2 hα hrc1.le hrca.le, ((cor_1b_upper_bound hα).2 hlt).1]
    have hG_anti : AntitoneOn G (Set.Icc 1 (rCrit α)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 1 (rCrit α))
        (hG_cont.mono (fun x hx => hx.1))
        (fun x hx => by
          rw [interior_Icc] at hx
          exact (hG_deriv x (lt_trans zero_lt_one hx.1)).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      rw [interior_Icc] at hx
      have hx_pos : 0 < x := lt_trans zero_lt_one hx.1
      rw [(hG_deriv x hx_pos).deriv]
      have hlog_le : Real.log x ≤ Real.log (rCrit α) := Real.log_le_log hx_pos hx.2.le
      have hx2_le : x ^ 2 ≤ (rCrit α) ^ 2 := sq_le_sq' (by linarith) hx.2.le
      have hnum_le : 2 * Real.log x + x ^ 2 / 2 - (α ^ 2 - 1 / 2) ≤ 0 := by linarith
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hnum_le) (by positivity)
    have hG_mono : MonotoneOn G (Set.Icc (rCrit α) α) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc (rCrit α) α)
        (hG_cont.mono (fun x hx => le_trans hrc1.le hx.1))
        (fun x hx => by
          rw [interior_Icc] at hx
          exact (hG_deriv x (lt_trans hrc_pos hx.1)).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      rw [interior_Icc] at hx
      have hx_pos : 0 < x := lt_trans hrc_pos hx.1
      rw [(hG_deriv x hx_pos).deriv]
      have hlog_ge : Real.log (rCrit α) ≤ Real.log x := Real.log_le_log hrc_pos hx.1.le
      have hx2_ge : (rCrit α) ^ 2 ≤ x ^ 2 := sq_le_sq' (by linarith) hx.1.le
      have hnum_ge : 0 ≤ 2 * Real.log x + x ^ 2 / 2 - (α ^ 2 - 1 / 2) := by linarith
      exact div_nonneg (mul_nonneg (by positivity) hnum_ge) (by positivity)
    have hG_ge : ∀ r : ℝ, 1 ≤ r → r ≤ α → Real.log (rCrit α) ≤ G r := fun r hr1 hra => by
      rw [← hG_rc]
      by_cases hle : r ≤ rCrit α
      · exact hG_anti ⟨hr1, hle⟩ ⟨hrc1.le, le_rfl⟩ hle
      · exact hG_mono ⟨le_rfl, hrca.le⟩ ⟨le_of_not_ge hle, hra⟩ (le_of_not_ge hle)
    by_cases h1 : lhat ≤ 1 / α ^ 2
    · have hdef : α ^ 2 - 1 < 4 * Real.log α := (phaseDefect_sign hα).1 hlt
      have hstep : G α ≤ solenoidUpperBound α lhat := by
        have hGa_eq := solenoidUpperBound_region1 hα (by positivity : (0 : ℝ) ≤ 1 / α ^ 2) le_rfl
        rw [solenoidUpperBound_region2 hα hα.le le_rfl] at hGa_eq
        dsimp only [G]
        rw [hGa_eq, solenoidUpperBound_region1 hα hl0 h1]
        rw [div_le_div_iff₀ (by positivity) (by linarith)]
        have hdiff : 0 ≤ (1 / α ^ 2 - lhat) * (2 * Real.log α - (α ^ 2 - 1) / 2) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      exact (hG_ge α hα.le le_rfl).trans hstep
    · by_cases h2 : lhat ≤ 1
      · have hl_pos : 0 < lhat := lt_trans (by positivity : (0 : ℝ) < 1 / α ^ 2) (lt_of_not_ge h1)
        let r := 1 / Real.sqrt lhat
        have hr1 : 1 ≤ r := by
          dsimp only [r]; rw [le_div_iff₀ (Real.sqrt_pos.mpr hl_pos), one_mul]
          exact Real.sqrt_le_one.mpr h2
        have hra : r ≤ α := by
          dsimp only [r]; rw [div_le_iff₀ (Real.sqrt_pos.mpr hl_pos)]
          have hsq : 1 / α < Real.sqrt lhat := by
            have : (1 / α) ^ 2 < lhat := by
              rw [one_div_pow]; exact lt_of_not_ge h1
            exact (Real.lt_sqrt (by positivity)).mpr this
          have hmul := mul_le_mul_of_nonneg_left hsq.le (lt_trans zero_lt_one hα).le
          rwa [mul_one_div_cancel (lt_trans zero_lt_one hα).ne'] at hmul
        have hl_eq : lhat = 1 / r ^ 2 := by
          dsimp only [r]; rw [one_div_pow, one_div_one_div, Real.sq_sqrt hl_pos.le]
        rw [hl_eq, solenoidUpperBound_region2 hα hr1 hra]
        exact hG_ge r hr1 hra
      · have hl1 : 1 ≤ lhat := le_of_not_ge h2
        exact (hG_ge 1 le_rfl hα.le).trans (hR3 lhat hl1)

/-! ## Zero Duality Gap: Exact 1D Bulk Tresca Stress Profiles (Regimes I & II) -/

private lemma hasDerivAt_log_const_div {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) :
    HasDerivAt (fun t : ℝ => Real.log (c / t)) (-(1 / ρ)) ρ := by
  have hdiv : HasDerivAt (fun t : ℝ => c / t) (-c / ρ ^ 2) ρ := by
    convert (hasDerivAt_const ρ c).div (hasDerivAt_id' ρ) hρ.ne' using 1; ring
  have hlog := hdiv.log (div_pos hc hρ).ne'
  convert hlog using 1
  field_simp [hρ.ne', hc.ne']

/-- **Corollary 1(b) Zero Duality Gap in Regime I (`α ≥ α_*`):**
The explicit 1D bulk Tresca stress profile `(σ_{ρρ}, σ_{φφ}, σ_{zz})` on `[R_in, α R_in]`
satisfies global Tresca yield, exact radial equilibrium, traction-free outer boundary,
bore pressure `σ_Y ln α`, and exact net axial pinch balance. -/
theorem cor_1b_regime1_attainment {R_in α σY : ℝ} (hR : 0 < R_in) (hα : alphaStar ≤ α)
    (hσY : 0 ≤ σY) :
    let R_out := α * R_in
    let s := (1 / 2 : ℝ) - 2 * Real.log α / (α ^ 2 - 1)
    let σρ : ℝ → ℝ := fun ρ => -σY * Real.log (R_out / ρ)
    let σφ : ℝ → ℝ := fun ρ => σρ ρ + σY
    let σz : ℝ → ℝ := fun ρ => σρ ρ + s * σY
    (∀ ρ ∈ Set.Icc R_in R_out, σρ ρ ≤ σz ρ ∧ σz ρ ≤ σφ ρ ∧ σφ ρ - σρ ρ = σY) ∧
    (∀ ρ ∈ Set.Ioo R_in R_out, HasDerivAt σρ ((σφ ρ - σρ ρ) / ρ) ρ) ∧
    (σρ R_out = 0 ∧ -σρ R_in = σY * Real.log α) ∧
    (-∫ ρ in R_in..R_out, σz ρ * (2 * Real.pi * ρ) =
      Real.pi * R_in ^ 2 * (σY * Real.log α)) := by
  have hα1 : 1 < α := lt_of_lt_of_le alphaStar_gt_one hα
  have hα2_pos : 0 < α ^ 2 - 1 := by nlinarith
  have hdef : 4 * Real.log α ≤ α ^ 2 - 1 := (phaseDefect_sign hα1).2 hα
  have hlog_pos : 0 < Real.log α := Real.log_pos hα1
  dsimp only
  have hs_ge : 0 ≤ (1 / 2 : ℝ) - 2 * Real.log α / (α ^ 2 - 1) := by
    have : 2 * Real.log α / (α ^ 2 - 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ hα2_pos]; linarith
    linarith
  have hs_le : (1 / 2 : ℝ) - 2 * Real.log α / (α ^ 2 - 1) ≤ 1 := by
    have : 0 ≤ 2 * Real.log α / (α ^ 2 - 1) := by positivity
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ρ _
    refine ⟨?_, ?_, by ring⟩ <;> nlinarith
  · intro ρ hρ
    have hρ_pos : 0 < ρ := lt_trans hR hρ.1
    have hRout_pos : 0 < α * R_in := by positivity
    convert (hasDerivAt_log_const_div hRout_pos hρ_pos).const_mul (-σY) using 1
    ring
  · constructor
    · rw [div_self (by positivity), Real.log_one, mul_zero]
    · rw [mul_div_cancel_right₀ α hR.ne']; ring
  · let R_out := α * R_in
    have hRout_pos : 0 < R_out := by positivity
    let s := (1 / 2 : ℝ) - 2 * Real.log α / (α ^ 2 - 1)
    let F : ℝ → ℝ := fun ρ =>
      Real.pi * ρ ^ 2 * (-σY * Real.log (R_out / ρ) - (1 / 2 : ℝ) * σY + s * σY)
    have hF : ∀ ρ ∈ Set.uIcc R_in R_out,
        HasDerivAt F ((-σY * Real.log (R_out / ρ) + s * σY) * (2 * Real.pi * ρ)) ρ := by
      intro ρ hρ
      rw [Set.uIcc_of_le (by nlinarith : R_in ≤ R_out)] at hρ
      have hρ_pos : 0 < ρ := lt_of_lt_of_le hR hρ.1
      have h1 : HasDerivAt (fun t : ℝ => Real.pi * t ^ 2) (2 * Real.pi * ρ) ρ := by
        convert (hasDerivAt_pow 2 ρ).const_mul Real.pi using 1; ring
      have h2 : HasDerivAt (fun t : ℝ => -σY * Real.log (R_out / t) - (1 / 2 : ℝ) * σY + s * σY)
          (σY / ρ) ρ := by
        convert (((hasDerivAt_log_const_div hRout_pos hρ_pos).const_mul (-σY)).sub_const
          ((1 / 2 : ℝ) * σY)).add_const (s * σY) using 1
        ring
      convert h1.mul h2 using 1
      field_simp [hρ_pos.ne']
      ring
    have hint : IntervalIntegrable
        (fun ρ => (-σY * Real.log (R_out / ρ) + s * σY) * (2 * Real.pi * ρ)) volume R_in R_out := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (by nlinarith : R_in ≤ R_out)]
      refine ((continuousOn_const.mul ?_).add continuousOn_const).mul
        (continuousOn_const.mul continuousOn_id)
      refine Real.continuousOn_log.comp (continuousOn_const.div continuousOn_id fun ρ hρ =>
        ne_of_gt (lt_of_lt_of_le hR hρ.1)) fun ρ hρ =>
        ne_of_gt (div_pos hRout_pos (lt_of_lt_of_le hR hρ.1))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
    dsimp only [F, R_out, s]
    rw [div_self hRout_pos.ne', Real.log_one, mul_div_cancel_right₀ α hR.ne']
    field_simp [hα2_pos.ne']
    ring

/-- **Corollary 1(b) Zero Duality Gap in Regime II (`1 < α < α_*`):**
The explicit two-zone 1D bulk Tresca stress profile (inner hoop-tension core `[R_in, r_c R_in]`
plus outer axial-compression jacket `(r_c R_in, α R_in]`) satisfies exact Tresca yield,
radial equilibrium, interface continuity `σ_{ρρ}(r_c R_in) = 0`, bore pressure `σ_Y ln r_c(α)`,
and exact net axial pinch balance. -/
theorem cor_1b_regime2_attainment {R_in α σY : ℝ} (hR : 0 < R_in)
    (hα1 : 1 < α) (hα2 : α < alphaStar) (hσY : 0 ≤ σY) :
    let rc := rCrit α
    let R_c := rc * R_in
    let R_out := α * R_in
    let σρ_in : ℝ → ℝ := fun ρ => -σY * Real.log (R_c / ρ)
    let σφ_in : ℝ → ℝ := fun ρ => σρ_in ρ + σY
    let σz_in : ℝ → ℝ := σρ_in
    let σρ_out : ℝ → ℝ := fun _ => 0
    let σφ_out : ℝ → ℝ := fun _ => 0
    let σz_out : ℝ → ℝ := fun _ => -σY
    (∀ ρ ∈ Set.Icc R_in R_c, σρ_in ρ = σz_in ρ ∧ σφ_in ρ - σρ_in ρ = σY) ∧
    (∀ ρ ∈ Set.Ioo R_in R_c, HasDerivAt σρ_in ((σφ_in ρ - σρ_in ρ) / ρ) ρ) ∧
    (∀ ρ ∈ Set.Icc R_c R_out, σz_out ρ ≤ σρ_out ρ ∧ σρ_out ρ = σφ_out ρ ∧
      σφ_out ρ - σz_out ρ = σY) ∧
    (∀ ρ ∈ Set.Ioo R_c R_out, HasDerivAt σρ_out ((σφ_out ρ - σρ_out ρ) / ρ) ρ) ∧
    (σρ_in R_c = σρ_out R_c ∧ σρ_in R_c = 0 ∧ -σρ_in R_in = σY * Real.log rc) ∧
    (-(∫ ρ in R_in..R_c, σz_in ρ * (2 * Real.pi * ρ))
      - (∫ ρ in R_c..R_out, σz_out ρ * (2 * Real.pi * ρ)) =
      Real.pi * R_in ^ 2 * (σY * Real.log rc)) := by
  obtain ⟨hrc1, hrca, hrc_eq⟩ := rCrit_spec hα1 hα2
  have hrc_pos : 0 < rCrit α := lt_trans zero_lt_one hrc1
  dsimp only
  let rc := rCrit α
  let R_c := rc * R_in
  let R_out := α * R_in
  have hRc_pos : 0 < R_c := by positivity
  refine ⟨fun ρ _ => ⟨rfl, by ring⟩, ?_, fun _ _ => ⟨by linarith, rfl, by ring⟩,
    fun ρ _ => by simpa using hasDerivAt_const ρ (0 : ℝ), ?_, ?_⟩
  · intro ρ hρ
    have hρ_pos : 0 < ρ := lt_trans hR hρ.1
    convert (hasDerivAt_log_const_div hRc_pos hρ_pos).const_mul (-σY) using 1
    ring
  · refine ⟨?_, ?_, ?_⟩
    · rw [div_self hRc_pos.ne', Real.log_one, mul_zero]
    · rw [div_self hRc_pos.ne', Real.log_one, mul_zero]
    · rw [mul_div_cancel_right₀ rc hR.ne']; ring
  · let F : ℝ → ℝ := fun ρ => Real.pi * ρ ^ 2 * (-σY * Real.log (R_c / ρ) - (1 / 2 : ℝ) * σY)
    have hF : ∀ ρ ∈ Set.uIcc R_in R_c,
        HasDerivAt F ((-σY * Real.log (R_c / ρ)) * (2 * Real.pi * ρ)) ρ := by
      intro ρ hρ
      rw [Set.uIcc_of_le (by nlinarith : R_in ≤ R_c)] at hρ
      have hρ_pos : 0 < ρ := lt_of_lt_of_le hR hρ.1
      have h1 : HasDerivAt (fun t : ℝ => Real.pi * t ^ 2) (2 * Real.pi * ρ) ρ := by
        convert (hasDerivAt_pow 2 ρ).const_mul Real.pi using 1; ring
      have h2 : HasDerivAt (fun t : ℝ => -σY * Real.log (R_c / t) - (1 / 2 : ℝ) * σY) (σY / ρ) ρ := by
        convert ((hasDerivAt_log_const_div hRc_pos hρ_pos).const_mul (-σY)).sub_const
          ((1 / 2 : ℝ) * σY) using 1
        ring
      convert h1.mul h2 using 1
      field_simp [hρ_pos.ne']
      ring
    have hint1 : IntervalIntegrable (fun ρ => (-σY * Real.log (R_c / ρ)) * (2 * Real.pi * ρ))
        volume R_in R_c := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (by nlinarith : R_in ≤ R_c)]
      refine (continuousOn_const.mul ?_).mul (continuousOn_const.mul continuousOn_id)
      refine Real.continuousOn_log.comp (continuousOn_const.div continuousOn_id fun ρ hρ =>
        ne_of_gt (lt_of_lt_of_le hR hρ.1)) fun ρ hρ =>
        ne_of_gt (div_pos hRc_pos (lt_of_lt_of_le hR hρ.1))
    have hI1 : ∫ ρ in R_in..R_c, (-σY * Real.log (R_c / ρ)) * (2 * Real.pi * ρ) =
        F R_c - F R_in := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint1
    have hI2 : ∫ ρ in R_c..R_out, (-σY) * (2 * Real.pi * ρ) =
        -σY * Real.pi * (R_out ^ 2 - R_c ^ 2) := by
      have hrew : (fun ρ => (-σY) * (2 * Real.pi * ρ)) = fun ρ => (-σY * (2 * Real.pi)) * ρ := by
        ext ρ; ring
      rw [hrew, intervalIntegral.integral_const_mul, integral_id]
      ring
    rw [hI1, hI2]
    dsimp only [F, R_c, R_out]
    rw [div_self hRc_pos.ne', Real.log_one, mul_div_cancel_right₀ rc hR.ne']
    have hrc_eq' : 2 * Real.log rc + (1 / 2 : ℝ) * rc ^ 2 = α ^ 2 - 1 / 2 := hrc_eq
    have hscale : Real.pi * R_in ^ 2 * σY * (2 * Real.log rc + (1 / 2 : ℝ) * rc ^ 2) =
        Real.pi * R_in ^ 2 * σY * (α ^ 2 - 1 / 2) := by rw [hrc_eq']
    linarith

end MagnetStrength
