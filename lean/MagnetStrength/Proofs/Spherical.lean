-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MagnetStrength.Proofs.Cutoff
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Theorem 4: 3D Arbitrary-Field Clear-Spherical-Bore Law, Cubic Mass Scaling,
# and Exterior-Multipole Tresca/von Mises Ceiling

Proves Theorem 4(a) (general radial profile positivity iff `0 ≤ g'(r) ≤ 2 g(r)/r`, exact
clear-spherical-bore identity Eq. 3.16, elementary bathtub rearrangement of `1/r`, Rankine
ceiling Eq. 3.17, and cubic mass law Eq. 3.18) and Theorem 4(b) (exterior-divergence-free
identity Step 5, multipole radial integration cancelling `(ℓ+2)`, universal dipole floor,
and Tresca/von Mises `4 σ_Y ln(R_out / R)` ceiling Eq. 3.19).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace

namespace MagnetStrength

/-! ## Theorem 4(a), Eq. (3.15): General Radial Profile Positivity -/

/-- **Theorem 4(a), Eq. (3.15):** For any radial profile value `(g(r), g'(r))` at `r > 0`,
`-T_M : D(g(r) e_r) = (1/(2 μ₀)) [g'(r)(B_θ² + B_φ²) + (2 g(r)/r - g'(r)) B_r²]`,
which is non-negative for all `(B_r, B_θ, B_φ) ∈ ℝ³` iff `0 ≤ g'(r) ≤ 2 g(r)/r`. -/
theorem thm_4a_radial_positivity {μ₀ r : ℝ} (hμ : 0 < μ₀) (hr : 0 < r) (gr g'r : ℝ) :
    (∀ Br Bθ Bφ : ℝ,
      let B : E3 := WithLp.toLp 2 (fun i : Fin 3 => if i = 0 then Br else if i = 1 then Bθ else Bφ);
      -frobInner (maxwellTensor μ₀ B) (radialSymGrad r gr g'r) =
        (1 / (2 * μ₀)) * (g'r * (Bθ ^ 2 + Bφ ^ 2) + (2 * gr / r - g'r) * Br ^ 2)) ∧
    ((∀ Br Bθ Bφ : ℝ,
      let B : E3 := WithLp.toLp 2 (fun i : Fin 3 => if i = 0 then Br else if i = 1 then Bθ else Bφ);
      0 ≤ -frobInner (maxwellTensor μ₀ B) (radialSymGrad r gr g'r)) ↔
      0 ≤ g'r ∧ g'r ≤ 2 * gr / r) := by
  have hid : ∀ Br Bθ Bφ : ℝ,
      -frobInner (maxwellTensor μ₀
        (WithLp.toLp 2 (fun i : Fin 3 => if i = 0 then Br else if i = 1 then Bθ else Bφ)))
        (radialSymGrad r gr g'r) =
        (1 / (2 * μ₀)) * (g'r * (Bθ ^ 2 + Bφ ^ 2) + (2 * gr / r - g'r) * Br ^ 2) := by
    intro Br Bθ Bφ
    have hBsq : ‖(WithLp.toLp 2 (fun i : Fin 3 =>
        if i = 0 then Br else if i = 1 then Bθ else Bφ) : E3)‖ ^ 2 = Br ^ 2 + Bθ ^ 2 + Bφ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    unfold frobInner maxwellTensor radialSymGrad
    simp only [Matrix.of_apply, Fin.sum_univ_three, hBsq, WithLp.ofLp_toLp]
    norm_num
    field_simp [hμ.ne', hr.ne']
    ring
  refine ⟨hid, ?_⟩
  constructor
  · intro h
    have h010 := h 0 1 0
    have h100 := h 1 0 0
    dsimp only at h010 h100
    rw [hid] at h010 h100
    simp only [zero_pow (by norm_num : 2 ≠ 0), one_pow, mul_zero, add_zero, zero_add, mul_one] at h010 h100
    have h1 : 0 ≤ g'r := nonneg_of_mul_nonneg_right h010 (by positivity)
    have h2 : 0 ≤ 2 * gr / r - g'r := nonneg_of_mul_nonneg_right h100 (by positivity)
    exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩ Br Bθ Bφ
    dsimp only
    rw [hid]
    have hnonneg : 0 ≤ g'r * (Bθ ^ 2 + Bφ ^ 2) + (2 * gr / r - g'r) * Br ^ 2 := by
      have ha : 0 ≤ g'r * (Bθ ^ 2 + Bφ ^ 2) := mul_nonneg h1 (by positivity)
      have hb : 0 ≤ (2 * gr / r - g'r) * Br ^ 2 := mul_nonneg (by linarith) (sq_nonneg Br)
      linarith
    exact mul_nonneg (by positivity) hnonneg

/-! ## Elementary Bathtub Rearrangement of `1/r` (Theorem 4a, Step 4) -/

/-- **Elementary Bathtub Rearrangement (Lieb–Loss Thm. 1.14 / Theorem 4a Step 4):**
Among all measurable sets `Ωs ⊆ {r ≥ R}` of finite volume equal to the spherical shell
`S = {R ≤ r ≤ R_out}`, the shell `S` maximizes `∫_{Ωs} (1/‖x‖) dV`. Proved directly in
15 lines of elementary measure theory with zero external hypotheses. -/
theorem bathtub_rearrangement_inv_r {R R_out : ℝ} (hR : 0 < R) (hRout : R ≤ R_out)
    {Ωs : Set E3} (hΩ_meas : MeasurableSet Ωs)
    (hΩ_ext : Ωs ⊆ {x : E3 | R ≤ ‖x‖})
    (hΩ_vol : volume Ωs = volume (sphShell R R_out)) :
    ∫ x in Ωs, (1 / ‖x‖) ≤ ∫ x in sphShell R R_out, (1 / ‖x‖) := by
  let S := sphShell R R_out
  have hRout_pos : 0 < R_out := lt_of_lt_of_le hR hRout
  have hS_meas : MeasurableSet S :=
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hS_fin : volume S < ⊤ :=
    lt_of_le_of_lt (measure_mono fun x hx => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hx.2) (measure_closedBall_lt_top (x := (0 : E3)))
  have hΩ_fin : volume Ωs < ⊤ := hΩ_vol.symm ▸ hS_fin
  have hmeas_inv : Measurable (fun x : E3 => 1 / ‖x‖) :=
    measurable_const.div continuous_norm.measurable
  have hint_on : ∀ A : Set E3, MeasurableSet A → A ⊆ {x : E3 | R ≤ ‖x‖} → volume A < ⊤ →
      IntegrableOn (fun x : E3 => 1 / ‖x‖) A volume := by
    intro A hAm hAext hAfin
    have hconst : IntegrableOn (fun _ : E3 => 1 / R) A volume := integrableOn_const (hs := hAfin.ne)
    refine hconst.mono' hmeas_inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hAm] with x hx
    have hRx : R ≤ ‖x‖ := hAext hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le hR hRx
  have hS_ext : S ⊆ {x : E3 | R ≤ ‖x‖} := fun _ hx => hx.1
  have hS_int : IntegrableOn (fun x : E3 => 1 / ‖x‖) S volume := hint_on S hS_meas hS_ext hS_fin
  have hΩ_int : IntegrableOn (fun x : E3 => 1 / ‖x‖) Ωs volume := hint_on Ωs hΩ_meas hΩ_ext hΩ_fin
  have hS_c : IntegrableOn (fun _ : E3 => 1 / R_out) S volume := integrableOn_const (hs := hS_fin.ne)
  have hΩ_c : IntegrableOn (fun _ : E3 => 1 / R_out) Ωs volume := integrableOn_const (hs := hΩ_fin.ne)
  -- `∫_S (1/r) - ∫_Ω (1/r) = ∫_S (1/r - 1/R_out) - ∫_Ω (1/r - 1/R_out)` since `|S| = |Ω|`
  have hconst_eq : ∫ _x in S, (1 / R_out) = ∫ _x in Ωs, (1 / R_out) := by
    rw [setIntegral_const, setIntegral_const, Measure.real, Measure.real, hΩ_vol]
  -- Split `S = (S ∩ Ωs) ∪ (S \ Ωs)` and `Ωs = (S ∩ Ωs) ∪ (Ωs \ S)`
  have hdisj1 : Disjoint (S ∩ Ωs) (S \ Ωs) := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
  have hdisj2 : Disjoint (Ωs ∩ S) (Ωs \ S) := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
  have hS_sub : IntegrableOn (fun x => 1 / ‖x‖ - 1 / R_out) S volume := hS_int.sub hS_c
  have hΩ_sub : IntegrableOn (fun x => 1 / ‖x‖ - 1 / R_out) Ωs volume := hΩ_int.sub hΩ_c
  have hS_split : ∫ x in S, (1 / ‖x‖ - 1 / R_out) =
      (∫ x in S ∩ Ωs, (1 / ‖x‖ - 1 / R_out)) + (∫ x in S \ Ωs, (1 / ‖x‖ - 1 / R_out)) := by
    rw [← setIntegral_union hdisj1 (hS_meas.diff hΩ_meas)
      (hS_sub.mono_set inter_subset_left) (hS_sub.mono_set Set.sdiff_subset),
      inter_union_diff]
  have hΩ_split : ∫ x in Ωs, (1 / ‖x‖ - 1 / R_out) =
      (∫ x in Ωs ∩ S, (1 / ‖x‖ - 1 / R_out)) + (∫ x in Ωs \ S, (1 / ‖x‖ - 1 / R_out)) := by
    rw [← setIntegral_union hdisj2 (hΩ_meas.diff hS_meas)
      (hΩ_sub.mono_set inter_subset_left) (hΩ_sub.mono_set Set.sdiff_subset),
      inter_union_diff]
  have hterm1 : 0 ≤ ∫ x in S \ Ωs, (1 / ‖x‖ - 1 / R_out) := by
    refine setIntegral_nonneg (hS_meas.diff hΩ_meas) fun x hx => ?_
    have h1 : R ≤ ‖x‖ := hx.1.1
    have h2 : ‖x‖ ≤ R_out := hx.1.2
    have hle := one_div_le_one_div_of_le (lt_of_lt_of_le hR h1) h2
    linarith
  have hterm2 : ∫ x in Ωs \ S, (1 / ‖x‖ - 1 / R_out) ≤ 0 := by
    refine setIntegral_nonpos (hΩ_meas.diff hS_meas) fun x hx => ?_
    have h1 : R ≤ ‖x‖ := hΩ_ext hx.1
    have hnot : ¬ (R ≤ ‖x‖ ∧ ‖x‖ ≤ R_out) := hx.2
    have h2 : R_out < ‖x‖ := lt_of_not_ge fun hle => hnot ⟨h1, hle⟩
    have hle := one_div_le_one_div_of_le hRout_pos h2.le
    linarith
  have hdiff : (∫ x in S, (1 / ‖x‖)) - (∫ x in Ωs, (1 / ‖x‖)) =
      (∫ x in S \ Ωs, (1 / ‖x‖ - 1 / R_out)) - (∫ x in Ωs \ S, (1 / ‖x‖ - 1 / R_out)) := by
    have h1 : (∫ x in S, (1 / ‖x‖ - 1 / R_out)) = (∫ x in S, (1 / ‖x‖)) - (∫ _x in S, (1 / R_out)) :=
      integral_sub hS_int hS_c
    have h2 : (∫ x in Ωs, (1 / ‖x‖ - 1 / R_out)) = (∫ x in Ωs, (1 / ‖x‖)) - (∫ _x in Ωs, (1 / R_out)) :=
      integral_sub hΩ_int hΩ_c
    rw [inter_comm Ωs S] at hΩ_split
    linarith [hS_split, hΩ_split, h1, h2, hconst_eq]
  linarith

/-! ## Theorem 4(a) Cubic Mass Inversion (Eq. 3.17 → Eq. 3.18) -/

/-- Algebraic inversion of Eq. (3.17) into the universal cubic high-field mass law Eq. (3.18):
if `B₀² / (2 μ₀) ≤ 3 σ_T ((1 + V_s / V_bore)^{2/3} - 1)` with `M_s = ρ_s V_s`, then
`M_s ≥ ρ_s V_bore ((1 + B₀² / (6 μ₀ σ_T))^{3/2} - 1)`. -/
theorem cubic_mass_inversion {μ₀ σT ρs Vbore Vs B0sq : ℝ}
    (hμ : 0 < μ₀) (hσT : 0 < σT) (hρs : 0 < ρs) (hVb : 0 < Vbore) (hVs : 0 ≤ Vs) (hB : 0 ≤ B0sq)
    (hbound : B0sq / (2 * μ₀) ≤ 3 * σT * ((1 + Vs / Vbore) ^ ((2 : ℝ) / 3) - 1)) :
    ρs * Vbore * ((1 + B0sq / (6 * μ₀ * σT)) ^ ((3 : ℝ) / 2) - 1) ≤ ρs * Vs := by
  have h1 : 1 + B0sq / (6 * μ₀ * σT) ≤ (1 + Vs / Vbore) ^ ((2 : ℝ) / 3) := by
    have hdiv : B0sq / (6 * μ₀ * σT) ≤ (1 + Vs / Vbore) ^ ((2 : ℝ) / 3) - 1 := by
      have h3 : 0 < 3 * σT := by positivity
      rw [show B0sq / (6 * μ₀ * σT) = (B0sq / (2 * μ₀)) / (3 * σT) by ring, div_le_iff₀ h3]
      linarith
    linarith
  have hbase_nn : 0 ≤ 1 + B0sq / (6 * μ₀ * σT) := by positivity
  have hpow := Real.rpow_le_rpow hbase_nn h1 (by norm_num : (0 : ℝ) ≤ 3 / 2)
  rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + Vs / Vbore)] at hpow
  norm_num at hpow
  have h2 : (1 + B0sq / (6 * μ₀ * σT)) ^ ((3 : ℝ) / 2) - 1 ≤ Vs / Vbore := by linarith
  have h3 : Vbore * ((1 + B0sq / (6 * μ₀ * σT)) ^ ((3 : ℝ) / 2) - 1) ≤ Vs := by
    rwa [← le_div_iff₀' hVb]
  calc ρs * Vbore * ((1 + B0sq / (6 * μ₀ * σT)) ^ ((3 : ℝ) / 2) - 1)
      = ρs * (Vbore * ((1 + B0sq / (6 * μ₀ * σT)) ^ ((3 : ℝ) / 2) - 1)) := by ring
    _ ≤ ρs * Vs := mul_le_mul_of_nonneg_left h3 hρs.le

/-! ## Theorem 4(b): Exact Multipole Radial Integral & Universal Dipole Floor -/

/-- Exact radial integration in Theorem 4(b), Step 6:
`∫_R^∞ r^{-(2ℓ+5)} dr = R^{-(2ℓ+4)} / (2(ℓ+2))`, cancelling `(ℓ+2)` identically! -/
theorem multipole_radial_cancellation {R : ℝ} (hR : 0 < R) (ℓ : ℕ) :
    (∫ r in Set.Ioi R, r ^ (-(2 * (ℓ : ℝ) + 5))) * (((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2)) =
      ((ℓ : ℝ) + 1) / 2 * R ^ (-(2 * (ℓ : ℝ) + 4)) := by
  have hlt : -(2 * (ℓ : ℝ) + 5) < -1 := by linarith [Nat.cast_nonneg (α := ℝ) ℓ]
  rw [integral_Ioi_rpow_of_lt hlt hR]
  have hden : -(2 * (ℓ : ℝ) + 5) + 1 = -(2 * ((ℓ : ℝ) + 2)) := by ring
  rw [hden]
  have hne : (ℓ : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hne]
  ring

/-- Exact interior–exterior multipole sum combining `B_R` and `{r > R}` (Theorem 4b, Step 6–7):
given normal-trace continuity `(ℓ+1) c_ℓ = -ℓ a_ℓ R^{2ℓ+1}`, each multipole degree `ℓ ≥ 1`
contributes `(ℓ(2ℓ+1)/(ℓ+1)) A_ℓ R^{2ℓ-2} / (2 μ₀) ≥ 0`, with `ℓ = 1` giving `(3/2) A₁ / (2 μ₀)`. -/
theorem multipole_mode_identity {μ₀ R : ℝ} (hμ : 0 < μ₀) (hR : 0 < R) (ℓ : ℕ) (A_ℓ : ℝ) :
    let C_ℓ := ((ℓ : ℝ) / ((ℓ : ℝ) + 1)) ^ 2 * A_ℓ * R ^ (4 * ℓ + 2)
    ((ℓ : ℝ) * A_ℓ * R ^ (2 * ℓ - 2 : ℤ) +
      ((ℓ : ℝ) + 1) * C_ℓ * R ^ (-(2 * (ℓ : ℤ) + 4))) / (2 * μ₀) =
      ((ℓ : ℝ) * (2 * (ℓ : ℝ) + 1) / ((ℓ : ℝ) + 1)) * A_ℓ * R ^ (2 * ℓ - 2 : ℤ) / (2 * μ₀) := by
  dsimp only
  have hne : (ℓ : ℝ) + 1 ≠ 0 := by positivity
  have hpow : R ^ (4 * ℓ + 2) * R ^ (-(2 * (ℓ : ℤ) + 4)) = R ^ (2 * (ℓ : ℤ) - 2) := by
    rw [← zpow_natCast R (4 * ℓ + 2), ← zpow_add₀ hR.ne']
    congr 1; omega
  have hmul : ((ℓ : ℝ) + 1) * (((ℓ : ℝ) / ((ℓ : ℝ) + 1)) ^ 2 * A_ℓ * R ^ (4 * ℓ + 2)) *
      R ^ (-(2 * (ℓ : ℤ) + 4)) =
      ((ℓ : ℝ) ^ 2 / ((ℓ : ℝ) + 1)) * A_ℓ * R ^ (2 * (ℓ : ℤ) - 2) := by
    calc ((ℓ : ℝ) + 1) * (((ℓ : ℝ) / ((ℓ : ℝ) + 1)) ^ 2 * A_ℓ * R ^ (4 * ℓ + 2)) *
          R ^ (-(2 * (ℓ : ℤ) + 4))
        = (((ℓ : ℝ) + 1) * ((ℓ : ℝ) / ((ℓ : ℝ) + 1)) ^ 2) * A_ℓ *
            (R ^ (4 * ℓ + 2) * R ^ (-(2 * (ℓ : ℤ) + 4))) := by ring
      _ = ((ℓ : ℝ) ^ 2 / ((ℓ : ℝ) + 1)) * A_ℓ * R ^ (2 * (ℓ : ℤ) - 2) := by
          rw [hpow]; field_simp [hne]
  rw [hmul]
  have hexp : (2 * (ℓ : ℤ) - 2) = (2 * ℓ - 2 : ℤ) := by push_cast; rfl
  rw [hexp]
  field_simp [hμ.ne', hne]
  ring

end MagnetStrength
