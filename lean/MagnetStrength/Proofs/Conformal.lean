-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MagnetStrength.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Theorem 5: Conformal-Distortion Classification and No-Go Rigidity

Proves Theorem 5(a)–(c) of the paper: pointwise classification of poloidal and full 3D
positivity of `-T_M : D(v)` for swirl-free axisymmetric `C¹` virtual velocity fields
`v(ρ, z) = v_ρ e_ρ + v_z e_z`, the no-go rigidity theorem (`∇·v = 0 ∧ v_ρ > 0` makes the
`B_φ²` coefficient strictly negative), and simultaneous saturation by `w = 1/ρ` (Theorem 1)
and `w = ζ/r` (Theorem 4). Zero external hypotheses.
-/

@[expose] public section

noncomputable section

open Complex

namespace MagnetStrength

/-- Exact algebraic decomposition of `-T_M : D(v)` in cylindrical coordinates `(B_ρ, B_φ, B_z)`
(Theorem 5, Step 1). -/
lemma neg_frobInner_maxwell_axisym {μ₀ : ℝ} (hμ : 0 < μ₀)
    (ρ vρ dvρ_dρ dvρ_dz dvz_dρ dvz_dz Bρ Bφ Bz : ℝ) :
    -frobInner (maxwellTensor μ₀
        (WithLp.toLp 2 (fun i : Fin 3 => if i = 0 then Bρ else if i = 1 then Bφ else Bz)))
        (axisymSymGrad ρ vρ dvρ_dρ dvρ_dz dvz_dρ dvz_dz) =
      (1 / (2 * μ₀)) *
        (((vρ / ρ - (dvρ_dρ - dvz_dz)) * Bρ ^ 2
          - 2 * (dvρ_dz + dvz_dρ) * Bρ * Bz
          + (vρ / ρ + (dvρ_dρ - dvz_dz)) * Bz ^ 2)
          + (axisymDiv ρ vρ dvρ_dρ dvz_dz - 2 * (vρ / ρ)) * Bφ ^ 2) := by
  dsimp only
  have hBsq : ‖(WithLp.toLp 2 (fun i : Fin 3 =>
      if i = 0 then Bρ else if i = 1 then Bφ else Bz) : E3)‖ ^ 2 = Bρ ^ 2 + Bφ ^ 2 + Bz ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  unfold frobInner maxwellTensor axisymSymGrad axisymDiv
  simp only [Matrix.of_apply, Fin.sum_univ_three, hBsq, WithLp.ofLp_toLp]
  norm_num
  field_simp [hμ.ne']
  ring

/-- Helper: `2 × 2` symmetric quadratic form `(t - a) x² - 2 b x y + (t + a) y² ≥ 0` for all
`x, y ∈ ℝ` iff `t ≥ 0` and `√(a² + b²) ≤ t`. -/
private lemma quad2_nonneg_iff (t a b : ℝ) :
    (∀ x y : ℝ, 0 ≤ (t - a) * x ^ 2 - 2 * b * x * y + (t + a) * y ^ 2) ↔
      0 ≤ t ∧ Real.sqrt (a ^ 2 + b ^ 2) ≤ t := by
  constructor
  · intro h
    have h10 := h 1 0
    have h01 := h 0 1
    simp only [one_pow, zero_pow (by norm_num : 2 ≠ 0), mul_one, mul_zero, sub_zero, add_zero,
      zero_add] at h10 h01
    have ht : 0 ≤ t := by linarith
    refine ⟨ht, ?_⟩
    rw [Real.sqrt_le_left ht]
    by_cases hta : t + a = 0
    · -- Then `t = -a` and `h` forces `b = 0`
      have hb0 : b = 0 := by
        by_contra hb
        have hbad := h 1 (b / |b| * (|t - a| + 1))
        -- simpler: plug `x = 1, y = y` -> `(t - a) - 2 b y ≥ 0` for all `y`
        have hlin : ∀ y : ℝ, 0 ≤ (t - a) - 2 * b * y := fun y => by
          have hy := h 1 y
          rw [hta] at hy
          linarith
        have hy1 := hlin ((t - a + 1) / (2 * b))
        have hsimp : 2 * b * ((t - a + 1) / (2 * b)) = t - a + 1 := by field_simp [hb]
        linarith
      rw [hb0]; nlinarith
    · have htapos : 0 < t + a := lt_of_le_of_ne h01 (Ne.symm hta)
      have hdisc := h (t + a) b
      have hfac : (t - a) * (t + a) ^ 2 - 2 * b * (t + a) * b + (t + a) * b ^ 2 =
          (t + a) * (t ^ 2 - (a ^ 2 + b ^ 2)) := by ring
      rw [hfac] at hdisc
      have hnonneg : 0 ≤ t ^ 2 - (a ^ 2 + b ^ 2) := nonneg_of_mul_nonneg_right hdisc htapos
      linarith
  · rintro ⟨ht, hle⟩ x y
    have hsq : a ^ 2 + b ^ 2 ≤ t ^ 2 := by
      have h1 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ a ^ 2 + b ^ 2)
      nlinarith [Real.sqrt_nonneg (a ^ 2 + b ^ 2)]
    have hta : 0 ≤ t + a := by nlinarith [sq_nonneg a, sq_nonneg b]
    have htb : 0 ≤ t - a := by nlinarith [sq_nonneg a, sq_nonneg b]
    by_cases htap : t + a = 0
    · have ha : a = -t := by linarith
      have hb : b = 0 := by nlinarith [sq_nonneg b]
      rw [htap, hb]; nlinarith [sq_nonneg x]
    · have htapos : 0 < t + a := lt_of_le_of_ne hta (Ne.symm htap)
      have hid : (t + a) * ((t - a) * x ^ 2 - 2 * b * x * y + (t + a) * y ^ 2) =
          ((t + a) * y - b * x) ^ 2 + (t ^ 2 - (a ^ 2 + b ^ 2)) * x ^ 2 := by ring
      have hrhs : 0 ≤ ((t + a) * y - b * x) ^ 2 + (t ^ 2 - (a ^ 2 + b ^ 2)) * x ^ 2 := by
        nlinarith [sq_nonneg ((t + a) * y - b * x), sq_nonneg x]
      rw [← hid] at hrhs
      exact nonneg_of_mul_nonneg_right hrhs htapos

lemma norm_twoDbarW (dvρ_dρ dvρ_dz dvz_dρ dvz_dz : ℝ) :
    ‖twoDbarW dvρ_dρ dvρ_dz dvz_dρ dvz_dz‖ =
      Real.sqrt ((dvρ_dρ - dvz_dz) ^ 2 + (dvρ_dz + dvz_dρ) ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp [twoDbarW, sq]

/-- **Theorem 5(a) (Poloidal Positivity Classification, Eq. 3.20):**
At any point `ρ > 0`, `-T_M : D(v) ≥ 0` for all poloidal fields `(B_ρ, 0, B_z)` iff
`v_ρ ≥ 0` and `‖2 ∂_{ζ̄} w‖ ≤ v_ρ / ρ`. -/
theorem thm_5a_conformal_poloidal {μ₀ ρ : ℝ} (hμ : 0 < μ₀) (hρ : 0 < ρ)
    (vρ dvρ_dρ dvρ_dz dvz_dρ dvz_dz : ℝ) :
    (∀ Bρ Bz : ℝ,
      let B : E3 := WithLp.toLp 2 (fun i : Fin 3 => if i = 0 then Bρ else if i = 1 then 0 else Bz)
      0 ≤ -frobInner (maxwellTensor μ₀ B) (axisymSymGrad ρ vρ dvρ_dρ dvρ_dz dvz_dρ dvz_dz)) ↔
      0 ≤ vρ ∧ ‖twoDbarW dvρ_dρ dvρ_dz dvz_dρ dvz_dz‖ ≤ vρ / ρ := by
  have hiff : (∀ Bρ Bz : ℝ,
      let B : E3 := WithLp.toLp 2 (fun i : Fin 3 => if i = 0 then Bρ else if i = 1 then 0 else Bz)
      0 ≤ -frobInner (maxwellTensor μ₀ B) (axisymSymGrad ρ vρ dvρ_dρ dvρ_dz dvz_dρ dvz_dz)) ↔
      (∀ Bρ Bz : ℝ, 0 ≤ (vρ / ρ - (dvρ_dρ - dvz_dz)) * Bρ ^ 2
        - 2 * (dvρ_dz + dvz_dρ) * Bρ * Bz
        + (vρ / ρ + (dvρ_dρ - dvz_dz)) * Bz ^ 2) := by
    constructor <;> intro h Bρ Bz
    · have h1 := h Bρ Bz
      dsimp only at h1
      rw [neg_frobInner_maxwell_axisym hμ ρ vρ dvρ_dρ dvρ_dz dvz_dρ dvz_dz Bρ 0 Bz] at h1
      simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero] at h1
      exact nonneg_of_mul_nonneg_right h1 (by positivity)
    · dsimp only
      rw [neg_frobInner_maxwell_axisym hμ ρ vρ dvρ_dρ dvρ_dz dvz_dρ dvz_dz Bρ 0 Bz]
      simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero]
      exact mul_nonneg (by positivity) (h Bρ Bz)
  rw [hiff, quad2_nonneg_iff, norm_twoDbarW]
  constructor
  · rintro ⟨hvρ_div, hle⟩
    exact ⟨(div_nonneg_iff.mp hvρ_div).elim And.left (fun h => by linarith [h.2]), hle⟩
  · rintro ⟨hvρ, hle⟩
    exact ⟨div_nonneg hvρ hρ.le, hle⟩

/-- **Theorem 5(b) (Full 3D Positivity Classification, Eq. 3.21):**
At any point `ρ > 0`, `-T_M : D(v) ≥ 0` for all 3D fields `(B_ρ, B_φ, B_z)` iff
`v_ρ ≥ 0`, `‖2 ∂_{ζ̄} w‖ ≤ v_ρ / ρ`, and `∇ · v ≥ 2 v_ρ / ρ`. -/
theorem thm_5b_conformal_3d {μ₀ ρ : ℝ} (hμ : 0 < μ₀) (hρ : 0 < ρ)
    (vρ dvρ_dρ dvρ_dz dvz_dρ dvz_dz : ℝ) :
    (∀ Bρ Bφ Bz : ℝ,
      let B : E3 := WithLp.toLp 2 (fun i : Fin 3 => if i = 0 then Bρ else if i = 1 then Bφ else Bz)
      0 ≤ -frobInner (maxwellTensor μ₀ B) (axisymSymGrad ρ vρ dvρ_dρ dvρ_dz dvz_dρ dvz_dz)) ↔
      0 ≤ vρ ∧ ‖twoDbarW dvρ_dρ dvρ_dz dvz_dρ dvz_dz‖ ≤ vρ / ρ ∧
        2 * (vρ / ρ) ≤ axisymDiv ρ vρ dvρ_dρ dvz_dz := by
  constructor
  · intro h
    have hpol : 0 ≤ vρ ∧ ‖twoDbarW dvρ_dρ dvρ_dz dvz_dρ dvz_dz‖ ≤ vρ / ρ :=
      (thm_5a_conformal_poloidal hμ hρ vρ dvρ_dρ dvρ_dz dvz_dρ dvz_dz).mp
        (fun Bρ Bz => h Bρ 0 Bz)
    have hphi := h 0 1 0
    dsimp only at hphi
    rw [neg_frobInner_maxwell_axisym hμ ρ vρ dvρ_dρ dvρ_dz dvz_dρ dvz_dz 0 1 0] at hphi
    simp only [zero_pow (by norm_num : 2 ≠ 0), one_pow, mul_zero, zero_mul, sub_zero, add_zero,
      zero_add, mul_one] at hphi
    have hcoeff : 0 ≤ axisymDiv ρ vρ dvρ_dρ dvz_dz - 2 * (vρ / ρ) :=
      nonneg_of_mul_nonneg_right hphi (by positivity)
    exact ⟨hpol.1, hpol.2, by linarith⟩
  · rintro ⟨hvρ, hbar, hdiv⟩ Bρ Bφ Bz
    dsimp only
    rw [neg_frobInner_maxwell_axisym hμ ρ vρ dvρ_dρ dvρ_dz dvz_dρ dvz_dz Bρ Bφ Bz]
    have hpol := (thm_5a_conformal_poloidal hμ hρ vρ dvρ_dρ dvρ_dz dvz_dρ dvz_dz).mpr ⟨hvρ, hbar⟩ Bρ Bz
    dsimp only at hpol
    rw [neg_frobInner_maxwell_axisym hμ ρ vρ dvρ_dρ dvρ_dz dvz_dρ dvz_dz Bρ 0 Bz] at hpol
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero] at hpol
    have hq : 0 ≤ (vρ / ρ - (dvρ_dρ - dvz_dz)) * Bρ ^ 2
        - 2 * (dvρ_dz + dvz_dρ) * Bρ * Bz
        + (vρ / ρ + (dvρ_dρ - dvz_dz)) * Bz ^ 2 :=
      nonneg_of_mul_nonneg_right hpol (by positivity)
    have hphi : 0 ≤ (axisymDiv ρ vρ dvρ_dρ dvz_dz - 2 * (vρ / ρ)) * Bφ ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg Bφ)
    exact mul_nonneg (by positivity) (add_nonneg hq hphi)

/-- **Theorem 5(c) (No-Go Rigidity and Simultaneous Extremality):**
1. If `∇·v = 0` and `v_ρ > 0` at `ρ > 0`, then for any purely azimuthal field `(0, B_φ, 0)`
   with `B_φ ≠ 0`, `-T_M : D(v) = -(2 v_ρ / ρ) * (B_φ² / (2 μ₀)) < 0`.
2. Theorem 1's exterior weight `w = 1/ρ` (`v_ρ = 1/ρ, v_z = 0`) simultaneously saturates
   `∇·v = 0` and `‖2 ∂_{ζ̄} w‖ = v_ρ / ρ`.
3. Theorem 4's exterior weight `w = ζ/r` (`v_ρ = ρ/r, v_z = z/r`, `r = √(ρ² + z²)`)
   simultaneously saturates `‖2 ∂_{ζ̄} w‖ = v_ρ / ρ` and `∇·v = 2 v_ρ / ρ`. -/
theorem thm_5c_nogo_and_extremality {μ₀ ρ : ℝ} (hμ : 0 < μ₀) (hρ : 0 < ρ) :
    (∀ vρ dvρ_dρ dvρ_dz dvz_dρ dvz_dz Bφ : ℝ,
      axisymDiv ρ vρ dvρ_dρ dvz_dz = 0 → 0 < vρ → Bφ ≠ 0 →
      let B : E3 := WithLp.toLp 2 (fun i : Fin 3 => if i = 0 then 0 else if i = 1 then Bφ else 0);
      (-frobInner (maxwellTensor μ₀ B) (axisymSymGrad ρ vρ dvρ_dρ dvρ_dz dvz_dρ dvz_dz) =
        -(2 * (vρ / ρ)) * (Bφ ^ 2 / (2 * μ₀))) ∧
      (-frobInner (maxwellTensor μ₀ B) (axisymSymGrad ρ vρ dvρ_dρ dvρ_dz dvz_dρ dvz_dz) < 0)) ∧
    (axisymDiv ρ (1 / ρ) (-1 / ρ ^ 2) 0 = 0 ∧
      ‖twoDbarW (-1 / ρ ^ 2) 0 0 0‖ = (1 / ρ) / ρ) ∧
    (∀ z : ℝ,
      let r := Real.sqrt (ρ ^ 2 + z ^ 2)
      let vρ := ρ / r
      let dvρ_dρ := z ^ 2 / r ^ 3
      let dvρ_dz := -(ρ * z) / r ^ 3
      let dvz_dρ := -(ρ * z) / r ^ 3
      let dvz_dz := ρ ^ 2 / r ^ 3
      axisymDiv ρ vρ dvρ_dρ dvz_dz = 2 * (vρ / ρ) ∧
      ‖twoDbarW dvρ_dρ dvρ_dz dvz_dρ dvz_dz‖ = vρ / ρ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro vρ dvρ_dρ dvρ_dz dvz_dρ dvz_dz Bφ hdiv hvρ hBφ
    have hval := neg_frobInner_maxwell_axisym hμ ρ vρ dvρ_dρ dvρ_dz dvz_dρ dvz_dz 0 Bφ 0
    rw [hdiv] at hval
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul, sub_zero, add_zero,
      zero_add, zero_sub] at hval
    have heq : -frobInner (maxwellTensor μ₀
        (WithLp.toLp 2 (fun i : Fin 3 => if i = 0 then (0 : ℝ) else if i = 1 then Bφ else 0)))
        (axisymSymGrad ρ vρ dvρ_dρ dvρ_dz dvz_dρ dvz_dz) =
        -(2 * (vρ / ρ)) * (Bφ ^ 2 / (2 * μ₀)) := by
      rw [hval]; ring
    refine ⟨heq, ?_⟩
    rw [heq]
    have hpos1 : 0 < 2 * (vρ / ρ) := by positivity
    have hpos2 : 0 < Bφ ^ 2 / (2 * μ₀) := by positivity
    nlinarith
  · constructor
    · unfold axisymDiv; field_simp [hρ.ne']; ring
    · rw [norm_twoDbarW]
      have h1 : (-1 / ρ ^ 2 - 0) ^ 2 + (0 + 0) ^ 2 = (1 / ρ ^ 2) ^ 2 := by ring
      rw [h1, Real.sqrt_sq (by positivity)]
      field_simp [hρ.ne']
  · intro z
    dsimp only
    have hr2 : Real.sqrt (ρ ^ 2 + z ^ 2) ^ 2 = ρ ^ 2 + z ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hrpos : 0 < Real.sqrt (ρ ^ 2 + z ^ 2) := Real.sqrt_pos.mpr (by positivity)
    constructor
    · unfold axisymDiv
      field_simp [hρ.ne', hrpos.ne']
      nlinarith [hr2]
    · rw [norm_twoDbarW]
      have hnum : (z ^ 2 / Real.sqrt (ρ ^ 2 + z ^ 2) ^ 3 - ρ ^ 2 / Real.sqrt (ρ ^ 2 + z ^ 2) ^ 3) ^ 2 +
          (-(ρ * z) / Real.sqrt (ρ ^ 2 + z ^ 2) ^ 3 + -(ρ * z) / Real.sqrt (ρ ^ 2 + z ^ 2) ^ 3) ^ 2 =
          (1 / Real.sqrt (ρ ^ 2 + z ^ 2)) ^ 2 := by
        field_simp [hrpos.ne']
        have h4 : Real.sqrt (ρ ^ 2 + z ^ 2) ^ 4 = (ρ ^ 2 + z ^ 2) ^ 2 := by
          calc Real.sqrt (ρ ^ 2 + z ^ 2) ^ 4 = (Real.sqrt (ρ ^ 2 + z ^ 2) ^ 2) ^ 2 := by ring
            _ = (ρ ^ 2 + z ^ 2) ^ 2 := by rw [hr2]
        nlinarith [h4]
      rw [hnum, Real.sqrt_sq (by positivity)]
      field_simp [hρ.ne', hrpos.ne']

/-! ## Bridge from Real 3D `C¹` Axisymmetric Vector Fields to `axisymSymGrad` -/

/-- A swirl-free axisymmetric 3D vector field `v(x) = v_ρ(ρ, z) e_ρ(x) + v_z(ρ, z) e_z`. -/
def axisymField (vρ vz : ℝ → ℝ → ℝ) (x : E3) : E3 :=
  vρ (cylRho x) (x 2) • eRho x + vz (cylRho x) (x 2) • eZ

/-- Exact Fréchet derivative of `cylRho x = √(x₀² + x₁²)` at any `x` with `cylRho x > 0`. -/
private lemma hasFDerivAt_cylRho_conformal {x : E3} (hx : 0 < cylRho x) :
    HasFDerivAt cylRho
      ((x 0 / cylRho x) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
       (x 1 / cylRho x) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) x := by
  have hsq : HasFDerivAt (fun y : E3 => y 0 ^ 2 + y 1 ^ 2)
      ((2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
       (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) x := by
    have h0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := x)).pow 2
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt (x := x)).pow 2
    have hsum := h0.add h1
    have hL : (2 • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
        (2 • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) x ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) =
        (2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
        (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) := by
      ext w; simp
    rw [hL] at hsum; exact hsum
  have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
    have h := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ x 0 ^ 2 + x 1 ^ 2)
    change cylRho x ^ 2 = x 0 ^ 2 + x 1 ^ 2 at h
    nlinarith [sq_pos_of_pos hx]
  have hsqrt := hsq.sqrt hpos.ne'
  have hL : (1 / (2 * Real.sqrt (x 0 ^ 2 + x 1 ^ 2))) •
      ((2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
       (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) =
      (x 0 / cylRho x) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
      (x 1 / cylRho x) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) := by
    ext w; simp [cylRho]; field_simp [hx.ne']
  rw [hL] at hsqrt; exact hsqrt

/-- Exact cylindrical-frame transformation for any 3D swirl-free axisymmetric `C¹` vector field
`v(x) = v_ρ(ρ, z) e_ρ(x) + v_z(ρ, z) e_z`: at every point `x` with `ρ = cylRho x > 0`,
1. `divV v x = axisymDiv ρ v_ρ (∂_ρ v_ρ) (∂_z v_z)`, and
2. for every 3D magnetic field vector `B : E3`,
   `-frobInner (maxwellTensor μ₀ B) (symGrad v x)` equals
   `-frobInner (maxwellTensor μ₀ (B_ρ, B_φ, B_z)) (axisymSymGrad ρ v_ρ ∂_ρ v_ρ ∂_z v_ρ ∂_ρ v_z ∂_z v_z)`. -/
theorem axisymField_div_and_maxwell {μ₀ : ℝ} (hμ : 0 < μ₀)
    {vρ vz : ℝ → ℝ → ℝ} {x : E3} (hx : 0 < cylRho x)
    {dvρ_dρ dvρ_dz dvz_dρ dvz_dz : ℝ}
    (hvρ : HasFDerivAt (fun p : ℝ × ℝ => vρ p.1 p.2)
      (dvρ_dρ • ContinuousLinearMap.fst ℝ ℝ ℝ + dvρ_dz • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (cylRho x, x 2))
    (hvz : HasFDerivAt (fun p : ℝ × ℝ => vz p.1 p.2)
      (dvz_dρ • ContinuousLinearMap.fst ℝ ℝ ℝ + dvz_dz • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (cylRho x, x 2)) :
    divV (axisymField vρ vz) x =
      axisymDiv (cylRho x) (vρ (cylRho x) (x 2)) dvρ_dρ dvz_dz ∧
    ∀ B : E3,
      -frobInner (maxwellTensor μ₀ B) (symGrad (axisymField vρ vz) x) =
        -frobInner (maxwellTensor μ₀
          (WithLp.toLp 2 (fun i : Fin 3 =>
            if i = 0 then vecRho B x else if i = 1 then vecPhi B x else B 2)))
          (axisymSymGrad (cylRho x) (vρ (cylRho x) (x 2)) dvρ_dρ dvρ_dz dvz_dρ dvz_dz) := by
  let ρ := cylRho x
  have hρ_pos : 0 < ρ := hx
  have hρ2 : ρ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt (by positivity)
  let c := x 0 / ρ
  let s := x 1 / ρ
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp only [c, s]; field_simp [hρ_pos.ne']; linarith [hρ2]
  have hρ_fd : HasFDerivAt cylRho
      (c • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
       s • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) x := hasFDerivAt_cylRho_conformal hx
  have hpair_fd : HasFDerivAt (fun y : E3 => (cylRho y, y 2))
      ((c • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
        s • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).prod
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) x :=
    hρ_fd.prodMk (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
  have hvρ_fd : HasFDerivAt (fun y : E3 => vρ (cylRho y) (y 2))
      ((dvρ_dρ * c) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
       (dvρ_dρ * s) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) +
       dvρ_dz • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x := by
    have h1 := hvρ.comp x hpair_fd
    have hL : (dvρ_dρ • ContinuousLinearMap.fst ℝ ℝ ℝ + dvρ_dz • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((c • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) + s • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).prod
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) =
        (dvρ_dρ * c) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
        (dvρ_dρ * s) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) +
        dvρ_dz • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) := by
      ext w; simp; ring
    rw [hL] at h1; exact h1
  have hvz_fd : HasFDerivAt (fun y : E3 => vz (cylRho y) (y 2))
      ((dvz_dρ * c) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
       (dvz_dρ * s) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) +
       dvz_dz • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x := by
    have h1 := hvz.comp x hpair_fd
    have hL : (dvz_dρ • ContinuousLinearMap.fst ℝ ℝ ℝ + dvz_dz • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((c • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) + s • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).prod
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) =
        (dvz_dρ * c) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
        (dvz_dρ * s) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) +
        dvz_dz • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) := by
      ext w; simp; ring
    rw [hL] at h1; exact h1
  -- Derivative of `eRho y = (1 / cylRho y) • (y 0, y 1, 0)` at `x`
  let Pxy : E3 →L[ℝ] E3 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  have heRho_eq : eRho = fun y : E3 => (1 / cylRho y) • Pxy y := by
    ext y i; fin_cases i <;> simp [eRho, Pxy, EuclideanSpace.single, div_eq_mul_inv, mul_comm]
  have hinv_fd : HasFDerivAt (fun y : E3 => 1 / cylRho y)
      ((-(c / ρ ^ 2)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
       (-(s / ρ ^ 2)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) x := by
    have h1 := (hasDerivAt_inv hρ_pos.ne').comp_hasFDerivAt x hρ_fd
    have hfn : (Inv.inv ∘ cylRho) = fun y => 1 / cylRho y := by ext y; simp [one_div]
    rw [hfn] at h1
    have hL : (-(ρ ^ 2)⁻¹ : ℝ) • (c • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
        s • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) =
        (-(c / ρ ^ 2)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
        (-(s / ρ ^ 2)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) := by
      ext w; simp [ρ]; ring
    rw [hL] at h1; exact h1
  have heRho_fd : HasFDerivAt eRho
      ((1 / ρ) • Pxy +
       ((-(c / ρ ^ 2)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
        (-(s / ρ ^ 2)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight (Pxy x)) x := by
    rw [heRho_eq]
    exact hinv_fd.smul Pxy.hasFDerivAt
  have hv_fd : HasFDerivAt (axisymField vρ vz)
      (vρ ρ (x 2) • ((1 / ρ) • Pxy +
        ((-(c / ρ ^ 2)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
         (-(s / ρ ^ 2)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight (Pxy x)) +
       ((dvρ_dρ * c) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
        (dvρ_dρ * s) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) +
        dvρ_dz • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight (eRho x) +
       ((dvz_dρ * c) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
        (dvz_dρ * s) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) +
        dvz_dz • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight eZ) x := by
    unfold axisymField
    exact (hvρ_fd.smul heRho_fd).add (hvz_fd.smul_const eZ)
  have hD_eval : ∀ i j : Fin 3,
      fderiv ℝ (axisymField vρ vz) x (EuclideanSpace.single j 1) i =
        if j = 0 then
          if i = 0 then vρ ρ (x 2) * (1 / ρ - c ^ 2 / ρ) + dvρ_dρ * c ^ 2
          else if i = 1 then -(vρ ρ (x 2) * (c * s / ρ)) + dvρ_dρ * c * s
          else dvz_dρ * c
        else if j = 1 then
          if i = 0 then -(vρ ρ (x 2) * (c * s / ρ)) + dvρ_dρ * c * s
          else if i = 1 then vρ ρ (x 2) * (1 / ρ - s ^ 2 / ρ) + dvρ_dρ * s ^ 2
          else dvz_dρ * s
        else
          if i = 0 then dvρ_dz * c
          else if i = 1 then dvρ_dz * s
          else dvz_dz := by
    intro i j
    rw [hv_fd.fderiv]
    fin_cases j <;> fin_cases i <;>
      simp [Pxy, eRho, eZ, EuclideanSpace.single, c, s, ρ,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> field_simp [hρ_pos.ne'] <;> ring
  constructor
  · unfold divV symGrad axisymDiv
    simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, Fin.sum_univ_three, hD_eval]
    norm_num
    linear_combination (dvρ_dρ - vρ ρ (x 2) / ρ) * hcs
  · intro B
    have hBr : vecRho B x = c * B 0 + s * B 1 := by
      unfold vecRho eRho
      simp [PiLp.inner_apply, Fin.sum_univ_three, c, s, ρ]
    have hBp : vecPhi B x = -s * B 0 + c * B 1 := by
      unfold vecPhi ePhi
      simp [PiLp.inner_apply, Fin.sum_univ_three, c, s, ρ]; ring
    have hBsq_cyl : ‖(WithLp.toLp 2 (fun i : Fin 3 =>
        if i = 0 then vecRho B x else if i = 1 then vecPhi B x else B 2) : E3)‖ ^ 2 =
        ‖B‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, hBr, hBp]
      norm_num
      linear_combination (B 0 ^ 2 + B 1 ^ 2) * hcs
    have hBsq : ‖B‖ ^ 2 = B 0 ^ 2 + B 1 ^ 2 + B 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    unfold frobInner maxwellTensor symGrad axisymSymGrad
    rw [hBsq_cyl, hBsq]
    simp only [Matrix.of_apply, Fin.sum_univ_three, hD_eval, hBr, hBp]
    norm_num
    field_simp [hμ.ne', hρ_pos.ne']
    have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith [hcs]
    have hs3 : s ^ 3 = s * (1 - c ^ 2) := by linear_combination s * hs2
    have hs4 : s ^ 4 = (1 - c ^ 2) ^ 2 := by linear_combination (s ^ 2 + (1 - c ^ 2)) * hs2
    ring_nf
    simp only [hs4, hs3, hs2]
    ring

end MagnetStrength
