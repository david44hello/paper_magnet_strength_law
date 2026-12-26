-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MagnetStrength.Proofs.BesselHarmonic

/-!
# Theorem 1(b): Axisymmetric Wronskian Factorization & Unconditional Bessel Central-Field Ceiling

Completes the unconditional proof of Theorem 1(b) (Eqs. 3.4 & 3.6) on top of `BesselHarmonic.lean`:
1. Azimuthal average `U(ρ, z) = (1/(2π)) ∫_{-π}^π u(ρ cos θ, ρ sin θ, z) dθ`, axisymmetric
   Laplace PDE `ρ ∂_ρ² U + ∂_ρ U + ρ ∂_z² U = 0`, and cylindrical Cauchy–Schwarz energy bound.
2. Harmonic test kernel `K_η(ρ, ·) = 𝓕⁻(I₀(2π · ρ) η)` for `η ∈ C^∞_c(ℝ, ℂ)` and Wronskian
   vanishing `W_η(ρ) = 0`.
3. Fourier-quotient constancy `Q_η(ρ) = Q_η(0)` and `L²`-density factorization
   `Uhat(ρ) =ᵐ I₀(2π · ρ) * Uhat(0)`.
4. Plancherel + Tonelli + `lommel_integral` + Fourier inversion at `z = 0` +
   `thm_1b_bessel_cauchy_schwarz` + limit `R' → R_in⁻`:
   `cCyl * R_in * u 0 ^ 2 ≤ ∫ x in cylBore R_in, u x ^ 2 / (π R_in²)`,
   plus the direct Maxwell corollary `thm_1b_unconditional` discharging `hFourierBessel`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Real FourierTransform SchwartzMap
open scoped ContDiff RealInnerProductSpace

namespace MagnetStrength

/-! ## Section 4: Azimuthal Average `U(ρ, z)`, Axisymmetric Laplace PDE, and Cylindrical CS Bound -/

/-- Cylindrical-coordinate point `(ρ cos θ, ρ sin θ, z)` in `E3`. -/
def cylPt (ρ θ z : ℝ) : E3 :=
  WithLp.toLp 2 (fun i : Fin 3 => if i = 0 then ρ * Real.cos θ else if i = 1 then ρ * Real.sin θ else z)

lemma cylRho_cylPt {ρ : ℝ} (hρ : 0 ≤ ρ) (θ z : ℝ) : cylRho (cylPt ρ θ z) = ρ := by
  unfold cylRho cylPt
  simp only [WithLp.ofLp_toLp, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide]
  have h1 : (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 = ρ ^ 2 := by
    have hsc := Real.cos_sq_add_sin_sq θ; nlinarith
  rw [h1, Real.sqrt_sq hρ]

lemma cylPt_zero_rho (θ : ℝ) : cylPt 0 θ 0 = 0 := by
  ext i; fin_cases i <;> simp [cylPt]

/-- Azimuthal average of `u` over `θ ∈ [-π, π]`. -/
def azimAvg (u : E3 → ℝ) (ρ z : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, u (cylPt ρ θ z)

lemma azimAvg_zero_zero (u : E3 → ℝ) : azimAvg u 0 0 = u 0 := by
  unfold azimAvg
  have hcongr : ∀ θ : ℝ, u (cylPt 0 θ 0) = u 0 := fun θ => by rw [cylPt_zero_rho]
  simp_rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
  field_simp [Real.pi_pos.ne']; ring

set_option maxHeartbeats 600000 in
/-- Smoothness, derivatives, uniform `L^∞` / `L²(ℝ_z)` / `|z| → ∞` bounds, axisymmetric Laplace
PDE, and cylindrical energy bound for `U = azimAvg u` on `[0, R']` (`0 < R' < R_in`). -/
lemma azimAvg_pde_and_bounds {R_in R' : ℝ} (hR' : 0 < R') (hRlt : R' < R_in)
    {u : E3 → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u (cylBore R_in))
    (hu_harm : ∀ x ∈ cylBore R_in, lap3 u x = 0)
    (hu_L2 : MemLp u 2 (volume.restrict (cylBore R_in))) :
    let U := azimAvg u
    ∃ (Uρ Uρρ Uz Uzz : ℝ → ℝ → ℝ) (M : ℝ),
      0 ≤ M ∧
      (∀ ρ ∈ Set.Icc (0 : ℝ) R', ∀ z : ℝ,
        |U ρ z| ≤ M ∧ |Uρ ρ z| ≤ M ∧ |Uρρ ρ z| ≤ M ∧ |Uz ρ z| ≤ M ∧ |Uzz ρ z| ≤ M) ∧
      (∀ z : ℝ, ∀ ρ ∈ Set.Icc (0 : ℝ) R',
        HasDerivAt (fun r => U r z) (Uρ ρ z) ρ ∧
        HasDerivAt (fun r => Uρ r z) (Uρρ ρ z) ρ) ∧
      (∀ ρ ∈ Set.Icc (0 : ℝ) R', ∀ z : ℝ,
        HasDerivAt (fun t => U ρ t) (Uz ρ z) z ∧
        HasDerivAt (fun t => Uz ρ t) (Uzz ρ z) z) ∧
      (∀ ρ ∈ Set.Icc (0 : ℝ) R', Continuous (U ρ) ∧ Continuous (Uρ ρ) ∧ Continuous (Uρρ ρ) ∧
        Continuous (Uz ρ) ∧ Continuous (Uzz ρ)) ∧
      (∀ z : ℝ, ContinuousOn (fun ρ => U ρ z) (Set.Icc 0 R') ∧
        ContinuousOn (fun ρ => Uρ ρ z) (Set.Icc 0 R') ∧
        ContinuousOn (fun ρ => Uρρ ρ z) (Set.Icc 0 R')) ∧
      (∀ ρ ∈ Set.Icc (0 : ℝ) R',
        MemLp (U ρ) 2 volume ∧
        Tendsto (U ρ) atTop (𝓝 0) ∧ Tendsto (U ρ) atBot (𝓝 0) ∧
        Tendsto (Uz ρ) atTop (𝓝 0) ∧ Tendsto (Uz ρ) atBot (𝓝 0)) ∧
      (∀ ρ ∈ Set.Ioc (0 : ℝ) R', ∀ z : ℝ,
        ρ * Uρρ ρ z + Uρ ρ z + ρ * Uzz ρ z = 0) ∧
      (∫ ρ in Set.Ioo (0 : ℝ) R', ρ * ∫ z : ℝ, U ρ z ^ 2 ≤
        (1 / (2 * Real.pi)) * ∫ x in cylBore R', u x ^ 2) := by
  dsimp only
  let δ := (R_in - R') / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hR_mid : R' + δ / 2 < R_in := by dsimp only [δ]; linarith
  obtain ⟨φ, hφ_cd, hφ_supp, hφ_repr⟩ := harmonic_mollifier_repr hR' hRlt hu_cd hu_harm
  have hopen_mid : IsOpen (cylBore (R' + δ / 2)) := by
    have hc : Continuous cylRho :=
      Real.continuous_sqrt.comp (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.pow 2))
    exact isOpen_lt hc continuous_const
  have hopen_in : IsOpen (cylBore R_in) := by
    have hc : Continuous cylRho :=
      Real.continuous_sqrt.comp (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.pow 2))
    exact isOpen_lt hc continuous_const
  -- Smooth derivatives of `φ`
  have hd1_cd : ∀ k : Fin 3, ContDiff ℝ ∞ (partialDeriv k φ) := fun k =>
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).contDiff.comp
      (hφ_cd.fderiv_right (by simp))
  have hd2_cd : ∀ j k : Fin 3, ContDiff ℝ ∞ (partialDeriv j (partialDeriv k φ)) := fun j k =>
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.comp
      ((hd1_cd k).fderiv_right (by simp))
  have hd1_supp : ∀ k : Fin 3, ∀ y : E3, δ / 2 ≤ ‖y‖ → partialDeriv k φ y = 0 := fun k y hy => by
    by_cases hgt : δ / 2 < ‖y‖
    · have hev : φ =ᶠ[𝓝 y] Function.const E3 (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with z hz
        exact hφ_supp z hz.le
      unfold partialDeriv; rw [hev.fderiv_eq, fderiv_const]; simp
    · -- On the boundary sphere `‖y‖ = δ / 2`, by continuity from `‖z‖ > δ / 2`!
      have heq : ‖y‖ = δ / 2 := le_antisymm (le_of_not_gt hgt) hy
      have hy_ne : y ≠ 0 := by intro h0; subst h0; simp at heq; linarith
      have htend : Tendsto (fun t : ℝ => partialDeriv k φ ((1 + t) • y)) (𝓝[>] 0) (𝓝 (partialDeriv k φ y)) := by
        have hc : Continuous (fun t : ℝ => partialDeriv k φ ((1 + t) • y)) :=
          (hd1_cd k).continuous.comp ((continuous_const.add continuous_id).smul continuous_const)
        have h0 : Tendsto (fun t : ℝ => partialDeriv k φ ((1 + t) • y)) (𝓝[>] 0) (𝓝 (partialDeriv k φ ((1 + (0 : ℝ)) • y))) :=
          hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa using h0
      have h0 : Tendsto (fun t : ℝ => partialDeriv k φ ((1 + t) • y)) (𝓝[>] 0) (𝓝 0) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht_pos : 0 < t := ht
          have hnorm : δ / 2 < ‖(1 + t) • y‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by linarith), heq]; nlinarith
          have hev : φ =ᶠ[𝓝 ((1 + t) • y)] Function.const E3 (0 : ℝ) := by
            filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hnorm] with z hz
            exact hφ_supp z hz.le
          symm; unfold partialDeriv; rw [hev.fderiv_eq, fderiv_const]; simp)
      exact tendsto_nhds_unique htend h0
  have hd2_supp : ∀ j k : Fin 3, ∀ y : E3, δ / 2 ≤ ‖y‖ → partialDeriv j (partialDeriv k φ) y = 0 := fun j k y hy => by
    by_cases hgt : δ / 2 < ‖y‖
    · have hev : partialDeriv k φ =ᶠ[𝓝 y] Function.const E3 (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with z hz
        exact hd1_supp k z hz.le
      change fderiv ℝ (partialDeriv k φ) y (EuclideanSpace.single j 1) = 0
      rw [hev.fderiv_eq, fderiv_const]; simp
    · have heq : ‖y‖ = δ / 2 := le_antisymm (le_of_not_gt hgt) hy
      have htend : Tendsto (fun t : ℝ => partialDeriv j (partialDeriv k φ) ((1 + t) • y))
          (𝓝[>] 0) (𝓝 (partialDeriv j (partialDeriv k φ) y)) := by
        have hc : Continuous (fun t : ℝ => partialDeriv j (partialDeriv k φ) ((1 + t) • y)) :=
          (hd2_cd j k).continuous.comp ((continuous_const.add continuous_id).smul continuous_const)
        have h0 : Tendsto (fun t : ℝ => partialDeriv j (partialDeriv k φ) ((1 + t) • y))
            (𝓝[>] 0) (𝓝 (partialDeriv j (partialDeriv k φ) ((1 + (0 : ℝ)) • y))) :=
          hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa using h0
      have h0 : Tendsto (fun t : ℝ => partialDeriv j (partialDeriv k φ) ((1 + t) • y)) (𝓝[>] 0) (𝓝 0) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht_pos : 0 < t := ht
          have hnorm : δ / 2 < ‖(1 + t) • y‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by linarith), heq]; nlinarith
          have hev : partialDeriv k φ =ᶠ[𝓝 ((1 + t) • y)] Function.const E3 (0 : ℝ) := by
            filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hnorm] with z hz
            exact hd1_supp k z hz.le
          symm; change fderiv ℝ (partialDeriv k φ) ((1 + t) • y) (EuclideanSpace.single j 1) = 0
          rw [hev.fderiv_eq, fderiv_const]; simp)
      exact tendsto_nhds_unique htend h0
  -- Identify `∂_k u = T (∂_k φ)` and `∂_j ∂_k u = T (∂_j ∂_k φ)` on `cylBore (R' + δ / 2)`!
  have hb0 := conv_cyl_bounds (R' := R' + δ / 4) (r0 := δ / 2) (by linarith) (by linarith)
    (by dsimp only [δ]; linarith) hu_L2 hφ_cd hφ_supp
  have hb1 := fun k : Fin 3 => conv_cyl_bounds (R' := R' + δ / 4) (r0 := δ / 2) (by linarith) (by linarith)
    (by dsimp only [δ]; linarith) hu_L2 (hd1_cd k) (hd1_supp k)
  have hb2 := fun j k : Fin 3 => conv_cyl_bounds (R' := R' + δ / 4) (r0 := δ / 2) (by linarith) (by linarith)
    (by dsimp only [δ]; linarith) hu_L2 (hd2_cd j k) (hd2_supp j k)
  have hdu_eq : ∀ (k : Fin 3) (x : E3), x ∈ cylBore (R' + δ / 2) →
      partialDeriv k u x = ∫ y : E3, (cylBore R_in).indicator u y * partialDeriv k φ (x - y) := fun k x hx => by
    have h1 := hb0.1 k x
    have h2 : HasDerivAt (fun t : ℝ => u (x + t • EuclideanSpace.single k 1)) (partialDeriv k u x) 0 := by
      have hlin : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single k 1) (EuclideanSpace.single k 1) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (EuclideanSpace.single k (1 : ℝ))).const_add x
      have hdiff : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • EuclideanSpace.single k 1) := by
        simpa using ((hu_cd.contDiffAt (hopen_in.mem_nhds (lt_trans hx hR_mid))).differentiableAt (by norm_num)).hasFDerivAt
      exact hdiff.comp_hasDerivAt 0 hlin
    have hev : (fun t : ℝ => u (x + t • EuclideanSpace.single k 1)) =ᶠ[𝓝 0]
        fun t => ∫ y : E3, (cylBore R_in).indicator u y * φ (x + t • EuclideanSpace.single k 1 - y) := by
      have hc : Continuous (fun t : ℝ => x + t • EuclideanSpace.single k 1) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hmem : {t : ℝ | x + t • EuclideanSpace.single k 1 ∈ cylBore (R' + δ / 2)} ∈ 𝓝 (0 : ℝ) :=
        (hopen_mid.preimage hc).mem_nhds (by simpa using hx)
      filter_upwards [hmem] with t ht
      exact hφ_repr _ ht
    exact h2.unique (h1.congr_of_eventuallyEq hev)
  have hd2u_eq : ∀ (j k : Fin 3) (x : E3), x ∈ cylBore (R' + δ / 2) →
      partialDeriv j (partialDeriv k u) x =
        ∫ y : E3, (cylBore R_in).indicator u y * partialDeriv j (partialDeriv k φ) (x - y) := fun j k x hx => by
    have h1 := (hb1 k).1 j x
    have h2 : HasDerivAt (fun t : ℝ => partialDeriv k u (x + t • EuclideanSpace.single j 1))
        (partialDeriv j (partialDeriv k u) x) 0 := by
      have hlin : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single j 1) (EuclideanSpace.single j 1) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add x
      have hdk_at : ContDiffAt ℝ 1 (partialDeriv k u) x := by
        unfold partialDeriv
        exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).contDiff.contDiffAt.comp x
          ((hu_cd.contDiffAt (hopen_in.mem_nhds (lt_trans hx hR_mid))).fderiv_right (m := 1) (by norm_num))
      have hdiff : HasFDerivAt (partialDeriv k u) (fderiv ℝ (partialDeriv k u) x)
          (x + (0 : ℝ) • EuclideanSpace.single j 1) := by
        simpa using (hdk_at.differentiableAt (by norm_num)).hasFDerivAt
      exact hdiff.comp_hasDerivAt 0 hlin
    have hev : (fun t : ℝ => partialDeriv k u (x + t • EuclideanSpace.single j 1)) =ᶠ[𝓝 0]
        fun t => ∫ y : E3, (cylBore R_in).indicator u y * partialDeriv k φ (x + t • EuclideanSpace.single j 1 - y) := by
      have hc : Continuous (fun t : ℝ => x + t • EuclideanSpace.single j 1) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hmem : {t : ℝ | x + t • EuclideanSpace.single j 1 ∈ cylBore (R' + δ / 2)} ∈ 𝓝 (0 : ℝ) :=
        (hopen_mid.preimage hc).mem_nhds (by simpa using hx)
      filter_upwards [hmem] with t ht
      exact hdu_eq k _ ht
    exact h2.unique (h1.congr_of_eventuallyEq hev)
  -- Uniform `L^∞` bound `M0` for `u`, `∂_k u`, `∂_j ∂_k u` on `cylBore (R' + δ / 2)`
  let E_u := ∫ y in cylBore R_in, u y ^ 2
  let M0 := Real.sqrt ((∫ w : E3, φ w ^ 2) * E_u) +
    (∑ k : Fin 3, Real.sqrt ((∫ w : E3, partialDeriv k φ w ^ 2) * E_u)) +
    (∑ j : Fin 3, ∑ k : Fin 3, Real.sqrt ((∫ w : E3, partialDeriv j (partialDeriv k φ) w ^ 2) * E_u))
  have hM0_nn : 0 ≤ M0 := by
    dsimp only [M0]
    exact add_nonneg (add_nonneg (Real.sqrt_nonneg _)
      (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  have hbd_u : ∀ x ∈ cylBore (R' + δ / 2), |u x| ≤ M0 := fun x hx => by
    rw [hφ_repr x hx]
    have h1 := hb0.2.2.1 x
    have h2 : 0 ≤ ∑ k : Fin 3, Real.sqrt ((∫ w : E3, partialDeriv k φ w ^ 2) * E_u) :=
      Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    have h3 : 0 ≤ ∑ j : Fin 3, ∑ k : Fin 3, Real.sqrt ((∫ w : E3, partialDeriv j (partialDeriv k φ) w ^ 2) * E_u) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    dsimp only [M0]; linarith
  have hbd_d1 : ∀ (k : Fin 3) (x : E3), x ∈ cylBore (R' + δ / 2) → |partialDeriv k u x| ≤ M0 := fun k x hx => by
    rw [hdu_eq k x hx]
    have h1 := (hb1 k).2.2.1 x
    have hle : Real.sqrt ((∫ w : E3, partialDeriv k φ w ^ 2) * E_u) ≤
        ∑ i : Fin 3, Real.sqrt ((∫ w : E3, partialDeriv i φ w ^ 2) * E_u) :=
      Finset.single_le_sum (f := fun i : Fin 3 => Real.sqrt ((∫ w : E3, partialDeriv i φ w ^ 2) * E_u))
        (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ k)
    have h3 : 0 ≤ ∑ j : Fin 3, ∑ l : Fin 3, Real.sqrt ((∫ w : E3, partialDeriv j (partialDeriv l φ) w ^ 2) * E_u) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    dsimp only [M0]; linarith [Real.sqrt_nonneg ((∫ w : E3, φ w ^ 2) * E_u)]
  have hbd_d2 : ∀ (j k : Fin 3) (x : E3), x ∈ cylBore (R' + δ / 2) →
      |partialDeriv j (partialDeriv k u) x| ≤ M0 := fun j k x hx => by
    rw [hd2u_eq j k x hx]
    have h1 := (hb2 j k).2.2.1 x
    have hle1 : Real.sqrt ((∫ w : E3, partialDeriv j (partialDeriv k φ) w ^ 2) * E_u) ≤
        ∑ l : Fin 3, Real.sqrt ((∫ w : E3, partialDeriv j (partialDeriv l φ) w ^ 2) * E_u) :=
      Finset.single_le_sum (f := fun l : Fin 3 => Real.sqrt ((∫ w : E3, partialDeriv j (partialDeriv l φ) w ^ 2) * E_u))
        (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ k)
    have hle2 : (∑ l : Fin 3, Real.sqrt ((∫ w : E3, partialDeriv j (partialDeriv l φ) w ^ 2) * E_u)) ≤
        ∑ a : Fin 3, ∑ l : Fin 3, Real.sqrt ((∫ w : E3, partialDeriv a (partialDeriv l φ) w ^ 2) * E_u) :=
      Finset.single_le_sum (f := fun a : Fin 3 => ∑ l : Fin 3, Real.sqrt ((∫ w : E3, partialDeriv a (partialDeriv l φ) w ^ 2) * E_u))
        (fun _ _ => Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ j)
    have h2 : 0 ≤ ∑ i : Fin 3, Real.sqrt ((∫ w : E3, partialDeriv i φ w ^ 2) * E_u) :=
      Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    dsimp only [M0]; linarith [Real.sqrt_nonneg ((∫ w : E3, φ w ^ 2) * E_u)]
  -- Continuity of `u`, `∂_k u`, `∂_j ∂_k u` on `cylBore R_in`
  have hd1_cont : ∀ k : Fin 3, ContinuousOn (partialDeriv k u) (cylBore R_in) := fun k => by
    intro x hx
    have h1 : ContDiffAt ℝ 1 (partialDeriv k u) x := by
      unfold partialDeriv
      exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).contDiff.contDiffAt.comp x
        ((hu_cd.contDiffAt (hopen_in.mem_nhds hx)).fderiv_right (m := 1) (by norm_num))
    exact h1.continuousAt.continuousWithinAt
  have hd2_cont : ∀ j k : Fin 3, ContinuousOn (partialDeriv j (partialDeriv k u)) (cylBore R_in) := fun j k => by
    intro x hx
    have h1 : ContDiffAt ℝ 1 (partialDeriv k u) x := by
      unfold partialDeriv
      exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).contDiff.contDiffAt.comp x
        ((hu_cd.contDiffAt (hopen_in.mem_nhds hx)).fderiv_right (m := 1) (by norm_num))
    have h2 : ContinuousAt (partialDeriv j (partialDeriv k u)) x := by
      unfold partialDeriv
      exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.continuousAt).comp
        (h1.continuousAt_fderiv (by norm_num))
    exact h2.continuousWithinAt
  have hsymm_u : ∀ (a b : Fin 3) (x : E3), x ∈ cylBore R_in →
      partialDeriv a (partialDeriv b u) x = partialDeriv b (partialDeriv a u) x := fun a b x hx => by
    have hcd := hu_cd.contDiffAt (hopen_in.mem_nhds hx)
    have hbil : fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) =
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single b 1) (EuclideanSpace.single a 1) :=
      hcd.isSymmSndFDerivAt (by simp) _ _
    have hcomp : ∀ (p q : Fin 3), partialDeriv p (partialDeriv q u) x =
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) := fun p q => by
      unfold partialDeriv
      have hfd1 : DifferentiableAt ℝ (fderiv ℝ u) x :=
        (hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
      have hfd := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single q (1 : ℝ))).hasFDerivAt.comp x
        hfd1.hasFDerivAt
      change fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single q (1 : ℝ))) ∘ fderiv ℝ u) x
        (EuclideanSpace.single p 1) = _
      rw [hfd.fderiv]; rfl
    rw [hcomp a b, hcomp b a, hbil]
  -- Define `Uρ`, `Uρρ`, `Uz`, `Uzz`
  let Uρ : ℝ → ℝ → ℝ := fun ρ z =>
    (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi,
      (Real.cos θ * partialDeriv 0 u (cylPt ρ θ z) + Real.sin θ * partialDeriv 1 u (cylPt ρ θ z))
  let Uρρ : ℝ → ℝ → ℝ := fun ρ z =>
    (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi,
      (Real.cos θ ^ 2 * partialDeriv 0 (partialDeriv 0 u) (cylPt ρ θ z) +
       2 * Real.cos θ * Real.sin θ * partialDeriv 0 (partialDeriv 1 u) (cylPt ρ θ z) +
       Real.sin θ ^ 2 * partialDeriv 1 (partialDeriv 1 u) (cylPt ρ θ z))
  let Uz : ℝ → ℝ → ℝ := fun ρ z =>
    (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, partialDeriv 2 u (cylPt ρ θ z)
  let Uzz : ℝ → ℝ → ℝ := fun ρ z =>
    (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, partialDeriv 2 (partialDeriv 2 u) (cylPt ρ θ z)
  have hcylPt_mem : ∀ {ρ θ z : ℝ}, |ρ| < R' + δ / 2 → cylPt ρ θ z ∈ cylBore (R' + δ / 2) := fun {ρ θ z} hρ => by
    change cylRho (cylPt ρ θ z) < R' + δ / 2
    unfold cylRho cylPt
    simp only [WithLp.ofLp_toLp, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide]
    have h1 : (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 = ρ ^ 2 := by
      have hsc := Real.cos_sq_add_sin_sq θ; nlinarith
    rw [h1, Real.sqrt_sq_eq_abs]; exact hρ
  have hcylPt_cont : Continuous (fun p : ℝ × ℝ × ℝ => cylPt p.1 p.2.1 p.2.2) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i
      · exact continuous_fst.mul (Real.continuous_cos.comp (continuous_fst.comp continuous_snd))
      · exact continuous_fst.mul (Real.continuous_sin.comp (continuous_fst.comp continuous_snd))
      · exact continuous_snd.comp continuous_snd)
  -- Helper: chain rule for `f (cylPt ρ θ z)` in `ρ` and `z`
  have hchain_ρ : ∀ {f : E3 → ℝ} (hf : ContDiffOn ℝ 1 f (cylBore R_in)) (ρ θ z : ℝ),
      |ρ| < R' + δ / 2 →
      HasDerivAt (fun r : ℝ => f (cylPt r θ z))
        (Real.cos θ * partialDeriv 0 f (cylPt ρ θ z) + Real.sin θ * partialDeriv 1 f (cylPt ρ θ z)) ρ := by
    intro f hf ρ θ z hρ
    have hmem : cylPt ρ θ z ∈ cylBore R_in := lt_trans (hcylPt_mem hρ) hR_mid
    have hfd := ((hf.contDiffAt (hopen_in.mem_nhds hmem)).differentiableAt (by norm_num)).hasFDerivAt
    let v : E3 := Real.cos θ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      Real.sin θ • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
    have hlin : HasDerivAt (fun r : ℝ => cylPt r θ z) v ρ := by
      have heq : (fun r : ℝ => cylPt r θ z) = fun r => r • v + z • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
        ext r i; fin_cases i <;> simp [cylPt, v, EuclideanSpace.single]
      rw [heq]
      simpa using ((hasDerivAt_id' ρ).smul_const v).add_const (z • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    have hc := hfd.comp_hasDerivAt ρ hlin
    exact hc.congr_deriv (by simp [v, map_add, map_smul, smul_eq_mul, partialDeriv])
  have hchain_z : ∀ {f : E3 → ℝ} (hf : ContDiffOn ℝ 1 f (cylBore R_in)) (ρ θ z : ℝ),
      |ρ| < R' + δ / 2 →
      HasDerivAt (fun t : ℝ => f (cylPt ρ θ t)) (partialDeriv 2 f (cylPt ρ θ z)) z := by
    intro f hf ρ θ z hρ
    have hmem : cylPt ρ θ z ∈ cylBore R_in := lt_trans (hcylPt_mem hρ) hR_mid
    have hfd := ((hf.contDiffAt (hopen_in.mem_nhds hmem)).differentiableAt (by norm_num)).hasFDerivAt
    have hlin : HasDerivAt (fun t : ℝ => cylPt ρ θ t) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) z := by
      have heq : (fun t : ℝ => cylPt ρ θ t) = fun t =>
          cylPt ρ θ 0 + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
        ext t i; fin_cases i <;> simp [cylPt, EuclideanSpace.single]
      rw [heq]
      simpa using ((hasDerivAt_id' z).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add (cylPt ρ θ 0)
    exact hfd.comp_hasDerivAt z hlin
  have hd1_cd_u : ∀ k : Fin 3, ContDiffOn ℝ 1 (partialDeriv k u) (cylBore R_in) := fun k => by
    intro x hx
    have h1 : ContDiffAt ℝ 1 (partialDeriv k u) x := by
      unfold partialDeriv
      exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).contDiff.contDiffAt.comp x
        ((hu_cd.contDiffAt (hopen_in.mem_nhds hx)).fderiv_right (m := 1) (by norm_num))
    exact h1.contDiffWithinAt
  have hU_cd1 : ContDiffOn ℝ 1 u (cylBore R_in) := hu_cd.of_le (by norm_num)
  refine ⟨Uρ, Uρρ, Uz, Uzz, 4 * M0, by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Uniform `L^∞` bounds `≤ 4 * M0`
    intro ρ hρ z
    have hρ_lt : |ρ| < R' + δ / 2 := by rw [abs_of_nonneg hρ.1]; linarith [hρ.2]
    have hpi : 0 < Real.pi := Real.pi_pos
    have havg_bd : ∀ {f : ℝ → ℝ} {C : ℝ}, (∀ θ ∈ Set.uIoc (-Real.pi) Real.pi, ‖f θ‖ ≤ C) →
        |(1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, f θ| ≤ C := fun {f C} hf => by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hf
      rw [Real.norm_eq_abs, show |Real.pi - -Real.pi| = 2 * Real.pi by rw [abs_of_pos (by linarith)]; ring] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))
      have h3 : (1 / (2 * Real.pi)) * (C * (2 * Real.pi)) = C := by field_simp [hpi.ne']
      linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (havg_bd fun θ _ => by rw [Real.norm_eq_abs]; exact hbd_u (cylPt ρ θ z) (hcylPt_mem hρ_lt)).trans (by linarith)
    · refine (havg_bd (C := 2 * M0) fun θ _ => ?_).trans (by linarith)
      rw [Real.norm_eq_abs]
      have h1 := hbd_d1 0 (cylPt ρ θ z) (hcylPt_mem hρ_lt)
      have h2 := hbd_d1 1 (cylPt ρ θ z) (hcylPt_mem hρ_lt)
      have hc : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
      have hs : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
      calc |Real.cos θ * partialDeriv 0 u (cylPt ρ θ z) + Real.sin θ * partialDeriv 1 u (cylPt ρ θ z)|
          ≤ |Real.cos θ * partialDeriv 0 u (cylPt ρ θ z)| + |Real.sin θ * partialDeriv 1 u (cylPt ρ θ z)| := abs_add_le _ _
        _ = |Real.cos θ| * |partialDeriv 0 u (cylPt ρ θ z)| + |Real.sin θ| * |partialDeriv 1 u (cylPt ρ θ z)| := by
            rw [abs_mul, abs_mul]
        _ ≤ 1 * M0 + 1 * M0 := add_le_add (mul_le_mul hc h1 (abs_nonneg _) zero_le_one)
            (mul_le_mul hs h2 (abs_nonneg _) zero_le_one)
        _ = 2 * M0 := by ring
    · refine havg_bd (C := 4 * M0) fun θ _ => ?_
      rw [Real.norm_eq_abs]
      have h00 := hbd_d2 0 0 (cylPt ρ θ z) (hcylPt_mem hρ_lt)
      have h01 := hbd_d2 0 1 (cylPt ρ θ z) (hcylPt_mem hρ_lt)
      have h11 := hbd_d2 1 1 (cylPt ρ θ z) (hcylPt_mem hρ_lt)
      have hc : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
      have hs : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
      have hc2 : Real.cos θ ^ 2 ≤ 1 := by nlinarith [sq_abs (Real.cos θ), abs_nonneg (Real.cos θ)]
      have hs2 : Real.sin θ ^ 2 ≤ 1 := by nlinarith [sq_abs (Real.sin θ), abs_nonneg (Real.sin θ)]
      have hcs : |Real.cos θ * Real.sin θ| ≤ 1 := by
        rw [abs_mul]; exact (mul_le_mul hc hs (abs_nonneg _) zero_le_one).trans (by norm_num)
      calc |Real.cos θ ^ 2 * partialDeriv 0 (partialDeriv 0 u) (cylPt ρ θ z) +
              2 * Real.cos θ * Real.sin θ * partialDeriv 0 (partialDeriv 1 u) (cylPt ρ θ z) +
              Real.sin θ ^ 2 * partialDeriv 1 (partialDeriv 1 u) (cylPt ρ θ z)|
          ≤ |Real.cos θ ^ 2 * partialDeriv 0 (partialDeriv 0 u) (cylPt ρ θ z) +
              2 * Real.cos θ * Real.sin θ * partialDeriv 0 (partialDeriv 1 u) (cylPt ρ θ z)| +
              |Real.sin θ ^ 2 * partialDeriv 1 (partialDeriv 1 u) (cylPt ρ θ z)| := abs_add_le _ _
        _ ≤ |Real.cos θ ^ 2 * partialDeriv 0 (partialDeriv 0 u) (cylPt ρ θ z)| +
              |2 * (Real.cos θ * Real.sin θ) * partialDeriv 0 (partialDeriv 1 u) (cylPt ρ θ z)| +
              |Real.sin θ ^ 2 * partialDeriv 1 (partialDeriv 1 u) (cylPt ρ θ z)| := by
            have h := abs_add_le (Real.cos θ ^ 2 * partialDeriv 0 (partialDeriv 0 u) (cylPt ρ θ z))
              (2 * Real.cos θ * Real.sin θ * partialDeriv 0 (partialDeriv 1 u) (cylPt ρ θ z))
            have heq : 2 * Real.cos θ * Real.sin θ * partialDeriv 0 (partialDeriv 1 u) (cylPt ρ θ z) =
              2 * (Real.cos θ * Real.sin θ) * partialDeriv 0 (partialDeriv 1 u) (cylPt ρ θ z) := by ring
            rw [← heq]; linarith
        _ ≤ 1 * M0 + 2 * 1 * M0 + 1 * M0 := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.cos θ)), abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num,
              abs_mul (Real.sin θ ^ 2), abs_of_nonneg (sq_nonneg (Real.sin θ))]
            have ha := mul_le_mul hc2 h00 (abs_nonneg _) zero_le_one
            have hb := mul_le_mul (mul_le_mul_of_nonneg_left hcs zero_le_two) h01 (abs_nonneg _) (by norm_num)
            have hc' := mul_le_mul hs2 h11 (abs_nonneg _) zero_le_one
            linarith
        _ = 4 * M0 := by ring
    · exact (havg_bd fun θ _ => by rw [Real.norm_eq_abs]; exact hbd_d1 2 _ (hcylPt_mem hρ_lt)).trans (by linarith)
    · exact (havg_bd fun θ _ => by rw [Real.norm_eq_abs]; exact hbd_d2 2 2 _ (hcylPt_mem hρ_lt)).trans (by linarith)
  · -- Derivatives of `U` and `Uρ` with respect to `ρ`
    intro z ρ hρ
    let I := Set.Ioo (-(R' + δ / 2)) (R' + δ / 2)
    have hρI : ρ ∈ I := ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
    have hI_open : IsOpen I := isOpen_Ioo
    have hI_abs : ∀ r ∈ I, |r| < R' + δ / 2 := fun r hr => abs_lt.mpr hr
    have hμ_fin : IsFiniteMeasure (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    constructor
    · have heq : (fun r : ℝ => azimAvg u r z) = fun r =>
          (1 / (2 * Real.pi)) * ∫ θ in Set.Ioc (-Real.pi) Real.pi, u (cylPt r θ z) := by
        ext r; unfold azimAvg; rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      rw [heq]
      have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := I) (hI_open.mem_nhds hρI)
        (F := fun (r : ℝ) (θ : ℝ) => u (cylPt r θ z))
        (F' := fun (r : ℝ) (θ : ℝ) =>
          Real.cos θ * partialDeriv 0 u (cylPt r θ z) + Real.sin θ * partialDeriv 1 u (cylPt r θ z))
        (Filter.eventually_of_mem (hI_open.mem_nhds hρI) fun r hr =>
          (hu_cd.continuousOn.comp_continuous (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
            fun θ => lt_trans (hcylPt_mem (hI_abs r hr)) hR_mid).aestronglyMeasurable)
        ((hu_cd.continuousOn.comp_continuous (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
            fun θ => lt_trans (hcylPt_mem (hI_abs ρ hρI)) hR_mid).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (((Real.continuous_cos.mul ((hd1_cont 0).comp_continuous
            (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
            fun θ => lt_trans (hcylPt_mem (hI_abs ρ hρI)) hR_mid)).add
          (Real.continuous_sin.mul ((hd1_cont 1).comp_continuous
            (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
            fun θ => lt_trans (hcylPt_mem (hI_abs ρ hρI)) hR_mid))).aestronglyMeasurable)
        (ae_of_all _ fun θ r hr => by
          rw [Real.norm_eq_abs]
          have h1 := hbd_d1 0 (cylPt r θ z) (hcylPt_mem (hI_abs r hr))
          have h2 := hbd_d1 1 (cylPt r θ z) (hcylPt_mem (hI_abs r hr))
          calc |Real.cos θ * partialDeriv 0 u (cylPt r θ z) + Real.sin θ * partialDeriv 1 u (cylPt r θ z)|
              ≤ |Real.cos θ| * |partialDeriv 0 u (cylPt r θ z)| + |Real.sin θ| * |partialDeriv 1 u (cylPt r θ z)| := by
                rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
            _ ≤ 1 * M0 + 1 * M0 := add_le_add (mul_le_mul (Real.abs_cos_le_one θ) h1 (abs_nonneg _) zero_le_one)
                (mul_le_mul (Real.abs_sin_le_one θ) h2 (abs_nonneg _) zero_le_one)
            _ = 2 * M0 := by ring)
        (integrable_const (μ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)) (2 * M0))
        (ae_of_all _ fun θ r hr => hchain_ρ hU_cd1 r θ z (hI_abs r hr))).2.const_mul (1 / (2 * Real.pi))
      have hUρ_eq : Uρ ρ z = (1 / (2 * Real.pi)) * ∫ θ in Set.Ioc (-Real.pi) Real.pi,
          (Real.cos θ * partialDeriv 0 u (cylPt ρ θ z) + Real.sin θ * partialDeriv 1 u (cylPt ρ θ z)) := by
        dsimp only [Uρ]; rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      rwa [← hUρ_eq] at hd
    · have heq : (fun r : ℝ => Uρ r z) = fun r =>
          (1 / (2 * Real.pi)) * ∫ θ in Set.Ioc (-Real.pi) Real.pi,
            (Real.cos θ * partialDeriv 0 u (cylPt r θ z) + Real.sin θ * partialDeriv 1 u (cylPt r θ z)) := by
        ext r; dsimp only [Uρ]; rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      rw [heq]
      have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := I) (hI_open.mem_nhds hρI)
        (F := fun (r : ℝ) (θ : ℝ) =>
          Real.cos θ * partialDeriv 0 u (cylPt r θ z) + Real.sin θ * partialDeriv 1 u (cylPt r θ z))
        (F' := fun (r : ℝ) (θ : ℝ) =>
          Real.cos θ ^ 2 * partialDeriv 0 (partialDeriv 0 u) (cylPt r θ z) +
          2 * Real.cos θ * Real.sin θ * partialDeriv 0 (partialDeriv 1 u) (cylPt r θ z) +
          Real.sin θ ^ 2 * partialDeriv 1 (partialDeriv 1 u) (cylPt r θ z))
        (Filter.eventually_of_mem (hI_open.mem_nhds hρI) fun r hr =>
          ((Real.continuous_cos.mul ((hd1_cont 0).comp_continuous
            (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
            fun θ => lt_trans (hcylPt_mem (hI_abs r hr)) hR_mid)).add
          (Real.continuous_sin.mul ((hd1_cont 1).comp_continuous
            (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
            fun θ => lt_trans (hcylPt_mem (hI_abs r hr)) hR_mid))).aestronglyMeasurable)
        (((Real.continuous_cos.mul ((hd1_cont 0).comp_continuous
            (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
            fun θ => lt_trans (hcylPt_mem (hI_abs ρ hρI)) hR_mid)).add
          (Real.continuous_sin.mul ((hd1_cont 1).comp_continuous
            (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
            fun θ => lt_trans (hcylPt_mem (hI_abs ρ hρI)) hR_mid))).continuousOn.integrableOn_Icc.mono_set
            Set.Ioc_subset_Icc_self)
        ((((Real.continuous_cos.pow 2).mul ((hd2_cont 0 0).comp_continuous
            (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
            fun θ => lt_trans (hcylPt_mem (hI_abs ρ hρI)) hR_mid)).add
          (((continuous_const.mul Real.continuous_cos).mul Real.continuous_sin).mul ((hd2_cont 0 1).comp_continuous
            (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
            fun θ => lt_trans (hcylPt_mem (hI_abs ρ hρI)) hR_mid))).add
          ((Real.continuous_sin.pow 2).mul ((hd2_cont 1 1).comp_continuous
            (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
            fun θ => lt_trans (hcylPt_mem (hI_abs ρ hρI)) hR_mid))).aestronglyMeasurable
        (ae_of_all _ fun θ r hr => by
          rw [Real.norm_eq_abs]
          have h00 := hbd_d2 0 0 (cylPt r θ z) (hcylPt_mem (hI_abs r hr))
          have h01 := hbd_d2 0 1 (cylPt r θ z) (hcylPt_mem (hI_abs r hr))
          have h11 := hbd_d2 1 1 (cylPt r θ z) (hcylPt_mem (hI_abs r hr))
          have hc2 : Real.cos θ ^ 2 ≤ 1 := by nlinarith [sq_abs (Real.cos θ), abs_nonneg (Real.cos θ), Real.abs_cos_le_one θ]
          have hs2 : Real.sin θ ^ 2 ≤ 1 := by nlinarith [sq_abs (Real.sin θ), abs_nonneg (Real.sin θ), Real.abs_sin_le_one θ]
          have hcs : |Real.cos θ * Real.sin θ| ≤ 1 := by
            rw [abs_mul]; exact (mul_le_mul (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ) (abs_nonneg _) zero_le_one).trans (by norm_num)
          calc |Real.cos θ ^ 2 * partialDeriv 0 (partialDeriv 0 u) (cylPt r θ z) +
                  2 * Real.cos θ * Real.sin θ * partialDeriv 0 (partialDeriv 1 u) (cylPt r θ z) +
                  Real.sin θ ^ 2 * partialDeriv 1 (partialDeriv 1 u) (cylPt r θ z)|
              ≤ |Real.cos θ ^ 2 * partialDeriv 0 (partialDeriv 0 u) (cylPt r θ z)| +
                  |2 * (Real.cos θ * Real.sin θ) * partialDeriv 0 (partialDeriv 1 u) (cylPt r θ z)| +
                  |Real.sin θ ^ 2 * partialDeriv 1 (partialDeriv 1 u) (cylPt r θ z)| := by
                have h1 := abs_add_le (Real.cos θ ^ 2 * partialDeriv 0 (partialDeriv 0 u) (cylPt r θ z) +
                  2 * Real.cos θ * Real.sin θ * partialDeriv 0 (partialDeriv 1 u) (cylPt r θ z))
                  (Real.sin θ ^ 2 * partialDeriv 1 (partialDeriv 1 u) (cylPt r θ z))
                have h2 := abs_add_le (Real.cos θ ^ 2 * partialDeriv 0 (partialDeriv 0 u) (cylPt r θ z))
                  (2 * Real.cos θ * Real.sin θ * partialDeriv 0 (partialDeriv 1 u) (cylPt r θ z))
                have heq2 : 2 * Real.cos θ * Real.sin θ * partialDeriv 0 (partialDeriv 1 u) (cylPt r θ z) =
                  2 * (Real.cos θ * Real.sin θ) * partialDeriv 0 (partialDeriv 1 u) (cylPt r θ z) := by ring
                rw [← heq2]; linarith
            _ ≤ 4 * M0 := by
                rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.cos θ)), abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num,
                  abs_mul (Real.sin θ ^ 2), abs_of_nonneg (sq_nonneg (Real.sin θ))]
                have ha := mul_le_mul hc2 h00 (abs_nonneg _) zero_le_one
                have hb := mul_le_mul (mul_le_mul_of_nonneg_left hcs zero_le_two) h01 (abs_nonneg _) (by norm_num)
                have hc' := mul_le_mul hs2 h11 (abs_nonneg _) zero_le_one
                linarith)
        (integrable_const (μ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)) (4 * M0))
        (ae_of_all _ fun θ r hr => by
          have ha := (hchain_ρ (hd1_cd_u 0) r θ z (hI_abs r hr)).const_mul (Real.cos θ)
          have hb := (hchain_ρ (hd1_cd_u 1) r θ z (hI_abs r hr)).const_mul (Real.sin θ)
          exact (ha.add hb).congr_deriv (by
            rw [hsymm_u 1 0 _ (lt_trans (hcylPt_mem (hI_abs r hr)) hR_mid)]; ring))).2.const_mul (1 / (2 * Real.pi))
      have hUρρ_eq : Uρρ ρ z = (1 / (2 * Real.pi)) * ∫ θ in Set.Ioc (-Real.pi) Real.pi,
          (Real.cos θ ^ 2 * partialDeriv 0 (partialDeriv 0 u) (cylPt ρ θ z) +
           2 * Real.cos θ * Real.sin θ * partialDeriv 0 (partialDeriv 1 u) (cylPt ρ θ z) +
           Real.sin θ ^ 2 * partialDeriv 1 (partialDeriv 1 u) (cylPt ρ θ z)) := by
        dsimp only [Uρρ]; rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      rwa [← hUρρ_eq] at hd
  · -- Derivatives of `U` and `Uz` with respect to `z`
    intro ρ hρ z
    have hρ_lt : |ρ| < R' + δ / 2 := by rw [abs_of_nonneg hρ.1]; linarith [hρ.2]
    have hμ_fin : IsFiniteMeasure (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    constructor
    · have heq : (fun t : ℝ => azimAvg u ρ t) = fun t =>
          (1 / (2 * Real.pi)) * ∫ θ in Set.Ioc (-Real.pi) Real.pi, u (cylPt ρ θ t) := by
        ext t; unfold azimAvg; rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      rw [heq]
      have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) (Filter.univ_mem : Set.univ ∈ 𝓝 z)
        (F := fun (t : ℝ) (θ : ℝ) => u (cylPt ρ θ t))
        (F' := fun (t : ℝ) (θ : ℝ) => partialDeriv 2 u (cylPt ρ θ t))
        (Eventually.of_forall fun t =>
          (hu_cd.continuousOn.comp_continuous (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
            fun θ => lt_trans (hcylPt_mem hρ_lt) hR_mid).aestronglyMeasurable)
        ((hu_cd.continuousOn.comp_continuous (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
            fun θ => lt_trans (hcylPt_mem hρ_lt) hR_mid).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (((hd1_cont 2).comp_continuous (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
            fun θ => lt_trans (hcylPt_mem hρ_lt) hR_mid).aestronglyMeasurable)
        (ae_of_all _ fun θ t _ => by rw [Real.norm_eq_abs]; exact hbd_d1 2 (cylPt ρ θ t) (hcylPt_mem hρ_lt))
        (integrable_const (μ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)) M0)
        (ae_of_all _ fun θ t _ => hchain_z hU_cd1 ρ θ t hρ_lt)).2.const_mul (1 / (2 * Real.pi))
      have hUz_eq : Uz ρ z = (1 / (2 * Real.pi)) * ∫ θ in Set.Ioc (-Real.pi) Real.pi, partialDeriv 2 u (cylPt ρ θ z) := by
        dsimp only [Uz]; rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      rwa [← hUz_eq] at hd
    · have heq : (fun t : ℝ => Uz ρ t) = fun t =>
          (1 / (2 * Real.pi)) * ∫ θ in Set.Ioc (-Real.pi) Real.pi, partialDeriv 2 u (cylPt ρ θ t) := by
        ext t; dsimp only [Uz]; rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      rw [heq]
      have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) (Filter.univ_mem : Set.univ ∈ 𝓝 z)
        (F := fun (t : ℝ) (θ : ℝ) => partialDeriv 2 u (cylPt ρ θ t))
        (F' := fun (t : ℝ) (θ : ℝ) => partialDeriv 2 (partialDeriv 2 u) (cylPt ρ θ t))
        (Eventually.of_forall fun t =>
          ((hd1_cont 2).comp_continuous (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
            fun θ => lt_trans (hcylPt_mem hρ_lt) hR_mid).aestronglyMeasurable)
        (((hd1_cont 2).comp_continuous (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
            fun θ => lt_trans (hcylPt_mem hρ_lt) hR_mid).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (((hd2_cont 2 2).comp_continuous (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
            fun θ => lt_trans (hcylPt_mem hρ_lt) hR_mid).aestronglyMeasurable)
        (ae_of_all _ fun θ t _ => by rw [Real.norm_eq_abs]; exact hbd_d2 2 2 (cylPt ρ θ t) (hcylPt_mem hρ_lt))
        (integrable_const (μ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)) M0)
        (ae_of_all _ fun θ t _ => hchain_z (hd1_cd_u 2) ρ θ t hρ_lt)).2.const_mul (1 / (2 * Real.pi))
      have hUzz_eq : Uzz ρ z = (1 / (2 * Real.pi)) * ∫ θ in Set.Ioc (-Real.pi) Real.pi,
          partialDeriv 2 (partialDeriv 2 u) (cylPt ρ θ z) := by
        dsimp only [Uzz]; rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      rwa [← hUzz_eq] at hd
  · -- Continuity in `z` for fixed `ρ ∈ [0, R']`
    intro ρ hρ
    have hρ_lt : |ρ| < R' + δ / 2 := by rw [abs_of_nonneg hρ.1]; linarith [hρ.2]
    have hμ_fin : IsFiniteMeasure (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    have hcont_avg : ∀ {F : ℝ → ℝ → ℝ} {C : ℝ},
        (∀ z : ℝ, Continuous (fun θ => F θ z)) →
        (∀ θ : ℝ, Continuous (fun z => F θ z)) →
        (∀ θ z : ℝ, |F θ z| ≤ C) →
        Continuous (fun z : ℝ => (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, F θ z) := fun {F C} hFθ hFz hFb => by
      have heq : (fun z : ℝ => (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, F θ z) =
          fun z => (1 / (2 * Real.pi)) * ∫ θ in Set.Ioc (-Real.pi) Real.pi, F θ z := by
        ext z; rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      rw [heq]
      exact continuous_const.mul (continuous_of_dominated (bound := fun _ => C)
        (fun z => (hFθ z).aestronglyMeasurable)
        (fun z => ae_of_all _ fun θ => by rw [Real.norm_eq_abs]; exact hFb θ z)
        (integrable_const C) (ae_of_all _ hFz))
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact hcont_avg (fun z => hu_cd.continuousOn.comp_continuous
          (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
          fun θ => lt_trans (hcylPt_mem hρ_lt) hR_mid)
        (fun θ => hu_cd.continuousOn.comp_continuous
          (hcylPt_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
          fun z => lt_trans (hcylPt_mem hρ_lt) hR_mid)
        (fun θ z => hbd_u _ (hcylPt_mem hρ_lt))
    · exact hcont_avg (fun z => (Real.continuous_cos.mul ((hd1_cont 0).comp_continuous
            (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
            fun θ => lt_trans (hcylPt_mem hρ_lt) hR_mid)).add
          (Real.continuous_sin.mul ((hd1_cont 1).comp_continuous
            (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
            fun θ => lt_trans (hcylPt_mem hρ_lt) hR_mid)))
        (fun θ => (continuous_const.mul ((hd1_cont 0).comp_continuous
            (hcylPt_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
            fun z => lt_trans (hcylPt_mem hρ_lt) hR_mid)).add
          (continuous_const.mul ((hd1_cont 1).comp_continuous
            (hcylPt_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
            fun z => lt_trans (hcylPt_mem hρ_lt) hR_mid)))
        (fun θ z => by
          calc |Real.cos θ * partialDeriv 0 u (cylPt ρ θ z) + Real.sin θ * partialDeriv 1 u (cylPt ρ θ z)|
              ≤ |Real.cos θ| * |partialDeriv 0 u (cylPt ρ θ z)| + |Real.sin θ| * |partialDeriv 1 u (cylPt ρ θ z)| := by
                rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
            _ ≤ 2 * M0 := by
                have h1 := mul_le_mul (Real.abs_cos_le_one θ) (hbd_d1 0 (cylPt ρ θ z) (hcylPt_mem hρ_lt)) (abs_nonneg _) zero_le_one
                have h2 := mul_le_mul (Real.abs_sin_le_one θ) (hbd_d1 1 (cylPt ρ θ z) (hcylPt_mem hρ_lt)) (abs_nonneg _) zero_le_one
                linarith)
    · exact hcont_avg (fun z => (((Real.continuous_cos.pow 2).mul ((hd2_cont 0 0).comp_continuous
            (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
            fun θ => lt_trans (hcylPt_mem hρ_lt) hR_mid)).add
          (((continuous_const.mul Real.continuous_cos).mul Real.continuous_sin).mul ((hd2_cont 0 1).comp_continuous
            (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
            fun θ => lt_trans (hcylPt_mem hρ_lt) hR_mid))).add
          ((Real.continuous_sin.pow 2).mul ((hd2_cont 1 1).comp_continuous
            (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
            fun θ => lt_trans (hcylPt_mem hρ_lt) hR_mid)))
        (fun θ => ((continuous_const.mul ((hd2_cont 0 0).comp_continuous
            (hcylPt_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
            fun z => lt_trans (hcylPt_mem hρ_lt) hR_mid)).add
          (continuous_const.mul ((hd2_cont 0 1).comp_continuous
            (hcylPt_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
            fun z => lt_trans (hcylPt_mem hρ_lt) hR_mid))).add
          (continuous_const.mul ((hd2_cont 1 1).comp_continuous
            (hcylPt_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
            fun z => lt_trans (hcylPt_mem hρ_lt) hR_mid)))
        (fun θ z => by
          have hc2 : Real.cos θ ^ 2 ≤ 1 := by nlinarith [sq_abs (Real.cos θ), abs_nonneg (Real.cos θ), Real.abs_cos_le_one θ]
          have hs2 : Real.sin θ ^ 2 ≤ 1 := by nlinarith [sq_abs (Real.sin θ), abs_nonneg (Real.sin θ), Real.abs_sin_le_one θ]
          have hcs : |Real.cos θ * Real.sin θ| ≤ 1 := by
            rw [abs_mul]; exact (mul_le_mul (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ) (abs_nonneg _) zero_le_one).trans (by norm_num)
          calc |Real.cos θ ^ 2 * partialDeriv 0 (partialDeriv 0 u) (cylPt ρ θ z) +
                  2 * Real.cos θ * Real.sin θ * partialDeriv 0 (partialDeriv 1 u) (cylPt ρ θ z) +
                  Real.sin θ ^ 2 * partialDeriv 1 (partialDeriv 1 u) (cylPt ρ θ z)|
              ≤ |Real.cos θ ^ 2 * partialDeriv 0 (partialDeriv 0 u) (cylPt ρ θ z)| +
                  |2 * (Real.cos θ * Real.sin θ) * partialDeriv 0 (partialDeriv 1 u) (cylPt ρ θ z)| +
                  |Real.sin θ ^ 2 * partialDeriv 1 (partialDeriv 1 u) (cylPt ρ θ z)| := by
                have h1 := abs_add_le (Real.cos θ ^ 2 * partialDeriv 0 (partialDeriv 0 u) (cylPt ρ θ z) +
                  2 * Real.cos θ * Real.sin θ * partialDeriv 0 (partialDeriv 1 u) (cylPt ρ θ z))
                  (Real.sin θ ^ 2 * partialDeriv 1 (partialDeriv 1 u) (cylPt ρ θ z))
                have h2 := abs_add_le (Real.cos θ ^ 2 * partialDeriv 0 (partialDeriv 0 u) (cylPt ρ θ z))
                  (2 * Real.cos θ * Real.sin θ * partialDeriv 0 (partialDeriv 1 u) (cylPt ρ θ z))
                have heq2 : 2 * Real.cos θ * Real.sin θ * partialDeriv 0 (partialDeriv 1 u) (cylPt ρ θ z) =
                  2 * (Real.cos θ * Real.sin θ) * partialDeriv 0 (partialDeriv 1 u) (cylPt ρ θ z) := by ring
                rw [← heq2]; linarith
            _ ≤ 4 * M0 := by
                rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.cos θ)), abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num,
                  abs_mul (Real.sin θ ^ 2), abs_of_nonneg (sq_nonneg (Real.sin θ))]
                have ha := mul_le_mul hc2 (hbd_d2 0 0 (cylPt ρ θ z) (hcylPt_mem hρ_lt)) (abs_nonneg _) zero_le_one
                have hb := mul_le_mul (mul_le_mul_of_nonneg_left hcs zero_le_two) (hbd_d2 0 1 (cylPt ρ θ z) (hcylPt_mem hρ_lt)) (abs_nonneg _) (by norm_num)
                have hc' := mul_le_mul hs2 (hbd_d2 1 1 (cylPt ρ θ z) (hcylPt_mem hρ_lt)) (abs_nonneg _) zero_le_one
                linarith)
    · exact hcont_avg (fun z => (hd1_cont 2).comp_continuous
          (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
          fun θ => lt_trans (hcylPt_mem hρ_lt) hR_mid)
        (fun θ => (hd1_cont 2).comp_continuous
          (hcylPt_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
          fun z => lt_trans (hcylPt_mem hρ_lt) hR_mid)
        (fun θ z => hbd_d1 2 _ (hcylPt_mem hρ_lt))
    · exact hcont_avg (fun z => (hd2_cont 2 2).comp_continuous
          (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
          fun θ => lt_trans (hcylPt_mem hρ_lt) hR_mid)
        (fun θ => (hd2_cont 2 2).comp_continuous
          (hcylPt_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
          fun z => lt_trans (hcylPt_mem hρ_lt) hR_mid)
        (fun θ z => hbd_d2 2 2 _ (hcylPt_mem hρ_lt))
  · -- Continuity in `ρ` on `[0, R']` for fixed `z`
    intro z
    have hμ_fin : IsFiniteMeasure (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    have hcont_ρ : ∀ {F : ℝ → ℝ → ℝ} {C : ℝ},
        (∀ ρ ∈ Set.Icc (0 : ℝ) R', Continuous (fun θ => F θ ρ)) →
        (∀ θ : ℝ, ContinuousOn (fun ρ => F θ ρ) (Set.Icc 0 R')) →
        (∀ θ : ℝ, ∀ ρ ∈ Set.Icc (0 : ℝ) R', |F θ ρ| ≤ C) →
        ContinuousOn (fun ρ : ℝ => (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, F θ ρ) (Set.Icc 0 R') :=
      fun {F C} hFθ hFρ hFb => by
        have heq : (fun ρ : ℝ => (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, F θ ρ) =
            fun ρ => (1 / (2 * Real.pi)) * ∫ θ in Set.Ioc (-Real.pi) Real.pi, F θ ρ := by
          ext ρ; rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
        rw [heq]
        exact continuousOn_const.mul (continuousOn_of_dominated (bound := fun _ => C)
          (fun ρ hρ => (hFθ ρ hρ).aestronglyMeasurable)
          (fun ρ hρ => ae_of_all _ fun θ => by rw [Real.norm_eq_abs]; exact hFb θ ρ hρ)
          (integrable_const C) (ae_of_all _ hFρ))
    refine ⟨?_, ?_, ?_⟩
    · exact hcont_ρ (C := M0)
        (fun ρ hρ => hu_cd.continuousOn.comp_continuous
          (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
          fun θ => lt_trans (hcylPt_mem (by rw [abs_of_nonneg hρ.1]; linarith [hρ.2])) hR_mid)
        (fun θ => hu_cd.continuousOn.comp
          (hcylPt_cont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).continuousOn
          fun ρ hρ => lt_trans (hcylPt_mem (by change |ρ| < R' + δ / 2; rw [abs_of_nonneg hρ.1]; linarith [hρ.2])) hR_mid)
        (fun θ ρ hρ => hbd_u (cylPt ρ θ z) (hcylPt_mem (by rw [abs_of_nonneg hρ.1]; linarith [hρ.2])))
    · exact hcont_ρ (C := 2 * M0)
        (fun ρ hρ => (Real.continuous_cos.mul ((hd1_cont 0).comp_continuous
            (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
            fun θ => lt_trans (hcylPt_mem (by rw [abs_of_nonneg hρ.1]; linarith [hρ.2])) hR_mid)).add
          (Real.continuous_sin.mul ((hd1_cont 1).comp_continuous
            (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
            fun θ => lt_trans (hcylPt_mem (by rw [abs_of_nonneg hρ.1]; linarith [hρ.2])) hR_mid)))
        (fun θ => (continuousOn_const.mul ((hd1_cont 0).comp
            (hcylPt_cont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).continuousOn
            fun ρ hρ => lt_trans (hcylPt_mem (by change |ρ| < R' + δ / 2; rw [abs_of_nonneg hρ.1]; linarith [hρ.2])) hR_mid)).add
          (continuousOn_const.mul ((hd1_cont 1).comp
            (hcylPt_cont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).continuousOn
            fun ρ hρ => lt_trans (hcylPt_mem (by change |ρ| < R' + δ / 2; rw [abs_of_nonneg hρ.1]; linarith [hρ.2])) hR_mid)))
        (fun θ ρ hρ => by
          have h1 := mul_le_mul (Real.abs_cos_le_one θ) (hbd_d1 0 (cylPt ρ θ z) (hcylPt_mem (by rw [abs_of_nonneg hρ.1]; linarith [hρ.2]))) (abs_nonneg _) zero_le_one
          have h2 := mul_le_mul (Real.abs_sin_le_one θ) (hbd_d1 1 (cylPt ρ θ z) (hcylPt_mem (by rw [abs_of_nonneg hρ.1]; linarith [hρ.2]))) (abs_nonneg _) zero_le_one
          have h3 := abs_add_le (Real.cos θ * partialDeriv 0 u (cylPt ρ θ z)) (Real.sin θ * partialDeriv 1 u (cylPt ρ θ z))
          rw [abs_mul, abs_mul] at h3; linarith)
    · exact hcont_ρ (C := 4 * M0)
        (fun ρ hρ => (((Real.continuous_cos.pow 2).mul ((hd2_cont 0 0).comp_continuous
            (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
            fun θ => lt_trans (hcylPt_mem (by rw [abs_of_nonneg hρ.1]; linarith [hρ.2])) hR_mid)).add
          (((continuous_const.mul Real.continuous_cos).mul Real.continuous_sin).mul ((hd2_cont 0 1).comp_continuous
            (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
            fun θ => lt_trans (hcylPt_mem (by rw [abs_of_nonneg hρ.1]; linarith [hρ.2])) hR_mid))).add
          ((Real.continuous_sin.pow 2).mul ((hd2_cont 1 1).comp_continuous
            (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
            fun θ => lt_trans (hcylPt_mem (by rw [abs_of_nonneg hρ.1]; linarith [hρ.2])) hR_mid)))
        (fun θ => ((continuousOn_const.mul ((hd2_cont 0 0).comp
            (hcylPt_cont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).continuousOn
            fun ρ hρ => lt_trans (hcylPt_mem (by change |ρ| < R' + δ / 2; rw [abs_of_nonneg hρ.1]; linarith [hρ.2])) hR_mid)).add
          (continuousOn_const.mul ((hd2_cont 0 1).comp
            (hcylPt_cont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).continuousOn
            fun ρ hρ => lt_trans (hcylPt_mem (by change |ρ| < R' + δ / 2; rw [abs_of_nonneg hρ.1]; linarith [hρ.2])) hR_mid))).add
          (continuousOn_const.mul ((hd2_cont 1 1).comp
            (hcylPt_cont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).continuousOn
            fun ρ hρ => lt_trans (hcylPt_mem (by change |ρ| < R' + δ / 2; rw [abs_of_nonneg hρ.1]; linarith [hρ.2])) hR_mid)))
        (fun θ ρ hρ => by
          have hρ_lt : |ρ| < R' + δ / 2 := by rw [abs_of_nonneg hρ.1]; linarith [hρ.2]
          have hc2 : Real.cos θ ^ 2 ≤ 1 := by nlinarith [sq_abs (Real.cos θ), abs_nonneg (Real.cos θ), Real.abs_cos_le_one θ]
          have hs2 : Real.sin θ ^ 2 ≤ 1 := by nlinarith [sq_abs (Real.sin θ), abs_nonneg (Real.sin θ), Real.abs_sin_le_one θ]
          have hcs : |Real.cos θ * Real.sin θ| ≤ 1 := by
            rw [abs_mul]; exact (mul_le_mul (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ) (abs_nonneg _) zero_le_one).trans (by norm_num)
          calc |Real.cos θ ^ 2 * partialDeriv 0 (partialDeriv 0 u) (cylPt ρ θ z) +
                  2 * Real.cos θ * Real.sin θ * partialDeriv 0 (partialDeriv 1 u) (cylPt ρ θ z) +
                  Real.sin θ ^ 2 * partialDeriv 1 (partialDeriv 1 u) (cylPt ρ θ z)|
              ≤ |Real.cos θ ^ 2 * partialDeriv 0 (partialDeriv 0 u) (cylPt ρ θ z)| +
                  |2 * (Real.cos θ * Real.sin θ) * partialDeriv 0 (partialDeriv 1 u) (cylPt ρ θ z)| +
                  |Real.sin θ ^ 2 * partialDeriv 1 (partialDeriv 1 u) (cylPt ρ θ z)| := by
                have h1 := abs_add_le (Real.cos θ ^ 2 * partialDeriv 0 (partialDeriv 0 u) (cylPt ρ θ z) +
                  2 * Real.cos θ * Real.sin θ * partialDeriv 0 (partialDeriv 1 u) (cylPt ρ θ z))
                  (Real.sin θ ^ 2 * partialDeriv 1 (partialDeriv 1 u) (cylPt ρ θ z))
                have h2 := abs_add_le (Real.cos θ ^ 2 * partialDeriv 0 (partialDeriv 0 u) (cylPt ρ θ z))
                  (2 * Real.cos θ * Real.sin θ * partialDeriv 0 (partialDeriv 1 u) (cylPt ρ θ z))
                have heq2 : 2 * Real.cos θ * Real.sin θ * partialDeriv 0 (partialDeriv 1 u) (cylPt ρ θ z) =
                  2 * (Real.cos θ * Real.sin θ) * partialDeriv 0 (partialDeriv 1 u) (cylPt ρ θ z) := by ring
                rw [← heq2]; linarith
            _ ≤ 4 * M0 := by
                rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.cos θ)), abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num,
                  abs_mul (Real.sin θ ^ 2), abs_of_nonneg (sq_nonneg (Real.sin θ))]
                have ha := mul_le_mul hc2 (hbd_d2 0 0 (cylPt ρ θ z) (hcylPt_mem hρ_lt)) (abs_nonneg _) zero_le_one
                have hb := mul_le_mul (mul_le_mul_of_nonneg_left hcs zero_le_two) (hbd_d2 0 1 (cylPt ρ θ z) (hcylPt_mem hρ_lt)) (abs_nonneg _) (by norm_num)
                have hc' := mul_le_mul hs2 (hbd_d2 1 1 (cylPt ρ θ z) (hcylPt_mem hρ_lt)) (abs_nonneg _) zero_le_one
                linarith)
  · -- `U ρ ∈ L²(ℝ)` and `U ρ, Uz ρ → 0` as `z → ±∞`
    intro ρ hρ
    have hρ_lt : |ρ| < R' + δ / 2 := by rw [abs_of_nonneg hρ.1]; linarith [hρ.2]
    have hμ_fin : IsFiniteMeasure (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    have hU_cont : Continuous (azimAvg u ρ) := by
      have heq : azimAvg u ρ = fun z => (1 / (2 * Real.pi)) * ∫ θ in Set.Ioc (-Real.pi) Real.pi, u (cylPt ρ θ z) := by
        ext z; unfold azimAvg; rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      rw [heq]
      exact continuous_const.mul (continuous_of_dominated (bound := fun _ => M0)
        (fun z => (hu_cd.continuousOn.comp_continuous
          (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
          fun θ => lt_trans (hcylPt_mem hρ_lt) hR_mid).aestronglyMeasurable)
        (fun z => ae_of_all _ fun θ => by rw [Real.norm_eq_abs]; exact hbd_u _ (hcylPt_mem hρ_lt))
        (integrable_const M0)
        (ae_of_all _ fun θ => hu_cd.continuousOn.comp_continuous
          (hcylPt_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
          fun z => lt_trans (hcylPt_mem hρ_lt) hR_mid))
    have hU_L2 : MemLp (azimAvg u ρ) 2 volume := by
      -- Pointwise slab bound via `conv_cyl_bounds`: `|u(cylPt ρ θ z)|² ≤ Cφ * ∫_{|y₂-z|<δ/2} u²` independent of `θ`!
      -- Even simpler: integrate `u(cylPt ρ θ z)² ≤ Cφ * ∫_{ball (cylPt ρ θ z) (δ/2)} u² ≤ Cφ * ∫_{|y₂-z|<δ/2} u²`!
      -- Actually `hb0.2.2.2 (ρ * cos θ) (ρ * sin θ)` already gives `u(cylPt ρ θ ·) ∈ L²` —
      -- and the slab bound `Cφ * ∫_{|y₂-z|<δ/2} u²` is INDEPENDENT OF `θ`, so `U(ρ, z)² ≤ Cφ * ∫_{|y₂-z|<δ/2} u²`!
      have hslab : ∀ z : ℝ, azimAvg u ρ z ^ 2 ≤
          (∫ w : E3, φ w ^ 2) * ∫ y : E3,
            (Set.Ioo (z - δ / 2) (z + δ / 2)).indicator (fun _ => (1 : ℝ)) (y 2) *
              (cylBore R_in).indicator (fun w => u w ^ 2) y := fun z => by
        have hCφ_nn : 0 ≤ ∫ w : E3, φ w ^ 2 := integral_nonneg fun w => sq_nonneg _
        have hcb_meas : MeasurableSet (cylBore R_in) := hopen_in.measurableSet
        have hu2_int : Integrable ((cylBore R_in).indicator fun w : E3 => u w ^ 2) volume := by
          rw [integrable_indicator_iff hcb_meas]; exact hu_L2.integrable_sq
        let S_z := ∫ y : E3, (Set.Ioo (z - δ / 2) (z + δ / 2)).indicator (fun _ => (1 : ℝ)) (y 2) *
          (cylBore R_in).indicator (fun w => u w ^ 2) y
        have hS_nn : 0 ≤ S_z := integral_nonneg fun y => by
          have h1 : 0 ≤ (Set.Ioo (z - δ / 2) (z + δ / 2)).indicator (fun _ => (1 : ℝ)) (y 2) := by
            by_cases h : y 2 ∈ Set.Ioo (z - δ / 2) (z + δ / 2) <;> simp [h]
          have h2 : 0 ≤ (cylBore R_in).indicator (fun w => u w ^ 2) y := by
            by_cases h : y ∈ cylBore R_in <;> simp [h, sq_nonneg]
          exact mul_nonneg h1 h2
        have hpt : ∀ θ : ℝ, |u (cylPt ρ θ z)| ≤ Real.sqrt ((∫ w : E3, φ w ^ 2) * S_z) := fun θ => by
          have h1 := hb0.2.1 (cylPt ρ θ z)
          dsimp only at h1
          rw [← hφ_repr (cylPt ρ θ z) (hcylPt_mem hρ_lt)] at h1
          have hball_le : ∫ y in Metric.ball (cylPt ρ θ z) (δ / 2),
              (cylBore R_in).indicator (fun w => u w ^ 2) y ≤ S_z := by
            rw [← integral_indicator Metric.isOpen_ball.measurableSet]
            have hint_s : Integrable (fun y : E3 =>
                (Set.Ioo (z - δ / 2) (z + δ / 2)).indicator (fun _ => (1 : ℝ)) (y 2) *
                  (cylBore R_in).indicator (fun w => u w ^ 2) y) volume := by
              refine hu2_int.mono'
                (((measurable_const.indicator measurableSet_Ioo).comp
                  (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.measurable).aestronglyMeasurable.mul
                  hu2_int.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
              have hu2_nn : 0 ≤ (cylBore R_in).indicator (fun w => u w ^ 2) y := by
                by_cases h : y ∈ cylBore R_in <;> simp [h, sq_nonneg]
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hu2_nn]
              by_cases h : y 2 ∈ Set.Ioo (z - δ / 2) (z + δ / 2) <;> simp [h, hu2_nn]
            refine integral_mono (hu2_int.indicator Metric.isOpen_ball.measurableSet) hint_s fun y => ?_
            have hu2_nn : 0 ≤ (cylBore R_in).indicator (fun w => u w ^ 2) y := by
              by_cases h : y ∈ cylBore R_in <;> simp [h, sq_nonneg]
            by_cases hy : y ∈ Metric.ball (cylPt ρ θ z) (δ / 2)
            · have hlt : ‖y - cylPt ρ θ z‖ < δ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
              have hcoord : |y 2 - z| ≤ ‖y - cylPt ρ θ z‖ := by
                have hsq : |y 2 - z| ^ 2 ≤ ‖y - cylPt ρ θ z‖ ^ 2 := by
                  rw [sq_abs, EuclideanSpace.norm_sq_eq]; simp [cylPt, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
                  nlinarith [sq_nonneg (y 0 - ρ * Real.cos θ), sq_nonneg (y 1 - ρ * Real.sin θ)]
                exact le_of_sq_le_sq hsq (norm_nonneg _)
              have habs := abs_sub_lt_iff.mp (lt_of_le_of_lt hcoord hlt)
              rw [Set.indicator_of_mem hy,
                Set.indicator_of_mem (s := Set.Ioo (z - δ / 2) (z + δ / 2)) ⟨by linarith [habs.2], by linarith [habs.1]⟩,
                one_mul]
            · rw [Set.indicator_of_notMem hy]
              refine mul_nonneg ?_ hu2_nn
              by_cases h : y 2 ∈ Set.Ioo (z - δ / 2) (z + δ / 2) <;> simp [h]
          have hsq : |u (cylPt ρ θ z)| ^ 2 ≤ Real.sqrt ((∫ w : E3, φ w ^ 2) * S_z) ^ 2 := by
            rw [sq_abs, Real.sq_sqrt (mul_nonneg hCφ_nn hS_nn)]
            exact h1.trans (mul_le_mul_of_nonneg_left hball_le hCφ_nn)
          exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
        have havg : |azimAvg u ρ z| ≤ Real.sqrt ((∫ w : E3, φ w ^ 2) * S_z) := by
          unfold azimAvg
          rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
          have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.sqrt ((∫ w : E3, φ w ^ 2) * S_z))
            (a := -Real.pi) (b := Real.pi) fun θ _ => by rw [Real.norm_eq_abs]; exact hpt θ
          rw [Real.norm_eq_abs, show |Real.pi - -Real.pi| = 2 * Real.pi by rw [abs_of_pos (by linarith [Real.pi_pos])]; ring] at h1
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))
          have h3 : (1 / (2 * Real.pi)) * (Real.sqrt ((∫ w : E3, φ w ^ 2) * S_z) * (2 * Real.pi)) =
              Real.sqrt ((∫ w : E3, φ w ^ 2) * S_z) := by field_simp [Real.pi_pos.ne']
          linarith
        have hsq := sq_le_sq' (by linarith [abs_nonneg (azimAvg u ρ z)]) havg
        rwa [sq_abs, Real.sq_sqrt (mul_nonneg hCφ_nn hS_nn)] at hsq
      -- Reuse Tonelli slab integrability!
      have hu2_int : Integrable ((cylBore R_in).indicator fun w : E3 => u w ^ 2) volume := by
        rw [integrable_indicator_iff hopen_in.measurableSet]; exact hu_L2.integrable_sq
      have hslab_int : Integrable (fun z : ℝ =>
          ∫ y : E3, (Set.Ioo (z - δ / 2) (z + δ / 2)).indicator (fun _ => (1 : ℝ)) (y 2) *
            (cylBore R_in).indicator (fun w => u w ^ 2) y) volume := by
        let F : ℝ × E3 → ℝ := fun p =>
          (Set.Ioo (p.1 - δ / 2) (p.1 + δ / 2)).indicator (fun _ => (1 : ℝ)) (p.2 2) *
            (cylBore R_in).indicator (fun w => u w ^ 2) p.2
        have hset_m : MeasurableSet {p : ℝ × E3 | p.1 - δ / 2 < p.2 2 ∧ p.2 2 < p.1 + δ / 2} :=
          (isOpen_lt (continuous_fst.sub continuous_const)
            ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_snd)).measurableSet.inter
            (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_snd)
              (continuous_fst.add continuous_const)).measurableSet
        have hF_meas : AEStronglyMeasurable F (volume.prod volume) := by
          have h1 : F = fun p : ℝ × E3 =>
              ({q : ℝ × E3 | q.1 - δ / 2 < q.2 2 ∧ q.2 2 < q.1 + δ / 2}.indicator (fun _ => (1 : ℝ)) p) *
                (cylBore R_in).indicator (fun w => u w ^ 2) p.2 := by
            ext ⟨z, y⟩; dsimp only [F]
            by_cases h : z - δ / 2 < y 2 ∧ y 2 < z + δ / 2
            · rw [Set.indicator_of_mem (s := Set.Ioo (z - δ / 2) (z + δ / 2)) h,
                Set.indicator_of_mem (s := {q : ℝ × E3 | q.1 - δ / 2 < q.2 2 ∧ q.2 2 < q.1 + δ / 2}) h]
            · rw [Set.indicator_of_notMem (s := Set.Ioo (z - δ / 2) (z + δ / 2)) h,
                Set.indicator_of_notMem (s := {q : ℝ × E3 | q.1 - δ / 2 < q.2 2 ∧ q.2 2 < q.1 + δ / 2}) h]
          rw [h1]
          exact (measurable_const.indicator hset_m).aestronglyMeasurable.mul hu2_int.aestronglyMeasurable.comp_snd
        have hF_int : Integrable F (volume.prod volume) := by
          rw [integrable_prod_iff' hF_meas]
          refine ⟨ae_of_all _ fun y => ?_, ?_⟩
          · have heq : (fun z : ℝ => F (z, y)) =
                (Set.Ioo (y 2 - δ / 2) (y 2 + δ / 2)).indicator (fun _ => (cylBore R_in).indicator (fun w => u w ^ 2) y) := by
              ext z; dsimp only [F]
              by_cases h : z ∈ Set.Ioo (y 2 - δ / 2) (y 2 + δ / 2)
              · rw [Set.indicator_of_mem h,
                  Set.indicator_of_mem (s := Set.Ioo (z - δ / 2) (z + δ / 2)) ⟨by linarith [h.2], by linarith [h.1]⟩, one_mul]
              · rw [Set.indicator_of_notMem h,
                  Set.indicator_of_notMem (s := Set.Ioo (z - δ / 2) (z + δ / 2)) (fun hm => h ⟨by linarith [hm.2], by linarith [hm.1]⟩), zero_mul]
            rw [heq, integrable_indicator_iff measurableSet_Ioo]
            exact integrableOn_const (hs := measure_Ioo_lt_top.ne)
          · have heq : (fun y : E3 => ∫ z : ℝ, ‖F (z, y)‖) =
                fun y => δ * (cylBore R_in).indicator (fun w => u w ^ 2) y := by
              ext y
              have hnn : 0 ≤ (cylBore R_in).indicator (fun w => u w ^ 2) y := by
                by_cases h : y ∈ cylBore R_in <;> simp [h, sq_nonneg]
              have hcongr : (fun z : ℝ => ‖F (z, y)‖) =
                  (Set.Ioo (y 2 - δ / 2) (y 2 + δ / 2)).indicator (fun _ => (cylBore R_in).indicator (fun w => u w ^ 2) y) := by
                ext z; dsimp only [F]
                by_cases h : z ∈ Set.Ioo (y 2 - δ / 2) (y 2 + δ / 2)
                · rw [Set.indicator_of_mem h,
                    Set.indicator_of_mem (s := Set.Ioo (z - δ / 2) (z + δ / 2)) ⟨by linarith [h.2], by linarith [h.1]⟩,
                    one_mul, Real.norm_of_nonneg hnn]
                · rw [Set.indicator_of_notMem h,
                    Set.indicator_of_notMem (s := Set.Ioo (z - δ / 2) (z + δ / 2)) (fun hm => h ⟨by linarith [hm.2], by linarith [hm.1]⟩),
                    zero_mul, norm_zero]
              rw [hcongr, integral_indicator measurableSet_Ioo, setIntegral_const,
                Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
              ring
            rw [heq]; exact hu2_int.const_mul δ
        exact hF_int.integral_prod_left
      have hsq_int : Integrable (fun z : ℝ => azimAvg u ρ z ^ 2) volume :=
        (hslab_int.const_mul (∫ w : E3, φ w ^ 2)).mono' (hU_cont.pow 2).aestronglyMeasurable
          (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hslab z)
      exact (memLp_two_iff_integrable_sq hU_cont.aestronglyMeasurable).mpr hsq_int
    -- Vanishing as `z → ±∞` via DCT on `θ ∈ [-π, π]`!
    have hvan : ∀ {f : E3 → ℝ} {C : ℝ},
        (∀ z : ℝ, Continuous (fun θ => f (cylPt ρ θ z))) →
        (∀ θ z : ℝ, |f (cylPt ρ θ z)| ≤ C) →
        (∀ θ : ℝ, Tendsto (fun z => f (cylPt ρ θ z)) atTop (𝓝 0) ∧
          Tendsto (fun z => f (cylPt ρ θ z)) atBot (𝓝 0)) →
        Tendsto (fun z => (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, f (cylPt ρ θ z)) atTop (𝓝 0) ∧
        Tendsto (fun z => (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, f (cylPt ρ θ z)) atBot (𝓝 0) :=
      fun {f C} hfθ hfb hft => by
        have heq : (fun z : ℝ => (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, f (cylPt ρ θ z)) =
            fun z => (1 / (2 * Real.pi)) * ∫ θ in Set.Ioc (-Real.pi) Real.pi, f (cylPt ρ θ z) := by
          ext z; rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
        rw [heq]
        constructor
        · have ht := tendsto_integral_filter_of_dominated_convergence (bound := fun _ => C)
            (Eventually.of_forall fun z => (hfθ z).aestronglyMeasurable)
            (Eventually.of_forall fun z => ae_of_all _ fun θ => by rw [Real.norm_eq_abs]; exact hfb θ z)
            (integrable_const (μ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)) C) (ae_of_all _ fun θ => (hft θ).1)
          rw [integral_zero] at ht; simpa using ht.const_mul (1 / (2 * Real.pi))
        · have ht := tendsto_integral_filter_of_dominated_convergence (bound := fun _ => C)
            (Eventually.of_forall fun z => (hfθ z).aestronglyMeasurable)
            (Eventually.of_forall fun z => ae_of_all _ fun θ => by rw [Real.norm_eq_abs]; exact hfb θ z)
            (integrable_const (μ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)) C) (ae_of_all _ fun θ => (hft θ).2)
          rw [integral_zero] at ht; simpa using ht.const_mul (1 / (2 * Real.pi))
    have hU_van := hvan (f := u) (C := M0)
      (fun z => hu_cd.continuousOn.comp_continuous
        (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
        fun θ => lt_trans (hcylPt_mem hρ_lt) hR_mid)
      (fun θ z => hbd_u _ (hcylPt_mem hρ_lt))
      (fun θ => by
        have h := hb0.2.2.2 (ρ * Real.cos θ) (ρ * Real.sin θ)
        have heq : (fun z : ℝ => u (cylPt ρ θ z)) = fun z =>
            ∫ y : E3, (cylBore R_in).indicator u y * φ (cylPt ρ θ z - y) := funext fun z => hφ_repr _ (hcylPt_mem hρ_lt)
        rw [heq]; exact ⟨h.2.1, h.2.2⟩)
    have hUz_van := hvan (f := partialDeriv 2 u) (C := M0)
      (fun z => (hd1_cont 2).comp_continuous
        (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
        fun θ => lt_trans (hcylPt_mem hρ_lt) hR_mid)
      (fun θ z => hbd_d1 2 _ (hcylPt_mem hρ_lt))
      (fun θ => by
        have h := (hb1 2).2.2.2 (ρ * Real.cos θ) (ρ * Real.sin θ)
        have heq : (fun z : ℝ => partialDeriv 2 u (cylPt ρ θ z)) = fun z =>
            ∫ y : E3, (cylBore R_in).indicator u y * partialDeriv 2 φ (cylPt ρ θ z - y) :=
          funext fun z => hdu_eq 2 _ (hcylPt_mem hρ_lt)
        rw [heq]; exact ⟨h.2.1, h.2.2⟩)
    exact ⟨hU_L2, hU_van.1, hU_van.2, hUz_van.1, hUz_van.2⟩
  · -- Axisymmetric Laplace PDE: `ρ * Uρρ ρ z + Uρ ρ z + ρ * Uzz ρ z = 0` for `ρ ∈ (0, R']`!
    intro ρ hρ z
    have hρ_pos : 0 < ρ := hρ.1
    have hρ_lt : |ρ| < R' + δ / 2 := by rw [abs_of_pos hρ_pos]; linarith [hρ.2]
    let g' : ℝ → ℝ := fun θ =>
      -Real.sin θ * partialDeriv 0 u (cylPt ρ θ z) + Real.cos θ * partialDeriv 1 u (cylPt ρ θ z)
    let g'' : ℝ → ℝ := fun θ =>
      ρ * (Real.sin θ ^ 2 * partialDeriv 0 (partialDeriv 0 u) (cylPt ρ θ z) -
           2 * Real.sin θ * Real.cos θ * partialDeriv 0 (partialDeriv 1 u) (cylPt ρ θ z) +
           Real.cos θ ^ 2 * partialDeriv 1 (partialDeriv 1 u) (cylPt ρ θ z)) -
      (Real.cos θ * partialDeriv 0 u (cylPt ρ θ z) + Real.sin θ * partialDeriv 1 u (cylPt ρ θ z))
    have hchain_θ : ∀ {f : E3 → ℝ} (hf : ContDiffOn ℝ 1 f (cylBore R_in)) (θ : ℝ),
        HasDerivAt (fun t : ℝ => f (cylPt ρ t z))
          (ρ * (-Real.sin θ * partialDeriv 0 f (cylPt ρ θ z) + Real.cos θ * partialDeriv 1 f (cylPt ρ θ z))) θ := by
      intro f hf θ
      have hmem : cylPt ρ θ z ∈ cylBore R_in := lt_trans (hcylPt_mem hρ_lt) hR_mid
      have hfd := ((hf.contDiffAt (hopen_in.mem_nhds hmem)).differentiableAt (by norm_num)).hasFDerivAt
      let v : E3 := (-(ρ * Real.sin θ)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (ρ * Real.cos θ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
      have hcurve : HasDerivAt (fun t : ℝ => cylPt ρ t z) v θ := by
        have heq : (fun t : ℝ => cylPt ρ t z) = fun t =>
            (ρ * Real.cos t) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
            (ρ * Real.sin t) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
            z • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
          ext t i; fin_cases i <;> simp [cylPt, EuclideanSpace.single]
        rw [heq]
        have h0 := ((Real.hasDerivAt_cos θ).const_mul ρ).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
        have h1 := ((Real.hasDerivAt_sin θ).const_mul ρ).smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
        exact ((h0.add h1).add_const (z • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).congr_deriv (by
          ext i; fin_cases i <;> simp [v, EuclideanSpace.single, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring)
      have hc := hfd.comp_hasDerivAt θ hcurve
      exact hc.congr_deriv (by
        simp [v, map_add, map_smul, smul_eq_mul, partialDeriv]; ring)
    have hg'_deriv : ∀ θ : ℝ, HasDerivAt g' (g'' θ) θ := fun θ => by
      have ha := (Real.hasDerivAt_sin θ).neg.mul (hchain_θ (hd1_cd_u 0) θ)
      have hb := (Real.hasDerivAt_cos θ).mul (hchain_θ (hd1_cd_u 1) θ)
      exact (ha.add hb).congr_deriv (by
        dsimp only [g'']
        simp only [Pi.neg_apply]
        rw [hsymm_u 1 0 (cylPt ρ θ z) (lt_trans (hcylPt_mem hρ_lt) hR_mid)]; ring)
    have hg''_cont : Continuous g'' := by
      have hcyl_θ : Continuous (fun θ : ℝ => cylPt ρ θ z) :=
        hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
      have hc0 : Continuous (fun θ : ℝ => partialDeriv 0 u (cylPt ρ θ z)) :=
        (hd1_cont 0).comp_continuous hcyl_θ fun θ => lt_trans (hcylPt_mem hρ_lt) hR_mid
      have hc1 : Continuous (fun θ : ℝ => partialDeriv 1 u (cylPt ρ θ z)) :=
        (hd1_cont 1).comp_continuous hcyl_θ fun θ => lt_trans (hcylPt_mem hρ_lt) hR_mid
      have hc00 : Continuous (fun θ : ℝ => partialDeriv 0 (partialDeriv 0 u) (cylPt ρ θ z)) :=
        (hd2_cont 0 0).comp_continuous hcyl_θ fun θ => lt_trans (hcylPt_mem hρ_lt) hR_mid
      have hc01 : Continuous (fun θ : ℝ => partialDeriv 0 (partialDeriv 1 u) (cylPt ρ θ z)) :=
        (hd2_cont 0 1).comp_continuous hcyl_θ fun θ => lt_trans (hcylPt_mem hρ_lt) hR_mid
      have hc11 : Continuous (fun θ : ℝ => partialDeriv 1 (partialDeriv 1 u) (cylPt ρ θ z)) :=
        (hd2_cont 1 1).comp_continuous hcyl_θ fun θ => lt_trans (hcylPt_mem hρ_lt) hR_mid
      exact (continuous_const.mul ((((Real.continuous_sin.pow 2).mul hc00).sub
        (((continuous_const.mul Real.continuous_sin).mul Real.continuous_cos).mul hc01)).add
        ((Real.continuous_cos.pow 2).mul hc11))).sub ((Real.continuous_cos.mul hc0).add (Real.continuous_sin.mul hc1))
    have hftc : ∫ θ in (-Real.pi)..Real.pi, g'' θ = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hg'_deriv θ) (hg''_cont.intervalIntegrable _ _)]
      have hpt_eq : cylPt ρ Real.pi z = cylPt ρ (-Real.pi) z := by
        ext i; fin_cases i <;> simp [cylPt, Real.cos_neg, Real.sin_neg, Real.sin_pi]
      simp [g', hpt_eq, Real.cos_neg, Real.sin_neg, Real.sin_pi]
    -- Sum `ρ * Uρρ + Uρ + (1/(2π)) ∫ g'' + ρ * Uzz = (ρ/(2π)) ∫ lap3 u = 0`!
    have hcont_f1 : Continuous (fun θ => Real.cos θ ^ 2 * partialDeriv 0 (partialDeriv 0 u) (cylPt ρ θ z) +
        2 * Real.cos θ * Real.sin θ * partialDeriv 0 (partialDeriv 1 u) (cylPt ρ θ z) +
        Real.sin θ ^ 2 * partialDeriv 1 (partialDeriv 1 u) (cylPt ρ θ z)) :=
      (((Real.continuous_cos.pow 2).mul ((hd2_cont 0 0).comp_continuous
          (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
          fun θ => lt_trans (hcylPt_mem hρ_lt) hR_mid)).add
        (((continuous_const.mul Real.continuous_cos).mul Real.continuous_sin).mul ((hd2_cont 0 1).comp_continuous
          (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
          fun θ => lt_trans (hcylPt_mem hρ_lt) hR_mid))).add
        ((Real.continuous_sin.pow 2).mul ((hd2_cont 1 1).comp_continuous
          (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
          fun θ => lt_trans (hcylPt_mem hρ_lt) hR_mid))
    have hcont_f2 : Continuous (fun θ => Real.cos θ * partialDeriv 0 u (cylPt ρ θ z) +
        Real.sin θ * partialDeriv 1 u (cylPt ρ θ z)) :=
      (Real.continuous_cos.mul ((hd1_cont 0).comp_continuous
          (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
          fun θ => lt_trans (hcylPt_mem hρ_lt) hR_mid)).add
        (Real.continuous_sin.mul ((hd1_cont 1).comp_continuous
          (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
          fun θ => lt_trans (hcylPt_mem hρ_lt) hR_mid))
    have hcont_f3 : Continuous (fun θ => partialDeriv 2 (partialDeriv 2 u) (cylPt ρ θ z)) :=
      (hd2_cont 2 2).comp_continuous
        (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
        fun θ => lt_trans (hcylPt_mem hρ_lt) hR_mid
    have hcomb : ρ * Uρρ ρ z + Uρ ρ z + ρ * Uzz ρ z =
        (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi,
          ((ρ * (Real.cos θ ^ 2 * partialDeriv 0 (partialDeriv 0 u) (cylPt ρ θ z) +
              2 * Real.cos θ * Real.sin θ * partialDeriv 0 (partialDeriv 1 u) (cylPt ρ θ z) +
              Real.sin θ ^ 2 * partialDeriv 1 (partialDeriv 1 u) (cylPt ρ θ z)) +
            (Real.cos θ * partialDeriv 0 u (cylPt ρ θ z) + Real.sin θ * partialDeriv 1 u (cylPt ρ θ z))) +
            (g'' θ + ρ * partialDeriv 2 (partialDeriv 2 u) (cylPt ρ θ z))) := by
      have hi1 : IntervalIntegrable (fun θ : ℝ => ρ * (Real.cos θ ^ 2 * partialDeriv 0 (partialDeriv 0 u) (cylPt ρ θ z) +
          2 * Real.cos θ * Real.sin θ * partialDeriv 0 (partialDeriv 1 u) (cylPt ρ θ z) +
          Real.sin θ ^ 2 * partialDeriv 1 (partialDeriv 1 u) (cylPt ρ θ z))) volume (-Real.pi) Real.pi :=
        ((continuous_const (y := ρ)).mul hcont_f1).intervalIntegrable (-Real.pi) Real.pi
      have hi2 := hcont_f2.intervalIntegrable (μ := volume) (-Real.pi) Real.pi
      have hi3 := hg''_cont.intervalIntegrable (μ := volume) (-Real.pi) Real.pi
      have hi4 : IntervalIntegrable (fun θ : ℝ => ρ * partialDeriv 2 (partialDeriv 2 u) (cylPt ρ θ z)) volume (-Real.pi) Real.pi :=
        ((continuous_const (y := ρ)).mul hcont_f3).intervalIntegrable (-Real.pi) Real.pi
      rw [intervalIntegral.integral_add (hi1.add hi2) (hi3.add hi4),
        intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_add hi3 hi4,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hftc, zero_add]
      dsimp only [Uρρ, Uρ, Uzz]; ring
    rw [hcomb]
    have hzero : ∀ θ : ℝ,
        ((ρ * (Real.cos θ ^ 2 * partialDeriv 0 (partialDeriv 0 u) (cylPt ρ θ z) +
            2 * Real.cos θ * Real.sin θ * partialDeriv 0 (partialDeriv 1 u) (cylPt ρ θ z) +
            Real.sin θ ^ 2 * partialDeriv 1 (partialDeriv 1 u) (cylPt ρ θ z)) +
          (Real.cos θ * partialDeriv 0 u (cylPt ρ θ z) + Real.sin θ * partialDeriv 1 u (cylPt ρ θ z))) +
          (g'' θ + ρ * partialDeriv 2 (partialDeriv 2 u) (cylPt ρ θ z))) = 0 := fun θ => by
      have hL : partialDeriv 0 (partialDeriv 0 u) (cylPt ρ θ z) +
          partialDeriv 1 (partialDeriv 1 u) (cylPt ρ θ z) +
          partialDeriv 2 (partialDeriv 2 u) (cylPt ρ θ z) = 0 := by
        simpa [lap3, Fin.sum_univ_three] using hu_harm _ (lt_trans (hcylPt_mem hρ_lt) hR_mid)
      have hsc := Real.cos_sq_add_sin_sq θ
      dsimp only [g'']
      linear_combination
        ρ * (partialDeriv 0 (partialDeriv 0 u) (cylPt ρ θ z) + partialDeriv 1 (partialDeriv 1 u) (cylPt ρ θ z)) * hsc +
        ρ * hL
    simp_rw [hzero, intervalIntegral.integral_zero, mul_zero]
  · -- Cylindrical Cauchy–Schwarz energy bound:
    -- `∫ ρ in Ioo 0 R', ρ * ∫ z, U(ρ, z)² ≤ (1/(2π)) ∫_{cylBore R'} u²`!
    have hbore'_meas : MeasurableSet (cylBore R') := by
      have hc : Continuous cylRho :=
        Real.continuous_sqrt.comp (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.pow 2).add
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.pow 2))
      exact (isOpen_lt hc continuous_const).measurableSet
    have hu2_bore' : IntegrableOn (fun x : E3 => u x ^ 2) (cylBore R') volume :=
      IntegrableOn.mono_set hu_L2.integrable_sq (fun x hx => lt_trans (show cylRho x < R' from hx) hRlt)
    let D2 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R' ^ 2}
    have hD2_meas : MeasurableSet D2 :=
      (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet
    have hpre : e3ToZCyl ⁻¹' (Set.univ ×ˢ D2) = cylBore R' := by
      ext x; simp only [mem_preimage, mem_prod, mem_univ, true_and, D2, cylBore, Set.mem_ofPred_eq, e3ToZCyl_apply]
      have h1 := cylRho_sq x; have h0 := cylRho_nonneg x
      constructor <;> intro h <;> nlinarith
    have h3d : ∫ x in cylBore R', u x ^ 2 =
        ∫ q in Set.univ ×ˢ D2, u (e3ToZCyl.symm q) ^ 2 ∂(volume.prod (volume.prod volume)) := by
      rw [← hpre]
      have hcomp := volume_preserving_e3ToZCyl.setIntegral_preimage_emb e3ToZCyl.measurableEmbedding
        (fun q : ℝ × (ℝ × ℝ) => u (e3ToZCyl.symm q) ^ 2) (Set.univ ×ˢ D2)
      rw [← hcomp]
      refine setIntegral_congr_fun (measurableSet_preimage e3ToZCyl.measurable (MeasurableSet.univ.prod hD2_meas)) fun x _ => ?_
      simp
    have h3d_int : Integrable (fun q : ℝ × (ℝ × ℝ) =>
        D2.indicator (fun p => u (e3ToZCyl.symm (q.1, p)) ^ 2) q.2) (volume.prod (volume.prod volume)) := by
      have h1 : IntegrableOn (fun q : ℝ × (ℝ × ℝ) => u (e3ToZCyl.symm q) ^ 2) (Set.univ ×ˢ D2)
          (volume.prod (volume.prod volume)) := by
        rw [← volume_preserving_e3ToZCyl.integrableOn_comp_preimage e3ToZCyl.measurableEmbedding, hpre]
        exact hu2_bore'.congr_fun (fun x _ => by simp) hbore'_meas
      rw [← integrable_indicator_iff (MeasurableSet.univ.prod hD2_meas)] at h1
      refine h1.congr (ae_of_all _ fun ⟨z, p⟩ => ?_)
      dsimp only
      by_cases hp : p ∈ D2
      · rw [Set.indicator_of_mem (Set.mk_mem_prod (Set.mem_univ z) hp), Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem (fun hm : (z, p) ∈ Set.univ ×ˢ D2 => hp hm.2), Set.indicator_of_notMem hp]
    rw [h3d, ← integral_indicator (MeasurableSet.univ.prod hD2_meas)]
    have hcongr_ind : ∫ q : ℝ × (ℝ × ℝ), (Set.univ ×ˢ D2).indicator (fun q => u (e3ToZCyl.symm q) ^ 2) q
        ∂(volume.prod (volume.prod volume)) =
        ∫ z : ℝ, ∫ p : ℝ × ℝ, D2.indicator (fun p => u (e3ToZCyl.symm (z, p)) ^ 2) p ∂(volume.prod volume) := by
      rw [← MeasureTheory.integral_prod _ h3d_int]
      refine integral_congr_ae (ae_of_all _ fun ⟨z, p⟩ => ?_)
      dsimp only
      by_cases hp : p ∈ D2
      · rw [Set.indicator_of_mem (Set.mk_mem_prod (Set.mem_univ z) hp), Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem (fun hm : (z, p) ∈ Set.univ ×ˢ D2 => hp hm.2), Set.indicator_of_notMem hp]
    rw [hcongr_ind]
    -- Convert inner `ℝ²` integral for each `z` to polar `(ρ, θ) ∈ (0, R') × (-π, π)`!
    have hpolar_z : ∀ z : ℝ,
        ∫ p : ℝ × ℝ, D2.indicator (fun p => u (e3ToZCyl.symm (z, p)) ^ 2) p ∂(volume.prod volume) =
        ∫ ρ in Set.Ioo (0 : ℝ) R', ρ * ∫ θ in (-Real.pi)..Real.pi, u (cylPt ρ θ z) ^ 2 := fun z => by
      rw [← Measure.volume_eq_prod, ← integral_comp_polarCoord_symm, polarCoord_target]
      have hpol_eq : ∀ q ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          q.1 • D2.indicator (fun p => u (e3ToZCyl.symm (z, p)) ^ 2) (polarCoord.symm q) =
            (Set.Ioo (0 : ℝ) R').indicator (fun ρ => ρ * u (cylPt ρ q.2 z) ^ 2) q.1 := fun ⟨ρ, θ⟩ ⟨hρ_pos, hθ⟩ => by
        simp only [polarCoord_symm_apply, smul_eq_mul]
        have hpt_eq : e3ToZCyl.symm (z, (ρ * Real.cos θ, ρ * Real.sin θ)) = cylPt ρ θ z :=
          e3ToZCyl.injective (by simp [e3ToZCyl_apply, cylPt])
        have hsc : (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 = ρ ^ 2 := by
          have := Real.cos_sq_add_sin_sq θ; nlinarith
        by_cases hlt : ρ < R'
        · have hmemD : (ρ * Real.cos θ, ρ * Real.sin θ) ∈ D2 := by
            show (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 < R' ^ 2
            have hρ0 : 0 < ρ := hρ_pos
            rw [hsc]; nlinarith [hρ0, hlt]
          rw [Set.indicator_of_mem hmemD, Set.indicator_of_mem (s := Set.Ioo (0 : ℝ) R') ⟨hρ_pos, hlt⟩, hpt_eq]
        · have hge : R' ≤ ρ := le_of_not_gt hlt
          have hnotD : (ρ * Real.cos θ, ρ * Real.sin θ) ∉ D2 := by
            show ¬ ((ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 < R' ^ 2)
            rw [hsc, not_lt]; nlinarith [hR', hge, hρ_pos]
          rw [Set.indicator_of_notMem hnotD, Set.indicator_of_notMem (s := Set.Ioo (0 : ℝ) R') (fun hm => hlt hm.2), mul_zero]
      rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hpol_eq]
      have hpol_int : IntegrableOn (fun q : ℝ × ℝ => (Set.Ioo (0 : ℝ) R').indicator (fun ρ => ρ * u (cylPt ρ q.2 z) ^ 2) q.1)
          (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
        have hmeas : AEStronglyMeasurable (fun q : ℝ × ℝ =>
            (Set.Ioo (0 : ℝ) R').indicator (fun ρ => ρ * u (cylPt ρ q.2 z) ^ 2) q.1)
            ((volume.prod volume).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi)) := by
          have h1 : (fun q : ℝ × ℝ => (Set.Ioo (0 : ℝ) R').indicator (fun ρ => ρ * u (cylPt ρ q.2 z) ^ 2) q.1) =
              (Set.Ioo (0 : ℝ) R' ×ˢ Set.univ).indicator (fun q : ℝ × ℝ => q.1 * u (cylPt q.1 q.2 z) ^ 2) := by
            ext ⟨ρ, θ⟩
            by_cases h : ρ ∈ Set.Ioo (0 : ℝ) R'
            · rw [Set.indicator_of_mem h, Set.indicator_of_mem (Set.mk_mem_prod h (Set.mem_univ θ))]
            · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun hm : (ρ, θ) ∈ Set.Ioo (0 : ℝ) R' ×ˢ Set.univ => h hm.1)]
          rw [h1]
          have hS : MeasurableSet (Set.Ioo (0 : ℝ) R' ×ˢ (Set.univ : Set ℝ)) := measurableSet_Ioo.prod MeasurableSet.univ
          have hcont : ContinuousOn (fun q : ℝ × ℝ => q.1 * u (cylPt q.1 q.2 z) ^ 2) (Set.Ioo (0 : ℝ) R' ×ˢ Set.univ) :=
            continuousOn_fst.mul ((hu_cd.continuousOn.comp
              (hcylPt_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).continuousOn
              fun ⟨ρ, θ⟩ ⟨hρ, _⟩ => lt_trans (hcylPt_mem (by dsimp only; rw [abs_of_pos hρ.1]; linarith [hρ.2])) hR_mid).pow 2)
          have hmeas_full : AEStronglyMeasurable ((Set.Ioo (0 : ℝ) R' ×ˢ Set.univ).indicator
              (fun q : ℝ × ℝ => q.1 * u (cylPt q.1 q.2 z) ^ 2)) (volume.prod volume) :=
            (aestronglyMeasurable_indicator_iff hS).mpr (hcont.aestronglyMeasurable hS)
          exact hmeas_full.restrict
        have hvol_fin : (volume.prod volume) (Set.Ioo (0 : ℝ) R' ×ˢ Set.Ioo (-Real.pi) Real.pi) < ⊤ := by
          rw [Measure.prod_prod]; exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top
        have hfin_box : IsFiniteMeasure ((volume.prod volume).restrict (Set.Ioo (0 : ℝ) R' ×ˢ Set.Ioo (-Real.pi) Real.pi)) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact hvol_fin⟩
        have hdom : IntegrableOn ((Set.Ioo (0 : ℝ) R' ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
            fun _ : ℝ × ℝ => R' * M0 ^ 2) (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
          have hfull : Integrable ((Set.Ioo (0 : ℝ) R' ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
              fun _ : ℝ × ℝ => R' * M0 ^ 2) (volume.prod volume) := by
            rw [integrable_indicator_iff (measurableSet_Ioo.prod measurableSet_Ioo)]
            exact integrable_const (R' * M0 ^ 2)
          exact hfull.integrableOn
        refine hdom.mono' hmeas ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with ⟨ρ, θ⟩ ⟨hρ_pos, hθ⟩
        by_cases hlt : ρ < R'
        · rw [Set.indicator_of_mem (s := Set.Ioo (0 : ℝ) R') ⟨hρ_pos, hlt⟩,
            Set.indicator_of_mem (Set.mk_mem_prod (s := Set.Ioo (0 : ℝ) R') ⟨hρ_pos, hlt⟩ hθ),
            Real.norm_of_nonneg (mul_nonneg hρ_pos.le (sq_nonneg _))]
          have hu_le : u (cylPt ρ θ z) ^ 2 ≤ M0 ^ 2 := by
            have := hbd_u (cylPt ρ θ z) (hcylPt_mem (by rw [abs_of_pos hρ_pos]; linarith))
            nlinarith [sq_abs (u (cylPt ρ θ z)), abs_nonneg (u (cylPt ρ θ z))]
          exact mul_le_mul hlt.le hu_le (sq_nonneg _) hR'.le
        · rw [Set.indicator_of_notMem (s := Set.Ioo (0 : ℝ) R') (fun hm => hlt hm.2),
            Set.indicator_of_notMem (fun hm : (ρ, θ) ∈ Set.Ioo (0 : ℝ) R' ×ˢ Set.Ioo (-Real.pi) Real.pi => hlt hm.1.2), norm_zero]
      unfold IntegrableOn at hpol_int
      rw [Measure.volume_eq_prod]
      rw [← Measure.prod_restrict] at hpol_int ⊢
      rw [MeasureTheory.integral_prod _ hpol_int]
      have hinner : ∀ ρ ∈ Set.Ioi (0 : ℝ),
          ∫ θ in Set.Ioo (-Real.pi) Real.pi, (Set.Ioo (0 : ℝ) R').indicator (fun r => r * u (cylPt r θ z) ^ 2) ρ =
            (Set.Ioo (0 : ℝ) R').indicator (fun r => r * ∫ θ in (-Real.pi)..Real.pi, u (cylPt r θ z) ^ 2) ρ := fun ρ hρ => by
        by_cases hlt : ρ < R'
        · rw [Set.indicator_of_mem (s := Set.Ioo (0 : ℝ) R') ⟨hρ, hlt⟩]
          have hcongr : ∀ θ : ℝ, (Set.Ioo (0 : ℝ) R').indicator (fun r => r * u (cylPt r θ z) ^ 2) ρ =
              ρ * u (cylPt ρ θ z) ^ 2 := fun θ => Set.indicator_of_mem (s := Set.Ioo (0 : ℝ) R') ⟨hρ, hlt⟩ _
          rw [integral_congr_ae (ae_of_all _ hcongr), integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
        · rw [Set.indicator_of_notMem (s := Set.Ioo (0 : ℝ) R') (fun hm => hlt hm.2)]
          have hcongr : ∀ θ : ℝ, (Set.Ioo (0 : ℝ) R').indicator (fun r => r * u (cylPt r θ z) ^ 2) ρ = 0 := fun θ =>
            Set.indicator_of_notMem (s := Set.Ioo (0 : ℝ) R') (fun hm => hlt hm.2) _
          simp_rw [hcongr, integral_zero]
      rw [setIntegral_congr_fun measurableSet_Ioi hinner, setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_right.mpr fun _ (h : _ ∈ Set.Ioo (0 : ℝ) R') => h.1]
    simp_rw [hpolar_z]
    -- Pointwise Cauchy–Schwarz in `θ` on `[-π, π]`: `U(ρ, z)² ≤ (1/(2π)) ∫_{-π}^π u(cylPt ρ θ z)² dθ`!
    have hcs_θ : ∀ ρ ∈ Set.Ioo (0 : ℝ) R', ∀ z : ℝ,
        azimAvg u ρ z ^ 2 ≤ (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, u (cylPt ρ θ z) ^ 2 := by
      intro ρ hρ z
      have hρ_lt : |ρ| < R' + δ / 2 := by rw [abs_of_pos hρ.1]; linarith [hρ.2]
      have hc : Continuous (fun θ : ℝ => u (cylPt ρ θ z)) :=
        hu_cd.continuousOn.comp_continuous
          (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
          fun θ => lt_trans (hcylPt_mem hρ_lt) hR_mid
      have hnn : 0 ≤ ∫ θ in (-Real.pi)..Real.pi, (u (cylPt ρ θ z) - azimAvg u ρ z) ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ => sq_nonneg _
      have hexp : ∀ θ : ℝ, (u (cylPt ρ θ z) - azimAvg u ρ z) ^ 2 =
          (u (cylPt ρ θ z) ^ 2 - 2 * azimAvg u ρ z * u (cylPt ρ θ z)) + azimAvg u ρ z ^ 2 := fun θ => by ring
      simp_rw [hexp] at hnn
      have hi1 : IntervalIntegrable (fun θ : ℝ => u (cylPt ρ θ z) ^ 2) volume (-Real.pi) Real.pi :=
        (hc.pow 2).intervalIntegrable (-Real.pi) Real.pi
      have hi2 : IntervalIntegrable (fun θ : ℝ => 2 * azimAvg u ρ z * u (cylPt ρ θ z)) volume (-Real.pi) Real.pi :=
        ((continuous_const (y := 2 * azimAvg u ρ z)).mul hc).intervalIntegrable (-Real.pi) Real.pi
      have hi3 : IntervalIntegrable (fun _ : ℝ => azimAvg u ρ z ^ 2) volume (-Real.pi) Real.pi := intervalIntegrable_const
      rw [intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hnn
      have hU_mul : ∫ θ in (-Real.pi)..Real.pi, u (cylPt ρ θ z) = 2 * Real.pi * azimAvg u ρ z := by
        unfold azimAvg; field_simp [Real.pi_pos.ne']
      rw [hU_mul] at hnn
      have h1 : 2 * Real.pi * azimAvg u ρ z ^ 2 ≤ ∫ θ in (-Real.pi)..Real.pi, u (cylPt ρ θ z) ^ 2 := by
        nlinarith [Real.pi_pos]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))
      have h3 : (1 / (2 * Real.pi)) * (2 * Real.pi * azimAvg u ρ z ^ 2) = azimAvg u ρ z ^ 2 := by
        field_simp [Real.pi_pos.ne']
      rwa [h3] at h2
    -- Swap `∫ z` and `∫ ρ` via Fubini on `ℝ × Ioo 0 R'`!
    have hprod_int : Integrable (fun p : ℝ × ℝ =>
        (Set.Ioo (0 : ℝ) R').indicator (fun ρ => ρ * ∫ θ in (-Real.pi)..Real.pi, u (cylPt ρ θ p.1) ^ 2) p.2)
        (volume.prod volume) := by
      -- Since `z ↦ ∫ ρ in Ioo 0 R', ρ * ∫ θ, u²` equals `z ↦ ∫ p, D2.indicator u²` which is integrable by `h3d_int`,
      -- and the integrand is nonnegative and continuous on `ℝ × (0, R')`!
      have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ =>
          (Set.Ioo (0 : ℝ) R').indicator (fun ρ => ρ * ∫ θ in (-Real.pi)..Real.pi, u (cylPt ρ θ p.1) ^ 2) p.2)
          (volume.prod volume) := by
        have h1 : (fun p : ℝ × ℝ =>
            (Set.Ioo (0 : ℝ) R').indicator (fun ρ => ρ * ∫ θ in (-Real.pi)..Real.pi, u (cylPt ρ θ p.1) ^ 2) p.2) =
            (Set.univ ×ˢ Set.Ioo (0 : ℝ) R').indicator
              (fun p : ℝ × ℝ => p.2 * ∫ θ in Set.Ioc (-Real.pi) Real.pi, u (cylPt p.2 θ p.1) ^ 2) := by
          ext ⟨z, ρ⟩
          by_cases h : ρ ∈ Set.Ioo (0 : ℝ) R'
          · rw [Set.indicator_of_mem h, Set.indicator_of_mem (Set.mk_mem_prod (Set.mem_univ z) h),
              intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
          · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun hm : (z, ρ) ∈ Set.univ ×ˢ Set.Ioo (0 : ℝ) R' => h hm.2)]
        rw [h1]
        have hμ_fin : IsFiniteMeasure (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
        have hS : MeasurableSet ((Set.univ : Set ℝ) ×ˢ Set.Ioo (0 : ℝ) R') := MeasurableSet.univ.prod measurableSet_Ioo
        have hcont : ContinuousOn (fun p : ℝ × ℝ => p.2 * ∫ θ in Set.Ioc (-Real.pi) Real.pi, u (cylPt p.2 θ p.1) ^ 2)
            (Set.univ ×ˢ Set.Ioo (0 : ℝ) R') :=
          continuousOn_snd.mul (continuousOn_of_dominated (bound := fun _ => M0 ^ 2)
            (fun ⟨z, ρ⟩ ⟨_, hρ⟩ => ((hu_cd.continuousOn.comp_continuous
              (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
              fun θ => lt_trans (hcylPt_mem (by dsimp only; rw [abs_of_pos hρ.1]; linarith [hρ.2])) hR_mid).pow 2).aestronglyMeasurable)
            (fun ⟨z, ρ⟩ ⟨_, hρ⟩ => ae_of_all _ fun θ => by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              have := hbd_u (cylPt ρ θ z) (hcylPt_mem (by rw [abs_of_pos hρ.1]; linarith [hρ.2]))
              nlinarith [sq_abs (u (cylPt ρ θ z)), abs_nonneg (u (cylPt ρ θ z))])
            (integrable_const (M0 ^ 2))
            (ae_of_all _ fun θ => (hu_cd.continuousOn.comp
              (hcylPt_cont.comp (continuous_snd.prodMk (continuous_const.prodMk continuous_fst))).continuousOn
              fun ⟨z, ρ⟩ ⟨_, hρ⟩ => lt_trans (hcylPt_mem (by dsimp only; rw [abs_of_pos hρ.1]; linarith [hρ.2])) hR_mid).pow 2))
        exact (aestronglyMeasurable_indicator_iff hS).mpr (hcont.aestronglyMeasurable hS)
      rw [integrable_prod_iff hmeas]
      refine ⟨ae_of_all _ fun z => ?_, ?_⟩
      · dsimp only
        rw [integrable_indicator_iff measurableSet_Ioo]
        have hμ_fin : IsFiniteMeasure (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
        have hfin_Ioo : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) R')) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
        refine (integrable_const (R' * (2 * Real.pi * M0 ^ 2))).mono' ?_ ?_
        · have hcont : ContinuousOn (fun ρ : ℝ => ρ * ∫ θ in Set.Ioc (-Real.pi) Real.pi, u (cylPt ρ θ z) ^ 2)
              (Set.Ioo (0 : ℝ) R') :=
            continuousOn_id.mul (continuousOn_of_dominated (bound := fun _ => M0 ^ 2)
              (fun ρ hρ => ((hu_cd.continuousOn.comp_continuous
                (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
                fun θ => lt_trans (hcylPt_mem (by rw [abs_of_pos hρ.1]; linarith [hρ.2])) hR_mid).pow 2).aestronglyMeasurable)
              (fun ρ hρ => ae_of_all _ fun θ => by
                rw [Real.norm_of_nonneg (sq_nonneg _)]
                have := hbd_u (cylPt ρ θ z) (hcylPt_mem (by rw [abs_of_pos hρ.1]; linarith [hρ.2]))
                nlinarith [sq_abs (u (cylPt ρ θ z)), abs_nonneg (u (cylPt ρ θ z))])
              (integrable_const (M0 ^ 2))
              (ae_of_all _ fun θ => (hu_cd.continuousOn.comp
                (hcylPt_cont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).continuousOn
                fun ρ hρ => lt_trans (hcylPt_mem (by change |ρ| < R' + δ / 2; rw [abs_of_pos hρ.1]; linarith [hρ.2])) hR_mid).pow 2))
          exact (hcont.congr fun ρ _ => by rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]).aestronglyMeasurable
            measurableSet_Ioo
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
          have hnn : 0 ≤ ∫ θ in (-Real.pi)..Real.pi, u (cylPt ρ θ z) ^ 2 :=
            intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ => sq_nonneg _
          rw [Real.norm_of_nonneg (mul_nonneg hρ.1.le hnn)]
          have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun θ : ℝ => u (cylPt ρ θ z) ^ 2)
            (C := M0 ^ 2) (a := -Real.pi) (b := Real.pi)
            fun θ _ => by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              have := hbd_u (cylPt ρ θ z) (hcylPt_mem (by rw [abs_of_pos hρ.1]; linarith [hρ.2]))
              nlinarith [sq_abs (u (cylPt ρ θ z)), abs_nonneg (u (cylPt ρ θ z))]
          rw [Real.norm_of_nonneg hnn, show |Real.pi - -Real.pi| = 2 * Real.pi by rw [abs_of_pos (by linarith [Real.pi_pos])]; ring] at h1
          exact mul_le_mul hρ.2.le (by linarith) hnn hR'.le
      · have heq : (fun z : ℝ => ∫ ρ : ℝ, ‖(Set.Ioo (0 : ℝ) R').indicator
            (fun r => r * ∫ θ in (-Real.pi)..Real.pi, u (cylPt r θ z) ^ 2) ρ‖) =
            fun z => ∫ p : ℝ × ℝ, D2.indicator (fun p => u (e3ToZCyl.symm (z, p)) ^ 2) p ∂(volume.prod volume) := by
          ext z; rw [hpolar_z z, ← integral_indicator measurableSet_Ioo]
          refine integral_congr_ae (ae_of_all _ fun ρ => ?_)
          dsimp only
          by_cases h : ρ ∈ Set.Ioo (0 : ℝ) R'
          · rw [Set.indicator_of_mem h, Real.norm_of_nonneg
              (mul_nonneg h.1.le (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ => sq_nonneg _))]
          · rw [Set.indicator_of_notMem h, norm_zero]
        rw [heq]; exact h3d_int.integral_prod_left
    have hswap : ∫ z : ℝ, ∫ ρ in Set.Ioo (0 : ℝ) R', ρ * ∫ θ in (-Real.pi)..Real.pi, u (cylPt ρ θ z) ^ 2 =
        ∫ ρ in Set.Ioo (0 : ℝ) R', ρ * ∫ z : ℝ, ∫ θ in (-Real.pi)..Real.pi, u (cylPt ρ θ z) ^ 2 := by
      have hL : (∫ z : ℝ, ∫ ρ in Set.Ioo (0 : ℝ) R', ρ * ∫ θ in (-Real.pi)..Real.pi, u (cylPt ρ θ z) ^ 2) =
          ∫ p : ℝ × ℝ, (Set.Ioo (0 : ℝ) R').indicator
            (fun ρ => ρ * ∫ θ in (-Real.pi)..Real.pi, u (cylPt ρ θ p.1) ^ 2) p.2 ∂(volume.prod volume) := by
        rw [MeasureTheory.integral_prod _ hprod_int]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        dsimp only; rw [integral_indicator measurableSet_Ioo]
      rw [hL, MeasureTheory.integral_prod_symm _ hprod_int, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (ae_of_all _ fun ρ => ?_)
      by_cases h : ρ ∈ Set.Ioo (0 : ℝ) R'
      · rw [Set.indicator_of_mem h]
        have hcongr : ∀ z : ℝ, (Set.Ioo (0 : ℝ) R').indicator
            (fun r => r * ∫ θ in (-Real.pi)..Real.pi, u (cylPt r θ z) ^ 2) ρ =
            ρ * ∫ θ in (-Real.pi)..Real.pi, u (cylPt ρ θ z) ^ 2 := fun z => Set.indicator_of_mem h _
        simp_rw [hcongr, integral_const_mul]
      · rw [Set.indicator_of_notMem h]
        have hcongr : ∀ z : ℝ, (Set.Ioo (0 : ℝ) R').indicator
            (fun r => r * ∫ θ in (-Real.pi)..Real.pi, u (cylPt r θ z) ^ 2) ρ = 0 := fun z =>
          Set.indicator_of_notMem h _
        simp_rw [hcongr, integral_zero]
    rw [hswap, ← integral_const_mul]
    have hRHS_int : IntegrableOn (fun ρ : ℝ => (1 / (2 * Real.pi)) *
        (ρ * ∫ z : ℝ, ∫ θ in (-Real.pi)..Real.pi, u (cylPt ρ θ z) ^ 2)) (Set.Ioo (0 : ℝ) R') volume := by
      have h1 := hprod_int.integral_prod_right
      have h2 : IntegrableOn (fun ρ : ℝ => ρ * ∫ z : ℝ, ∫ θ in (-Real.pi)..Real.pi, u (cylPt ρ θ z) ^ 2)
          (Set.Ioo (0 : ℝ) R') volume := by
        rw [← integrable_indicator_iff measurableSet_Ioo]
        refine h1.congr (ae_of_all _ fun ρ => ?_)
        by_cases h : ρ ∈ Set.Ioo (0 : ℝ) R'
        · rw [Set.indicator_of_mem h]
          have hcongr : ∀ z : ℝ, (Set.Ioo (0 : ℝ) R').indicator
              (fun r => r * ∫ θ in (-Real.pi)..Real.pi, u (cylPt r θ z) ^ 2) ρ =
              ρ * ∫ θ in (-Real.pi)..Real.pi, u (cylPt ρ θ z) ^ 2 := fun z => Set.indicator_of_mem h _
          simp_rw [hcongr, integral_const_mul]
        · rw [Set.indicator_of_notMem h]
          have hcongr : ∀ z : ℝ, (Set.Ioo (0 : ℝ) R').indicator
              (fun r => r * ∫ θ in (-Real.pi)..Real.pi, u (cylPt r θ z) ^ 2) ρ = 0 := fun z =>
            Set.indicator_of_notMem h _
          simp_rw [hcongr, integral_zero]
      exact h2.const_mul (1 / (2 * Real.pi))
    have hLHS_int : IntegrableOn (fun ρ : ℝ => ρ * ∫ z : ℝ, azimAvg u ρ z ^ 2) (Set.Ioo (0 : ℝ) R') volume := by
      have hmeas : AEStronglyMeasurable (fun ρ : ℝ => ρ * ∫ z : ℝ, azimAvg u ρ z ^ 2)
          (volume.restrict (Set.Ioo (0 : ℝ) R')) := by
        -- `p = (z, ρ) ↦ U(ρ, z)²` is continuous on `ℝ × (0, R')` and dominated by `1/(2π) * ∫_θ u²`
        have hU2_int : Integrable (fun p : ℝ × ℝ =>
            (Set.Ioo (0 : ℝ) R').indicator (fun ρ => ρ * azimAvg u ρ p.1 ^ 2) p.2) (volume.prod volume) := by
          have hm : AEStronglyMeasurable (fun p : ℝ × ℝ =>
              (Set.Ioo (0 : ℝ) R').indicator (fun ρ => ρ * azimAvg u ρ p.1 ^ 2) p.2) (volume.prod volume) := by
            have h1 : (fun p : ℝ × ℝ => (Set.Ioo (0 : ℝ) R').indicator (fun ρ => ρ * azimAvg u ρ p.1 ^ 2) p.2) =
                (Set.univ ×ˢ Set.Ioo (0 : ℝ) R').indicator (fun p : ℝ × ℝ => p.2 * azimAvg u p.2 p.1 ^ 2) := by
              ext ⟨z, ρ⟩; by_cases h : ρ ∈ Set.Ioo (0 : ℝ) R'
              · rw [Set.indicator_of_mem h, Set.indicator_of_mem (Set.mk_mem_prod (Set.mem_univ z) h)]
              · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun hm : (z, ρ) ∈ Set.univ ×ˢ Set.Ioo (0 : ℝ) R' => h hm.2)]
            rw [h1]
            have hμ_fin : IsFiniteMeasure (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
              ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
            have hS : MeasurableSet ((Set.univ : Set ℝ) ×ˢ Set.Ioo (0 : ℝ) R') := MeasurableSet.univ.prod measurableSet_Ioo
            have hcont : ContinuousOn (fun p : ℝ × ℝ => p.2 * azimAvg u p.2 p.1 ^ 2)
                (Set.univ ×ˢ Set.Ioo (0 : ℝ) R') := by
              have hcU : ContinuousOn (fun p : ℝ × ℝ => azimAvg u p.2 p.1) (Set.univ ×ˢ Set.Ioo (0 : ℝ) R') := by
                have heq : (fun p : ℝ × ℝ => azimAvg u p.2 p.1) =
                    fun p => (1 / (2 * Real.pi)) * ∫ θ in Set.Ioc (-Real.pi) Real.pi, u (cylPt p.2 θ p.1) := by
                  ext ⟨z, ρ⟩; unfold azimAvg; rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
                rw [heq]
                exact continuousOn_const.mul (continuousOn_of_dominated (bound := fun _ => M0)
                  (fun ⟨z, ρ⟩ ⟨_, hρ⟩ => (hu_cd.continuousOn.comp_continuous
                    (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
                    fun θ => lt_trans (hcylPt_mem (by dsimp only; rw [abs_of_pos hρ.1]; linarith [hρ.2])) hR_mid).aestronglyMeasurable)
                  (fun ⟨z, ρ⟩ ⟨_, hρ⟩ => ae_of_all _ fun θ => by
                    rw [Real.norm_eq_abs]; exact hbd_u (cylPt ρ θ z) (hcylPt_mem (by rw [abs_of_pos hρ.1]; linarith [hρ.2])))
                  (integrable_const M0)
                  (ae_of_all _ fun θ => hu_cd.continuousOn.comp
                    (hcylPt_cont.comp (continuous_snd.prodMk (continuous_const.prodMk continuous_fst))).continuousOn
                    fun ⟨z, ρ⟩ ⟨_, hρ⟩ => lt_trans (hcylPt_mem (by dsimp only; rw [abs_of_pos hρ.1]; linarith [hρ.2])) hR_mid))
              exact continuousOn_snd.mul (hcU.pow 2)
            exact (aestronglyMeasurable_indicator_iff hS).mpr (hcont.aestronglyMeasurable hS)
          refine (hprod_int.const_mul (1 / (2 * Real.pi))).mono' hm (ae_of_all _ fun ⟨z, ρ⟩ => ?_)
          by_cases h : ρ ∈ Set.Ioo (0 : ℝ) R'
          · rw [Set.indicator_of_mem h, Set.indicator_of_mem h,
              Real.norm_of_nonneg (mul_nonneg h.1.le (sq_nonneg _))]
            have := mul_le_mul_of_nonneg_left (hcs_θ ρ h z) h.1.le
            linarith
          · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, norm_zero, mul_zero]
        have h2 := hU2_int.integral_prod_right
        have h3 : IntegrableOn (fun ρ : ℝ => ρ * ∫ z : ℝ, azimAvg u ρ z ^ 2) (Set.Ioo (0 : ℝ) R') volume := by
          rw [← integrable_indicator_iff measurableSet_Ioo]
          refine h2.congr (ae_of_all _ fun ρ => ?_)
          by_cases h : ρ ∈ Set.Ioo (0 : ℝ) R'
          · rw [Set.indicator_of_mem h]
            have hcongr : ∀ z : ℝ, (Set.Ioo (0 : ℝ) R').indicator (fun r => r * azimAvg u r z ^ 2) ρ =
                ρ * azimAvg u ρ z ^ 2 := fun z => Set.indicator_of_mem h _
            simp_rw [hcongr, integral_const_mul]
          · rw [Set.indicator_of_notMem h]
            have hcongr : ∀ z : ℝ, (Set.Ioo (0 : ℝ) R').indicator (fun r => r * azimAvg u r z ^ 2) ρ = 0 := fun z =>
              Set.indicator_of_notMem h _
            simp_rw [hcongr, integral_zero]
        exact h3.aestronglyMeasurable
      refine hRHS_int.mono' hmeas ?_
      have hae : ∀ᵐ ρ ∂volume, Integrable (fun z : ℝ => (Set.Ioo (0 : ℝ) R').indicator
          (fun r => r * ∫ θ in (-Real.pi)..Real.pi, u (cylPt r θ z) ^ 2) ρ) volume :=
        (integrable_prod_iff' hprod_int.aestronglyMeasurable).mp hprod_int |>.1
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hae] with ρ hρ hρ_int
      rw [Real.norm_of_nonneg (mul_nonneg hρ.1.le (integral_nonneg fun z => sq_nonneg _))]
      have hz_int : Integrable (fun z : ℝ => ∫ θ in (-Real.pi)..Real.pi, u (cylPt ρ θ z) ^ 2) volume := by
        have h1 : (fun z : ℝ => (Set.Ioo (0 : ℝ) R').indicator
            (fun r => r * ∫ θ in (-Real.pi)..Real.pi, u (cylPt r θ z) ^ 2) ρ) =
            fun z => ρ * ∫ θ in (-Real.pi)..Real.pi, u (cylPt ρ θ z) ^ 2 := funext fun z => Set.indicator_of_mem hρ _
        rw [h1] at hρ_int
        have h2 := hρ_int.const_mul (1 / ρ)
        refine h2.congr (ae_of_all _ fun z => by field_simp [hρ.1.ne'])
      have hU2_z : Integrable (fun z : ℝ => azimAvg u ρ z ^ 2) volume := by
        have hμ_fin : IsFiniteMeasure (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
        have hcU : Continuous (azimAvg u ρ) := by
          have heq : azimAvg u ρ = fun z => (1 / (2 * Real.pi)) * ∫ θ in Set.Ioc (-Real.pi) Real.pi, u (cylPt ρ θ z) := by
            ext z; unfold azimAvg; rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
          rw [heq]
          exact continuous_const.mul (continuous_of_dominated (bound := fun _ => M0)
            (fun z => (hu_cd.continuousOn.comp_continuous
              (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
              fun θ => lt_trans (hcylPt_mem (by rw [abs_of_pos hρ.1]; linarith [hρ.2])) hR_mid).aestronglyMeasurable)
            (fun z => ae_of_all _ fun θ => by
              rw [Real.norm_eq_abs]; exact hbd_u (cylPt ρ θ z) (hcylPt_mem (by rw [abs_of_pos hρ.1]; linarith [hρ.2])))
            (integrable_const (μ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)) M0)
            (ae_of_all _ fun θ => hu_cd.continuousOn.comp_continuous
              (hcylPt_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
              fun z => lt_trans (hcylPt_mem (by rw [abs_of_pos hρ.1]; linarith [hρ.2])) hR_mid))
        exact (hz_int.const_mul (1 / (2 * Real.pi))).mono' (hcU.pow 2).aestronglyMeasurable
          (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hcs_θ ρ hρ z)
      have hmono := integral_mono hU2_z (hz_int.const_mul (1 / (2 * Real.pi))) (hcs_θ ρ hρ)
      rw [integral_const_mul] at hmono
      have hmul := mul_le_mul_of_nonneg_left hmono hρ.1.le
      linarith
    have hae : ∀ᵐ ρ ∂volume, Integrable (fun z : ℝ => (Set.Ioo (0 : ℝ) R').indicator
        (fun r => r * ∫ θ in (-Real.pi)..Real.pi, u (cylPt r θ z) ^ 2) ρ) volume :=
      (integrable_prod_iff' hprod_int.aestronglyMeasurable).mp hprod_int |>.1
    refine integral_mono_ae hLHS_int hRHS_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hae] with ρ hρ hρ_int
    have hz_int : Integrable (fun z : ℝ => ∫ θ in (-Real.pi)..Real.pi, u (cylPt ρ θ z) ^ 2) volume := by
      have h1 : (fun z : ℝ => (Set.Ioo (0 : ℝ) R').indicator
          (fun r => r * ∫ θ in (-Real.pi)..Real.pi, u (cylPt r θ z) ^ 2) ρ) =
          fun z => ρ * ∫ θ in (-Real.pi)..Real.pi, u (cylPt ρ θ z) ^ 2 := funext fun z => Set.indicator_of_mem hρ _
      rw [h1] at hρ_int
      exact (hρ_int.const_mul (1 / ρ)).congr (ae_of_all _ fun z => by field_simp [hρ.1.ne'])
    have hμ_fin : IsFiniteMeasure (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    have hcU : Continuous (azimAvg u ρ) := by
      have heq : azimAvg u ρ = fun z => (1 / (2 * Real.pi)) * ∫ θ in Set.Ioc (-Real.pi) Real.pi, u (cylPt ρ θ z) := by
        ext z; unfold azimAvg; rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      rw [heq]
      exact continuous_const.mul (continuous_of_dominated (bound := fun _ => M0)
        (fun z => (hu_cd.continuousOn.comp_continuous
          (hcylPt_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
          fun θ => lt_trans (hcylPt_mem (by rw [abs_of_pos hρ.1]; linarith [hρ.2])) hR_mid).aestronglyMeasurable)
        (fun z => ae_of_all _ fun θ => by
          rw [Real.norm_eq_abs]; exact hbd_u _ (hcylPt_mem (by rw [abs_of_pos hρ.1]; linarith [hρ.2])))
        (integrable_const M0)
        (ae_of_all _ fun θ => hu_cd.continuousOn.comp_continuous
          (hcylPt_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
          fun z => lt_trans (hcylPt_mem (by rw [abs_of_pos hρ.1]; linarith [hρ.2])) hR_mid))
    have hU2_z : Integrable (fun z : ℝ => azimAvg u ρ z ^ 2) volume :=
      (hz_int.const_mul (1 / (2 * Real.pi))).mono' (hcU.pow 2).aestronglyMeasurable
        (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hcs_θ ρ hρ z)
    have hmono := integral_mono hU2_z (hz_int.const_mul (1 / (2 * Real.pi))) (hcs_θ ρ hρ)
    rw [integral_const_mul] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono hρ.1.le
    linarith

/-! ## Section 5: Wronskian Vanishing `W_η = 0`, Quotient Constancy `Q_η(ρ) = Q_η(0)`, and Factorization -/

/-- Helper: 1D integration by parts on `ℝ` for `f, g : ℝ → ℂ` with `f', g'` and `f'' g, f g'' ∈ L¹(ℝ)`
such that `f'(z) g(z) - f(z) g'(z) → 0` as `z → ±∞`:
`∫ z : ℝ, (f'' z * g z - f z * g'' z) = 0`. -/
private lemma integral_ibp2_eq_zero {f f' f'' g g' g'' : ℝ → ℂ}
    (hf' : ∀ z, HasDerivAt f (f' z) z) (hf'' : ∀ z, HasDerivAt f' (f'' z) z)
    (hg' : ∀ z, HasDerivAt g (g' z) z) (hg'' : ∀ z, HasDerivAt g' (g'' z) z)
    (hint : Integrable (fun z : ℝ => f'' z * g z - f z * g'' z) volume)
    (hcont : Continuous (fun z : ℝ => f'' z * g z - f z * g'' z))
    (htop : Tendsto (fun z : ℝ => f' z * g z - f z * g' z) atTop (𝓝 0))
    (hbot : Tendsto (fun z : ℝ => f' z * g z - f z * g' z) atBot (𝓝 0)) :
    ∫ z : ℝ, (f'' z * g z - f z * g'' z) = 0 := by
  let H : ℝ → ℂ := fun z => f' z * g z - f z * g' z
  have hH_d : ∀ z : ℝ, HasDerivAt H (f'' z * g z - f z * g'' z) z := fun z => by
    have h1 := (hf'' z).mul (hg' z)
    have h2 := (hf' z).mul (hg'' z)
    convert h1.sub h2 using 1; ring
  have hlim1 : Tendsto (fun M : ℝ => ∫ z in (-M)..M, (f'' z * g z - f z * g'' z)) atTop
      (𝓝 (∫ z : ℝ, (f'' z * g z - f z * g'' z))) :=
    intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  have hlim2 : Tendsto (fun M : ℝ => ∫ z in (-M)..M, (f'' z * g z - f z * g'' z)) atTop (𝓝 0) := by
    have heq : (fun M : ℝ => ∫ z in (-M)..M, (f'' z * g z - f z * g'' z)) = fun M => H M - H (-M) := by
      ext M
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hH_d z) (hcont.intervalIntegrable (-M) M)
    rw [heq]
    have h := htop.sub (hbot.comp tendsto_neg_atTop_atBot)
    simpa using h
  exact tendsto_nhds_unique hlim1 hlim2

/-- Helper: uniform `C / (1 + (2π z)²)` decay for `𝓕⁻(fun ξ => (m (2π ξ ρ) : ℂ) * η ξ)` on
`ρ ∈ [0, R']` whenever `m : ℝ → ℝ` is `C^∞` and `η ∈ C^∞_c(ℝ, ℂ)` has support in `[-K, K]`. -/
private lemma uniform_decay_fourierInv_mul {m : ℝ → ℝ} (hm_cd : ContDiff ℝ ∞ m)
    {η : ℝ → ℂ} (hη_cd : ContDiff ℝ ∞ η) {K R' : ℝ} (hK : 0 < K) (hR' : 0 < R')
    (hη_supp : ∀ ξ : ℝ, K ≤ |ξ| → η ξ = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ ∈ Set.Icc (0 : ℝ) R', ∀ z : ℝ,
      ‖𝓕⁻ (fun ξ : ℝ => (m (2 * Real.pi * ξ * ρ) : ℂ) * η ξ) z‖ ≤ C / (1 + (2 * Real.pi * z) ^ 2) := by
  let S := Set.Icc (-K) K ×ˢ Set.Icc (0 : ℝ) R'
  have hS_comp : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hm0 : ContinuousOn (fun p : ℝ × ℝ => (m (2 * Real.pi * p.1 * p.2) : ℂ) * η p.1) S :=
    (Complex.continuous_ofReal.comp (hm_cd.continuous.comp
      ((continuous_const.mul continuous_fst).mul continuous_snd))).continuousOn.mul
      (hη_cd.continuous.comp continuous_fst).continuousOn
  -- Explicit formula for second `ξ`-derivative of `h_ρ(ξ) = m(2π ξ ρ) * η(ξ)`
  have hm1_cd : ContDiff ℝ ∞ (deriv m) := (contDiff_infty_iff_deriv.mp hm_cd).2
  have hm2_cd : ContDiff ℝ ∞ (deriv (deriv m)) := (contDiff_infty_iff_deriv.mp hm1_cd).2
  have hη1_cd : ContDiff ℝ ∞ (deriv η) := (contDiff_infty_iff_deriv.mp hη_cd).2
  have hη2_cd : ContDiff ℝ ∞ (deriv (deriv η)) := (contDiff_infty_iff_deriv.mp hη1_cd).2
  let D2 : ℝ × ℝ → ℂ := fun p =>
    (((2 * Real.pi * p.2) ^ 2 * deriv (deriv m) (2 * Real.pi * p.1 * p.2) : ℝ) : ℂ) * η p.1 +
    2 * (((2 * Real.pi * p.2) * deriv m (2 * Real.pi * p.1 * p.2) : ℝ) : ℂ) * deriv η p.1 +
    (m (2 * Real.pi * p.1 * p.2) : ℂ) * deriv (deriv η) p.1
  have hD2_cont : ContinuousOn D2 S := by
    have harg : Continuous (fun p : ℝ × ℝ => 2 * Real.pi * p.1 * p.2) :=
      (continuous_const.mul continuous_fst).mul continuous_snd
    have hc1 : Continuous (fun p : ℝ × ℝ => (((2 * Real.pi * p.2) ^ 2 * deriv (deriv m) (2 * Real.pi * p.1 * p.2) : ℝ) : ℂ) * η p.1) :=
      (Complex.continuous_ofReal.comp (((continuous_const.mul continuous_snd).pow 2).mul (hm2_cd.continuous.comp harg))).mul
        (hη_cd.continuous.comp continuous_fst)
    have hc2 : Continuous (fun p : ℝ × ℝ => 2 * (((2 * Real.pi * p.2) * deriv m (2 * Real.pi * p.1 * p.2) : ℝ) : ℂ) * deriv η p.1) :=
      (continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_const.mul continuous_snd).mul (hm1_cd.continuous.comp harg)))).mul
        (hη1_cd.continuous.comp continuous_fst)
    have hc3 : Continuous (fun p : ℝ × ℝ => (m (2 * Real.pi * p.1 * p.2) : ℂ) * deriv (deriv η) p.1) :=
      (Complex.continuous_ofReal.comp (hm_cd.continuous.comp harg)).mul (hη2_cd.continuous.comp continuous_fst)
    exact ((hc1.add hc2).add hc3).continuousOn
  obtain ⟨M0, hM0⟩ := hS_comp.exists_bound_of_continuousOn hm0
  obtain ⟨M2, hM2⟩ := hS_comp.exists_bound_of_continuousOn hD2_cont
  have hM0_nn : 0 ≤ max M0 0 := le_max_right _ _
  have hM2_nn : 0 ≤ max M2 0 := le_max_right _ _
  refine ⟨2 * K * (max M0 0 + max M2 0), by positivity, fun ρ hρ z => ?_⟩
  let h : ℝ → ℂ := fun ξ => (m (2 * Real.pi * ξ * ρ) : ℂ) * η ξ
  have hh_cd : ContDiff ℝ 2 h :=
    ((Complex.ofRealCLM.contDiff.comp (hm_cd.comp ((contDiff_const.mul contDiff_id).mul contDiff_const))).mul hη_cd).of_le
      (by simp)
  have hh_d1 : ∀ ξ : ℝ, deriv h ξ =
      (((2 * Real.pi * ρ) * deriv m (2 * Real.pi * ξ * ρ) : ℝ) : ℂ) * η ξ +
      (m (2 * Real.pi * ξ * ρ) : ℂ) * deriv η ξ := fun ξ => by
    have hlin : HasDerivAt (fun t : ℝ => 2 * Real.pi * t * ρ) (2 * Real.pi * ρ) ξ := by
      have := ((hasDerivAt_id' ξ).const_mul (2 * Real.pi)).mul_const ρ
      convert this using 1; ring
    have hm' := ((hm_cd.differentiable (by simp) _).hasDerivAt.comp ξ hlin).ofReal_comp
    have hη' := (hη_cd.differentiable (by simp) ξ).hasDerivAt
    have hmul : HasDerivAt h
        ((((deriv m (2 * Real.pi * ξ * ρ) * (2 * Real.pi * ρ) : ℝ) : ℂ)) * η ξ +
          (m (2 * Real.pi * ξ * ρ) : ℂ) * deriv η ξ) ξ := hm'.mul hη'
    rw [hmul.deriv]; push_cast; ring
  have hh_d2 : ∀ ξ : ℝ, deriv (deriv h) ξ = D2 (ξ, ρ) := fun ξ => by
    rw [show deriv h = fun t => (((2 * Real.pi * ρ) * deriv m (2 * Real.pi * t * ρ) : ℝ) : ℂ) * η t +
        (m (2 * Real.pi * t * ρ) : ℂ) * deriv η t from funext hh_d1]
    have hlin : HasDerivAt (fun t : ℝ => 2 * Real.pi * t * ρ) (2 * Real.pi * ρ) ξ := by
      have := ((hasDerivAt_id' ξ).const_mul (2 * Real.pi)).mul_const ρ
      convert this using 1; ring
    have h1 := ((((hm1_cd.differentiable (by simp) _).hasDerivAt.comp ξ hlin).const_mul (2 * Real.pi * ρ)).ofReal_comp).mul
      (hη_cd.differentiable (by simp) ξ).hasDerivAt
    have h2 := (((hm_cd.differentiable (by simp) _).hasDerivAt.comp ξ hlin).ofReal_comp).mul
      (hη1_cd.differentiable (by simp) ξ).hasDerivAt
    have hsum : HasDerivAt (fun t => (((2 * Real.pi * ρ) * deriv m (2 * Real.pi * t * ρ) : ℝ) : ℂ) * η t +
        (m (2 * Real.pi * t * ρ) : ℂ) * deriv η t) _ ξ := h1.add h2
    rw [hsum.deriv]; dsimp only [D2, Function.comp_apply]; push_cast; ring
  exact norm_fourierInv_le_inv_one_add_sq hK hM0_nn hM2_nn hh_cd
    (fun ξ hξ => by dsimp only [h]; rw [hη_supp ξ hξ, mul_zero])
    (fun ξ hξ => (hM0 (ξ, ρ) ⟨hξ, hρ⟩).trans (le_max_left _ _))
    (fun ξ hξ => by rw [hh_d2 ξ]; exact (hM2 (ξ, ρ) ⟨hξ, hρ⟩).trans (le_max_left _ _)) z

/-- Helper: `z ↦ 1 / (1 + (2π z)²)` is integrable on `ℝ`. -/
private lemma integrable_inv_one_add_two_pi_sq :
    Integrable (fun z : ℝ => 1 / (1 + (2 * Real.pi * z) ^ 2)) volume := by
  have h1 : Integrable (fun z : ℝ => (1 + z ^ 2)⁻¹) volume := integrable_inv_one_add_sq
  have h2 := h1.comp_mul_left' (show 2 * Real.pi ≠ 0 by positivity)
  exact h2.congr (ae_of_all _ fun z => by simp [one_div])

/-- Helper: differentiating `ρ ↦ 𝓕⁻ (fun ξ => (m (2π ξ ρ) : ℂ) * η ξ) z` in `ρ` and `z`! -/
private lemma fourierInv_mul_derivs {m : ℝ → ℝ} (hm_cd : ContDiff ℝ ∞ m)
    {η : ℝ → ℂ} (hη_cd : ContDiff ℝ ∞ η) {K : ℝ} (hK : 0 < K)
    (hη_supp : ∀ ξ : ℝ, K ≤ |ξ| → η ξ = 0) (ρ z : ℝ) :
    HasDerivAt (fun r : ℝ => 𝓕⁻ (fun ξ : ℝ => (m (2 * Real.pi * ξ * r) : ℂ) * η ξ) z)
      (𝓕⁻ (fun ξ : ℝ => ((2 * Real.pi * ξ * deriv m (2 * Real.pi * ξ * ρ) : ℝ) : ℂ) * η ξ) z) ρ ∧
    HasDerivAt (fun t : ℝ => 𝓕⁻ (fun ξ : ℝ => (m (2 * Real.pi * ξ * ρ) : ℂ) * η ξ) t)
      (𝓕⁻ (fun ξ : ℝ => (2 * Real.pi * Complex.I * (ξ : ℂ)) * ((m (2 * Real.pi * ξ * ρ) : ℂ) * η ξ)) z) z := by
  have hrew : ∀ (f : ℝ → ℂ) (t : ℝ), (∀ ξ : ℝ, K ≤ |ξ| → f ξ = 0) →
      𝓕⁻ f t = ∫ ξ in Set.Icc (-K) K, Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (t : ℂ))) * f ξ := by
    intro f t hf
    rw [Real.fourierInv_eq', ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    dsimp only
    have hcongr : Complex.exp (↑(2 * Real.pi * inner ℝ ξ t) * Complex.I) • f ξ =
        Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (t : ℂ))) * f ξ := by
      simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, Complex.ofReal_mul]
      congr 2; push_cast; ring
    rw [hcongr]
    by_cases hmem : ξ ∈ Set.Icc (-K) K
    · rw [Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem]
      simp only [Set.mem_Icc, not_and_or, not_le] at hmem
      have hge : K ≤ |ξ| := by
        rcases hmem with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [hf ξ hge, mul_zero]
  have hμ_fin : IsFiniteMeasure (volume.restrict (Set.Icc (-K) K)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hnorm_exp : ∀ ξ t : ℝ, ‖Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (t : ℂ)))‖ = 1 := fun ξ t => by
    have hre : (2 * Real.pi * Complex.I * ((ξ : ℂ) * (t : ℂ))).re = 0 := by
      simp [Complex.mul_re, Complex.I_re, Complex.I_im]
    rw [Complex.norm_exp, hre, Real.exp_zero]
  have hm1_cd : ContDiff ℝ ∞ (deriv m) := (contDiff_infty_iff_deriv.mp hm_cd).2
  constructor
  · have hfn : (fun r : ℝ => 𝓕⁻ (fun ξ : ℝ => (m (2 * Real.pi * ξ * r) : ℂ) * η ξ) z) =
        fun r => ∫ ξ in Set.Icc (-K) K, Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (z : ℂ))) *
          ((m (2 * Real.pi * ξ * r) : ℂ) * η ξ) := funext fun r =>
      hrew _ z fun ξ hξ => by rw [hη_supp ξ hξ, mul_zero]
    rw [hfn, hrew _ z fun ξ hξ => by rw [hη_supp ξ hξ, mul_zero]]
    let S := Set.Icc (-K) K ×ˢ Set.Icc (ρ - 1) (ρ + 1)
    have hcont_d : ContinuousOn (fun p : ℝ × ℝ =>
        ((2 * Real.pi * p.1 * deriv m (2 * Real.pi * p.1 * p.2) : ℝ) : ℂ) * η p.1) S :=
      (Complex.continuous_ofReal.comp ((continuous_const.mul continuous_fst).mul
        (hm1_cd.continuous.comp ((continuous_const.mul continuous_fst).mul continuous_snd)))).continuousOn.mul
        (hη_cd.continuous.comp continuous_fst).continuousOn
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont_d
    have hexp_c : Continuous (fun ξ : ℝ => Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (z : ℂ)))) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.mul continuous_const))
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball ρ 1) (Metric.ball_mem_nhds ρ zero_lt_one)
      (F := fun (r : ℝ) (ξ : ℝ) => Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (z : ℂ))) * ((m (2 * Real.pi * ξ * r) : ℂ) * η ξ))
      (F' := fun (r : ℝ) (ξ : ℝ) => Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (z : ℂ))) *
        (((2 * Real.pi * ξ * deriv m (2 * Real.pi * ξ * r) : ℝ) : ℂ) * η ξ))
      (Eventually.of_forall fun r => (hexp_c.mul ((Complex.continuous_ofReal.comp (hm_cd.continuous.comp
        ((continuous_const.mul continuous_id).mul continuous_const))).mul hη_cd.continuous)).aestronglyMeasurable)
      ((hexp_c.mul ((Complex.continuous_ofReal.comp (hm_cd.continuous.comp
        ((continuous_const.mul continuous_id).mul continuous_const))).mul hη_cd.continuous)).continuousOn.integrableOn_Icc)
      ((hexp_c.mul ((Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).mul
        (hm1_cd.continuous.comp ((continuous_const.mul continuous_id).mul continuous_const)))).mul hη_cd.continuous)).aestronglyMeasurable)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ r hr
        have hr_mem : r ∈ Set.Icc (ρ - 1) (ρ + 1) := by
          have h1 : |r - ρ| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hr
          rw [abs_sub_lt_iff] at h1; exact ⟨by linarith, by linarith⟩
        rw [norm_mul, hnorm_exp ξ z, one_mul]
        exact hM (ξ, r) ⟨hξ, hr_mem⟩)
      (integrable_const M)
      (ae_of_all _ fun ξ r _ => by
        have hlin : HasDerivAt (fun s : ℝ => 2 * Real.pi * ξ * s) (2 * Real.pi * ξ) r := by
          simpa using (hasDerivAt_id' r).const_mul (2 * Real.pi * ξ)
        have h1 := ((hm_cd.differentiable (by simp) _).hasDerivAt.comp r hlin).ofReal_comp
        have h2 := (h1.mul_const (η ξ)).const_mul (Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (z : ℂ))))
        exact h2.congr_deriv (by push_cast; ring))).2
  · have hfn : (fun t : ℝ => 𝓕⁻ (fun ξ : ℝ => (m (2 * Real.pi * ξ * ρ) : ℂ) * η ξ) t) =
        fun t : ℝ => ∫ ξ in Set.Icc (-K) K, Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (t : ℂ))) *
          ((m (2 * Real.pi * ξ * ρ) : ℂ) * η ξ) := funext fun t =>
      hrew _ t fun ξ hξ => by rw [hη_supp ξ hξ, mul_zero]
    rw [hfn, hrew (fun ξ => (2 * Real.pi * Complex.I * (ξ : ℂ)) * ((m (2 * Real.pi * ξ * ρ) : ℂ) * η ξ)) z
      fun ξ hξ => by rw [hη_supp ξ hξ, mul_zero, mul_zero]]
    have hcont_f : Continuous (fun ξ : ℝ => (m (2 * Real.pi * ξ * ρ) : ℂ) * η ξ) :=
      (Complex.continuous_ofReal.comp (hm_cd.continuous.comp ((continuous_const.mul continuous_id).mul continuous_const))).mul
        hη_cd.continuous
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((continuous_const.mul Complex.continuous_ofReal).mul hcont_f).continuousOn
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) (Filter.univ_mem : Set.univ ∈ 𝓝 z)
      (F := fun (t : ℝ) (ξ : ℝ) => Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (t : ℂ))) *
        ((m (2 * Real.pi * ξ * ρ) : ℂ) * η ξ))
      (F' := fun (t : ℝ) (ξ : ℝ) => Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (t : ℂ))) *
        ((2 * Real.pi * Complex.I * (ξ : ℂ)) * ((m (2 * Real.pi * ξ * ρ) : ℂ) * η ξ)))
      (Eventually.of_forall fun t =>
        ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.mul continuous_const))).mul
          hcont_f).aestronglyMeasurable)
      (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.mul continuous_const))).mul
          hcont_f).continuousOn.integrableOn_Icc)
      (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.mul continuous_const))).mul
          ((continuous_const.mul Complex.continuous_ofReal).mul hcont_f)).aestronglyMeasurable)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ t _
        rw [norm_mul, hnorm_exp ξ t, one_mul]
        exact hM ξ hξ)
      (integrable_const M)
      (ae_of_all _ fun ξ t _ => by
        have hlin : HasDerivAt (fun s : ℝ => 2 * Real.pi * Complex.I * ((ξ : ℂ) * (s : ℂ)))
            (2 * Real.pi * Complex.I * (ξ : ℂ)) t := by
          have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
          convert ((h1.const_mul (ξ : ℂ)).const_mul (2 * Real.pi * Complex.I)) using 1; ring
        have h2 := hlin.cexp.mul_const ((m (2 * Real.pi * ξ * ρ) : ℂ) * η ξ)
        exact h2.congr_deriv (by ring))).2

/-- Helper: if `f : Lp ℂ 2 volume` satisfies `∫ ξ, star (f ξ) * η ξ = 0` for all
compactly supported `η : 𝓢(ℝ, ℂ)`, then `f = 0` (hence `f =ᵐ[volume] 0`). -/
private lemma lp_eq_zero_of_ortho_compactSupport (f : Lp ℂ 2 (volume : Measure ℝ))
    (h : ∀ η : 𝓢(ℝ, ℂ), HasCompactSupport (η : ℝ → ℂ) →
      inner ℂ f (η.toLp 2 volume) = 0) :
    f = 0 := by
  have hall_S : ∀ g : 𝓢(ℝ, ℂ), inner ℂ f (g.toLp 2 volume) = 0 := by
    intro g
    have hcont : Continuous (fun s : 𝓢(ℝ, ℂ) => inner ℂ f (toLpCLM ℂ ℂ 2 volume s)) :=
      (innerSL ℂ f).continuous.comp (toLpCLM ℂ ℂ 2 volume).continuous
    have hclosed : IsClosed {s : 𝓢(ℝ, ℂ) | inner ℂ f (toLpCLM ℂ ℂ 2 volume s) = 0} :=
      isClosed_eq hcont continuous_const
    have hsub : {s : 𝓢(ℝ, ℂ) | HasCompactSupport (s : ℝ → ℂ)} ⊆
        {s : 𝓢(ℝ, ℂ) | inner ℂ f (toLpCLM ℂ ℂ 2 volume s) = 0} := fun s hs => h s hs
    have hdens := SchwartzMap.dense_hasCompactSupport (E := ℝ) (F := ℂ)
    have hmem := hclosed.closure_subset_iff.mpr hsub (hdens g)
    exact hmem
  have hall_L2 : ∀ w : Lp ℂ 2 (volume : Measure ℝ), inner ℂ f w = 0 := by
    intro w
    have hcont : Continuous (fun v : Lp ℂ 2 (volume : Measure ℝ) => inner ℂ f v) :=
      (innerSL ℂ f).continuous
    have hclosed : IsClosed {v : Lp ℂ 2 (volume : Measure ℝ) | inner ℂ f v = 0} :=
      isClosed_eq hcont continuous_const
    have hdens := SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) (μ := volume)
      ENNReal.ofNat_ne_top
    have hsub : Set.range (toLpCLM ℂ ℂ 2 (volume : Measure ℝ)) ⊆
        {v : Lp ℂ 2 (volume : Measure ℝ) | inner ℂ f v = 0} := by
      rintro _ ⟨g, rfl⟩; exact hall_S g
    exact hclosed.closure_subset_iff.mpr hsub (hdens w)
  exact inner_self_eq_zero.mp (hall_L2 f)

set_option maxHeartbeats 600000 in
/-- **Exact Fourier–Bessel Factorization via the Wronskian Method (Theorem 1(b), Steps 4–6):**
For any `C²` harmonic `u ∈ L²(cylBore R_in)` and any `0 < R' < R_in`, letting `U = azimAvg u`
and `U_L2 ρ : Lp ℂ 2 volume` be `z ↦ (U ρ z : ℂ)`, its `L²` Fourier transform `Uhat ρ = 𝓕 (U_L2 ρ)`
satisfies for every `ρ ∈ [0, R']`:
`Uhat ρ =ᵐ[volume] fun ξ => (besselI0 (2 * π * ξ * ρ) : ℂ) * Uhat 0 ξ`. -/
theorem azimAvg_fourier_bessel_factorization {R_in R' : ℝ} (hR' : 0 < R') (hRlt : R' < R_in)
    {u : E3 → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u (cylBore R_in))
    (hu_harm : ∀ x ∈ cylBore R_in, lap3 u x = 0)
    (hu_L2 : MemLp u 2 (volume.restrict (cylBore R_in))) :
    ∃ (U_L2 : ∀ ρ ∈ Set.Icc (0 : ℝ) R', Lp ℂ 2 (volume : Measure ℝ)),
      (∀ (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) R'), (U_L2 ρ hρ : ℝ → ℂ) =ᵐ[volume] fun z => (azimAvg u ρ z : ℂ)) ∧
      (∀ (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) R'),
        ((𝓕 (U_L2 ρ hρ) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
          fun ξ => (besselI0 (2 * Real.pi * ξ * ρ) : ℂ) *
            ((𝓕 (U_L2 0 ⟨le_refl 0, hR'.le⟩) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ) := by
  obtain ⟨Uρ, Uρρ, Uz, Uzz, M, hM_nn, hbd, hder_ρ, hder_z, hcont_z, hcont_ρ, hL2_van, hpde, _⟩ :=
    azimAvg_pde_and_bounds hR' hRlt hu_cd hu_harm hu_L2
  let U := azimAvg u
  have hUc_L2 : ∀ (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) R'), MemLp (fun z : ℝ => (U ρ z : ℂ)) 2 volume :=
    fun ρ hρ => Complex.ofRealCLM.comp_memLp' (hL2_van ρ hρ).1
  let U_L2 : ∀ ρ ∈ Set.Icc (0 : ℝ) R', Lp ℂ 2 (volume : Measure ℝ) :=
    fun ρ hρ => (hUc_L2 ρ hρ).toLp (fun z => (U ρ z : ℂ))
  have hU_coe : ∀ (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) R'),
      (U_L2 ρ hρ : ℝ → ℂ) =ᵐ[volume] fun z => (U ρ z : ℂ) :=
    fun ρ hρ => (hUc_L2 ρ hρ).coeFn_toLp
  refine ⟨U_L2, hU_coe, ?_⟩
  have hI0_cd : ContDiff ℝ ∞ besselI0 := contDiff_besselI0
  have hI1_cd : ContDiff ℝ ∞ besselI1 := contDiff_besselI1
  have hI1'_cd : ContDiff ℝ ∞ (deriv besselI1) := (contDiff_infty_iff_deriv.mp hI1_cd).2
  have hinv_I0_cd : ContDiff ℝ ∞ (fun t : ℝ => (besselI0 t)⁻¹) :=
    hI0_cd.inv fun t => by linarith [besselI0_nonneg t]
  -- Step A: Wronskian vanishing `W_η ρ = 0` for every `η ∈ C^∞_c(ℝ, ℂ)` and `ρ ∈ [0, R']`!
  have hW_zero : ∀ (η : ℝ → ℂ), ContDiff ℝ ∞ η → HasCompactSupport η →
      ∀ ρ ∈ Set.Icc (0 : ℝ) R',
        (ρ : ℂ) * ∫ z : ℝ, ((Uρ ρ z : ℂ) * 𝓕⁻ (fun ξ => (besselI0 (2 * Real.pi * ξ * ρ) : ℂ) * η ξ) z -
          (U ρ z : ℂ) * 𝓕⁻ (fun ξ => ((2 * Real.pi * ξ * besselI1 (2 * Real.pi * ξ * ρ) : ℝ) : ℂ) * η ξ) z) = 0 := by
    intro η hη_cd hη_cs
    obtain ⟨K, hK_pos, hη_supp⟩ : ∃ K : ℝ, 0 < K ∧ ∀ ξ : ℝ, K ≤ |ξ| → η ξ = 0 := by
      obtain ⟨r, hr⟩ := hη_cs.isBounded.subset_closedBall (0 : ℝ)
      refine ⟨max r 0 + 1, by positivity, fun ξ hξ => ?_⟩
      by_contra hne
      have hmem : ξ ∈ Metric.closedBall (0 : ℝ) r := hr (subset_tsupport η hne)
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
      linarith [le_max_left r 0]
    let K0 : ℝ → ℝ → ℂ := fun ρ z => 𝓕⁻ (fun ξ : ℝ => (besselI0 (2 * Real.pi * ξ * ρ) : ℂ) * η ξ) z
    let K1 : ℝ → ℝ → ℂ := fun ρ z => 𝓕⁻ (fun ξ : ℝ => ((2 * Real.pi * ξ * besselI1 (2 * Real.pi * ξ * ρ) : ℝ) : ℂ) * η ξ) z
    let K2 : ℝ → ℝ → ℂ := fun ρ z => 𝓕⁻ (fun ξ : ℝ => (((2 * Real.pi * ξ) ^ 2 * deriv besselI1 (2 * Real.pi * ξ * ρ) : ℝ) : ℂ) * η ξ) z
    let K0z : ℝ → ℝ → ℂ := fun ρ z => 𝓕⁻ (fun ξ : ℝ => (2 * Real.pi * Complex.I * (ξ : ℂ)) * ((besselI0 (2 * Real.pi * ξ * ρ) : ℂ) * η ξ)) z
    let K0zz : ℝ → ℝ → ℂ := fun ρ z => 𝓕⁻ (fun ξ : ℝ => (-(2 * Real.pi * ξ) ^ 2 : ℂ) * ((besselI0 (2 * Real.pi * ξ * ρ) : ℂ) * η ξ)) z
    -- Uniform `C / (1 + (2π z)²)` decay for `K0, K1, K2, K0z, K0zz` on `ρ ∈ [0, R']`!
    have hη_xi_cd : ContDiff ℝ ∞ (fun ξ : ℝ => ((2 * Real.pi * ξ : ℝ) : ℂ) * η ξ) :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul hη_cd
    have hη_xi2_cd : ContDiff ℝ ∞ (fun ξ : ℝ => (((2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ) * η ξ) :=
      (Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_id).pow 2)).mul hη_cd
    obtain ⟨C0, hC0_nn, hC0⟩ := uniform_decay_fourierInv_mul hI0_cd hη_cd hK_pos hR' hη_supp
    obtain ⟨C1, hC1_nn, hC1⟩ := uniform_decay_fourierInv_mul hI1_cd hη_xi_cd hK_pos hR'
      (fun ξ hξ => by rw [hη_supp ξ hξ, mul_zero])
    obtain ⟨C2, hC2_nn, hC2⟩ := uniform_decay_fourierInv_mul hI1'_cd hη_xi2_cd hK_pos hR'
      (fun ξ hξ => by rw [hη_supp ξ hξ, mul_zero])
    have hK1_eq : ∀ ρ z, K1 ρ z = 𝓕⁻ (fun ξ : ℝ => (besselI1 (2 * Real.pi * ξ * ρ) : ℂ) * (((2 * Real.pi * ξ : ℝ) : ℂ) * η ξ)) z :=
      fun ρ z => by
        dsimp only [K1]
        have hf : (fun ξ : ℝ => ((2 * Real.pi * ξ * besselI1 (2 * Real.pi * ξ * ρ) : ℝ) : ℂ) * η ξ) =
            fun ξ : ℝ => (besselI1 (2 * Real.pi * ξ * ρ) : ℂ) * (((2 * Real.pi * ξ : ℝ) : ℂ) * η ξ) :=
          funext fun ξ => by push_cast; ring
        rw [hf]
    have hK2_eq : ∀ ρ z, K2 ρ z = 𝓕⁻ (fun ξ : ℝ => ((deriv besselI1 (2 * Real.pi * ξ * ρ) : ℝ) : ℂ) * ((((2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ) * η ξ)) z :=
      fun ρ z => by
        dsimp only [K2]
        have hf : (fun ξ : ℝ => (((2 * Real.pi * ξ) ^ 2 * deriv besselI1 (2 * Real.pi * ξ * ρ) : ℝ) : ℂ) * η ξ) =
            fun ξ : ℝ => ((deriv besselI1 (2 * Real.pi * ξ * ρ) : ℝ) : ℂ) * ((((2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ) * η ξ) :=
          funext fun ξ => by push_cast; ring
        rw [hf]
    have hK0z_eq : ∀ ρ z, K0z ρ z = 𝓕⁻ (fun ξ : ℝ => (besselI0 (2 * Real.pi * ξ * ρ) : ℂ) * (Complex.I * (((2 * Real.pi * ξ : ℝ) : ℂ) * η ξ))) z :=
      fun ρ z => by
        dsimp only [K0z]
        have hf : (fun ξ : ℝ => (2 * Real.pi * Complex.I * (ξ : ℂ)) * ((besselI0 (2 * Real.pi * ξ * ρ) : ℂ) * η ξ)) =
            fun ξ : ℝ => (besselI0 (2 * Real.pi * ξ * ρ) : ℂ) * (Complex.I * (((2 * Real.pi * ξ : ℝ) : ℂ) * η ξ)) :=
          funext fun ξ => by push_cast; ring
        rw [hf]
    have hK0zz_eq : ∀ ρ z, K0zz ρ z = 𝓕⁻ (fun ξ : ℝ => (besselI0 (2 * Real.pi * ξ * ρ) : ℂ) * (-((((2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ) * η ξ))) z :=
      fun ρ z => by
        dsimp only [K0zz]
        have hf : (fun ξ : ℝ => (-(2 * Real.pi * ξ) ^ 2 : ℂ) * ((besselI0 (2 * Real.pi * ξ * ρ) : ℂ) * η ξ)) =
            fun ξ : ℝ => (besselI0 (2 * Real.pi * ξ * ρ) : ℂ) * (-((((2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ) * η ξ)) :=
          funext fun ξ => by push_cast; ring
        rw [hf]
    obtain ⟨Cz, hCz_nn, hCz⟩ := uniform_decay_fourierInv_mul hI0_cd (contDiff_const.mul hη_xi_cd) hK_pos hR'
      (fun ξ hξ => by simp [hη_supp ξ hξ])
    obtain ⟨Czz, hCzz_nn, hCzz⟩ := uniform_decay_fourierInv_mul hI0_cd hη_xi2_cd.neg hK_pos hR'
      (fun ξ hξ => by simp [hη_supp ξ hξ])
    -- Derivatives of `K0, K1` in `ρ` and `K0, K0z` in `z`!
    have hK0_dρ : ∀ ρ z, HasDerivAt (fun r => K0 r z) (K1 ρ z) ρ := fun ρ z => by
      have h := (fourierInv_mul_derivs hI0_cd hη_cd hK_pos hη_supp ρ z).1
      have hd : ∀ t, deriv besselI0 t = besselI1 t := fun t => (hasDerivAt_besselI0 t).deriv
      simpa [K0, K1, hd] using h
    have hK1_dρ : ∀ (ρ z : ℝ), HasDerivAt (fun r => K1 r z) (K2 ρ z) ρ := fun ρ z => by
      have h := (fourierInv_mul_derivs hI1_cd hη_xi_cd hK_pos (fun ξ hξ => by rw [hη_supp ξ hξ, mul_zero]) ρ z).1
      have hfn1 : (fun r => K1 r z) = fun r => 𝓕⁻ (fun ξ : ℝ => (besselI1 (2 * Real.pi * ξ * r) : ℂ) * (((2 * Real.pi * ξ : ℝ) : ℂ) * η ξ)) z :=
        funext fun r => hK1_eq r z
      rw [hfn1]
      refine h.congr_deriv ?_
      dsimp only [K2]
      have hf : (fun ξ : ℝ => ((2 * Real.pi * ξ * deriv besselI1 (2 * Real.pi * ξ * ρ) : ℝ) : ℂ) * (((2 * Real.pi * ξ : ℝ) : ℂ) * η ξ)) =
          fun ξ : ℝ => (((2 * Real.pi * ξ) ^ 2 * deriv besselI1 (2 * Real.pi * ξ * ρ) : ℝ) : ℂ) * η ξ :=
        funext fun ξ => by push_cast; ring
      rw [hf]
    have hK0_dz : ∀ (ρ z : ℝ), HasDerivAt (fun t => K0 ρ t) (K0z ρ z) z := fun ρ z =>
      (fourierInv_mul_derivs hI0_cd hη_cd hK_pos hη_supp ρ z).2
    have hK0z_dz : ∀ (ρ z : ℝ), HasDerivAt (fun t => K0z ρ t) (K0zz ρ z) z := fun ρ z => by
      have h := (fourierInv_mul_derivs hI0_cd ((contDiff_const (c := Complex.I)).mul hη_xi_cd) hK_pos
        (fun ξ hξ => by simp [hη_supp ξ hξ]) ρ z).2
      have hfn1 : (fun t => K0z ρ t) = fun t => 𝓕⁻ (fun ξ : ℝ => (besselI0 (2 * Real.pi * ξ * ρ) : ℂ) *
          (Complex.I * (((2 * Real.pi * ξ : ℝ) : ℂ) * η ξ))) t := funext fun t => hK0z_eq ρ t
      rw [hfn1]
      refine h.congr_deriv ?_
      dsimp only [K0zz]
      have hf : (fun ξ : ℝ => 2 * Real.pi * Complex.I * (ξ : ℂ) *
            ((besselI0 (2 * Real.pi * ξ * ρ) : ℂ) * (Complex.I * (((2 * Real.pi * ξ : ℝ) : ℂ) * η ξ)))) =
          fun ξ : ℝ => (-(2 * Real.pi * ξ) ^ 2 : ℂ) * ((besselI0 (2 * Real.pi * ξ * ρ) : ℂ) * η ξ) := by
        ext ξ
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        push_cast; linear_combination ((besselI0 (2 * Real.pi * ξ * ρ) : ℂ) * (2 * Real.pi * (ξ : ℂ)) ^ 2 * η ξ) * hI2
      rw [hf]
    -- Axisymmetric PDE for `K0`: `ρ * K2 ρ z + K1 ρ z + ρ * K0zz ρ z = 0`!
    have hK_pde : ∀ (ρ z : ℝ), (ρ : ℂ) * K2 ρ z + K1 ρ z + (ρ : ℂ) * K0zz ρ z = 0 := fun ρ z => by
      have hlin : ∀ (a b : ℝ → ℂ), Integrable a volume → Integrable b volume →
          𝓕⁻ a z + 𝓕⁻ b z = 𝓕⁻ (fun ξ => a ξ + b ξ) z := fun a b ha hb => by
        rw [Real.fourierInv_eq', Real.fourierInv_eq', Real.fourierInv_eq', ← integral_add]
        · refine integral_congr_ae (ae_of_all _ fun ξ => by simp only [smul_eq_mul]; ring)
        · exact ha.norm.mono' ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)).aestronglyMeasurable.smul ha.aestronglyMeasurable)
            (ae_of_all _ fun ξ => by
              rw [norm_smul, Complex.norm_exp, show (↑(2 * Real.pi * inner ℝ ξ z) * Complex.I).re = 0 by
                simp [Complex.mul_re, Complex.I_re, Complex.I_im], Real.exp_zero, one_mul])
        · exact hb.norm.mono' ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)).aestronglyMeasurable.smul hb.aestronglyMeasurable)
            (ae_of_all _ fun ξ => by
              rw [norm_smul, Complex.norm_exp, show (↑(2 * Real.pi * inner ℝ ξ z) * Complex.I).re = 0 by
                simp [Complex.mul_re, Complex.I_re, Complex.I_im], Real.exp_zero, one_mul])
      have hsc : ∀ (c : ℂ) (a : ℝ → ℂ), c * 𝓕⁻ a z = 𝓕⁻ (fun ξ => c * a ξ) z := fun c a => by
        rw [Real.fourierInv_eq', Real.fourierInv_eq', ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun ξ => by simp [smul_eq_mul]; ring)
      have hint_cs : ∀ (f : ℝ → ℂ), Continuous f → (∀ ξ, K ≤ |ξ| → f ξ = 0) → Integrable f volume := fun f hf hfs =>
        hf.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -K) (b := K))
          fun ξ hξ => by
            by_contra hnot; simp only [Set.mem_Icc, not_and_or, not_le] at hnot
            exact hξ (hfs ξ (by rcases hnot with h1 | h2 <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]] <;> linarith)))
      have hi1 : Integrable (fun ξ : ℝ => (ρ : ℂ) * ((((2 * Real.pi * ξ) ^ 2 * deriv besselI1 (2 * Real.pi * ξ * ρ) : ℝ) : ℂ) * η ξ)) volume :=
        hint_cs _ (continuous_const.mul ((Complex.continuous_ofReal.comp (((continuous_const.mul continuous_id).pow 2).mul
          (hI1'_cd.continuous.comp ((continuous_const.mul continuous_id).mul continuous_const)))).mul hη_cd.continuous))
          (fun ξ hξ => by rw [hη_supp ξ hξ, mul_zero, mul_zero])
      have hi2 : Integrable (fun ξ : ℝ => ((2 * Real.pi * ξ * besselI1 (2 * Real.pi * ξ * ρ) : ℝ) : ℂ) * η ξ) volume :=
        hint_cs _ ((Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).mul
          (hI1_cd.continuous.comp ((continuous_const.mul continuous_id).mul continuous_const)))).mul hη_cd.continuous)
          (fun ξ hξ => by rw [hη_supp ξ hξ, mul_zero])
      have hi3 : Integrable (fun ξ : ℝ => (ρ : ℂ) * ((-(2 * Real.pi * ξ) ^ 2 : ℂ) * ((besselI0 (2 * Real.pi * ξ * ρ) : ℂ) * η ξ))) volume :=
        hint_cs _ (continuous_const.mul (((continuous_const.mul Complex.continuous_ofReal).pow 2).neg.mul
          ((Complex.continuous_ofReal.comp (hI0_cd.continuous.comp ((continuous_const.mul continuous_id).mul continuous_const))).mul hη_cd.continuous)))
          (fun ξ hξ => by rw [hη_supp ξ hξ, mul_zero, mul_zero, mul_zero])
      have hi12 : Integrable (fun ξ : ℝ =>
          (ρ : ℂ) * ((((2 * Real.pi * ξ) ^ 2 * deriv besselI1 (2 * Real.pi * ξ * ρ) : ℝ) : ℂ) * η ξ) +
          ((2 * Real.pi * ξ * besselI1 (2 * Real.pi * ξ * ρ) : ℝ) : ℂ) * η ξ) volume := hi1.add hi2
      dsimp only [K2, K1, K0zz]
      rw [hsc, hsc, hlin _ _ hi1 hi2, hlin _ _ hi12 hi3]
      have hzero : (fun ξ : ℝ =>
          ((ρ : ℂ) * ((((2 * Real.pi * ξ) ^ 2 * deriv besselI1 (2 * Real.pi * ξ * ρ) : ℝ) : ℂ) * η ξ) +
           ((2 * Real.pi * ξ * besselI1 (2 * Real.pi * ξ * ρ) : ℝ) : ℂ) * η ξ) +
          (ρ : ℂ) * ((-(2 * Real.pi * ξ) ^ 2 : ℂ) * ((besselI0 (2 * Real.pi * ξ * ρ) : ℂ) * η ξ))) = fun _ => 0 := by
        ext ξ
        have hode := besselI0_ode (2 * Real.pi * ξ * ρ)
        have hode_c : ((2 * Real.pi * ξ * ρ * deriv besselI1 (2 * Real.pi * ξ * ρ) +
            besselI1 (2 * Real.pi * ξ * ρ) : ℝ) : ℂ) = ((2 * Real.pi * ξ * ρ * besselI0 (2 * Real.pi * ξ * ρ) : ℝ) : ℂ) := by
          exact_mod_cast hode
        push_cast at hode_c ⊢
        linear_combination (2 * Real.pi * (ξ : ℂ) * η ξ) * hode_c
      rw [hzero, Real.fourierInv_eq']; simp
    -- Continuity helpers in `z` for `K0, K1, K2, K0zz`
    have hK0_cz : ∀ r : ℝ, Continuous (K0 r) := fun r =>
      continuous_iff_continuousAt.mpr fun z => (hK0_dz r z).continuousAt
    have hK1_cz : ∀ r : ℝ, Continuous (K1 r) := fun r => by
      have hf : K1 r = fun t => 𝓕⁻ (fun ξ : ℝ => (besselI1 (2 * Real.pi * ξ * r) : ℂ) * (((2 * Real.pi * ξ : ℝ) : ℂ) * η ξ)) t :=
        funext (hK1_eq r)
      rw [hf]
      exact continuous_iff_continuousAt.mpr fun z =>
        (fourierInv_mul_derivs hI1_cd hη_xi_cd hK_pos (fun ξ hξ => by rw [hη_supp ξ hξ, mul_zero]) r z).2.continuousAt
    have hK2_cz : ∀ r : ℝ, Continuous (K2 r) := fun r => by
      have hf : K2 r = fun t => 𝓕⁻ (fun ξ : ℝ => ((deriv besselI1 (2 * Real.pi * ξ * r) : ℝ) : ℂ) * ((((2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ) * η ξ)) t :=
        funext (hK2_eq r)
      rw [hf]
      exact continuous_iff_continuousAt.mpr fun z =>
        (fourierInv_mul_derivs hI1'_cd hη_xi2_cd hK_pos (fun ξ hξ => by rw [hη_supp ξ hξ, mul_zero]) r z).2.continuousAt
    have hK0zz_cz : ∀ r : ℝ, Continuous (K0zz r) := fun r => by
      have hf : K0zz r = fun t => 𝓕⁻ (fun ξ : ℝ => (besselI0 (2 * Real.pi * ξ * r) : ℂ) * (-((((2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ) * η ξ))) t :=
        funext (hK0zz_eq r)
      rw [hf]
      exact continuous_iff_continuousAt.mpr fun z =>
        (fourierInv_mul_derivs hI0_cd hη_xi2_cd.neg hK_pos (fun ξ hξ => by simp [hη_supp ξ hξ]) r z).2.continuousAt
    -- Now define the Wronskian `W(ρ)` and prove `W'(ρ) = 0` on `(0, R')` and `W` continuous on `[0, R']`!
    let W : ℝ → ℂ := fun ρ => (ρ : ℂ) * ∫ z : ℝ, ((Uρ ρ z : ℂ) * K0 ρ z - (U ρ z : ℂ) * K1 ρ z)
    let Ctot := (R' + 1) * M * (C0 + C1 + C2) + M * (C0 + C1)
    have hCtot_nn : 0 ≤ Ctot := by positivity
    have hW_cont : ContinuousOn W (Set.Icc 0 R') := by
      refine Complex.continuous_ofReal.continuousOn.mul (continuousOn_of_dominated
        (bound := fun z => (M * (C0 + C1)) * (1 / (1 + (2 * Real.pi * z) ^ 2)))
        (fun ρ hρ => (((Complex.continuous_ofReal.comp (hcont_z ρ hρ).2.1).mul (hK0_cz ρ)).sub
          ((Complex.continuous_ofReal.comp (hcont_z ρ hρ).1).mul (hK1_cz ρ))).aestronglyMeasurable)
        (fun ρ hρ => ae_of_all _ fun z => by
          have h1 := hC0 ρ hρ z
          have h2 : ‖K1 ρ z‖ ≤ C1 / (1 + (2 * Real.pi * z) ^ 2) := by rw [hK1_eq]; exact hC1 ρ hρ z
          have hb := hbd ρ hρ z
          calc ‖(Uρ ρ z : ℂ) * K0 ρ z - (U ρ z : ℂ) * K1 ρ z‖
              ≤ ‖(Uρ ρ z : ℂ) * K0 ρ z‖ + ‖(U ρ z : ℂ) * K1 ρ z‖ := norm_sub_le _ _
            _ = |Uρ ρ z| * ‖K0 ρ z‖ + |U ρ z| * ‖K1 ρ z‖ := by simp [norm_mul]
            _ ≤ M * (C0 / (1 + (2 * Real.pi * z) ^ 2)) + M * (C1 / (1 + (2 * Real.pi * z) ^ 2)) :=
                add_le_add (mul_le_mul hb.2.1 h1 (norm_nonneg _) hM_nn)
                  (mul_le_mul hb.1 h2 (norm_nonneg _) hM_nn)
            _ = (M * (C0 + C1)) * (1 / (1 + (2 * Real.pi * z) ^ 2)) := by ring)
        (integrable_inv_one_add_two_pi_sq.const_mul (M * (C0 + C1)))
        (ae_of_all _ fun z =>
          (((Complex.continuous_ofReal.comp_continuousOn (hcont_ρ z).2.1).mul
            (continuous_iff_continuousAt.mpr fun ρ => (hK0_dρ ρ z).continuousAt).continuousOn).sub
           ((Complex.continuous_ofReal.comp_continuousOn (hcont_ρ z).1).mul
            (continuous_iff_continuousAt.mpr fun ρ => (hK1_dρ ρ z).continuousAt).continuousOn))))
    have hW_deriv : ∀ ρ ∈ Set.Ioo (0 : ℝ) R', HasDerivAt W 0 ρ := by
      intro ρ hρ
      have hρ_cc : ρ ∈ Set.Icc (0 : ℝ) R' := ⟨hρ.1.le, hρ.2.le⟩
      have hF_eq : W = fun (r : ℝ) => ∫ z : ℝ, (r : ℂ) * ((Uρ r z : ℂ) * K0 r z - (U r z : ℂ) * K1 r z) := by
        ext r; dsimp only [W]; rw [integral_const_mul]
      have hW'_int : HasDerivAt W
          (∫ z : ℝ, ((((ρ * Uρρ ρ z + Uρ ρ z : ℝ) : ℂ) * K0 ρ z - (U ρ z : ℂ) * ((ρ : ℂ) * K2 ρ z + K1 ρ z)))) ρ := by
        rw [hF_eq]
        have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.Ioo 0 R') (isOpen_Ioo.mem_nhds hρ)
          (F := fun (r : ℝ) (z : ℝ) => (r : ℂ) * ((Uρ r z : ℂ) * K0 r z - (U r z : ℂ) * K1 r z))
          (F' := fun (r : ℝ) (z : ℝ) =>
            (((r * Uρρ r z + Uρ r z : ℝ) : ℂ) * K0 r z - (U r z : ℂ) * ((r : ℂ) * K2 r z + K1 r z)))
          (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hρ) fun r hr =>
            (continuous_const.mul (((Complex.continuous_ofReal.comp (hcont_z r ⟨hr.1.le, hr.2.le⟩).2.1).mul (hK0_cz r)).sub
              ((Complex.continuous_ofReal.comp (hcont_z r ⟨hr.1.le, hr.2.le⟩).1).mul (hK1_cz r)))).aestronglyMeasurable)
          ((integrable_inv_one_add_two_pi_sq.const_mul (R' * M * (C0 + C1))).mono'
            (continuous_const.mul (((Complex.continuous_ofReal.comp (hcont_z ρ hρ_cc).2.1).mul (hK0_cz ρ)).sub
              ((Complex.continuous_ofReal.comp (hcont_z ρ hρ_cc).1).mul (hK1_cz ρ)))).aestronglyMeasurable
            (ae_of_all _ fun z => by
              have hb := hbd ρ hρ_cc z
              have h1 := hC0 ρ hρ_cc z
              have h2 : ‖K1 ρ z‖ ≤ C1 / (1 + (2 * Real.pi * z) ^ 2) := by rw [hK1_eq]; exact hC1 ρ hρ_cc z
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.1.le]
              calc ρ * ‖(Uρ ρ z : ℂ) * K0 ρ z - (U ρ z : ℂ) * K1 ρ z‖
                  ≤ R' * (M * (C0 / (1 + (2 * Real.pi * z) ^ 2)) + M * (C1 / (1 + (2 * Real.pi * z) ^ 2))) :=
                    mul_le_mul hρ.2.le ((norm_sub_le _ _).trans (by
                      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                      exact add_le_add (mul_le_mul hb.2.1 h1 (norm_nonneg _) hM_nn)
                        (mul_le_mul hb.1 h2 (norm_nonneg _) hM_nn))) (norm_nonneg _) hR'.le
                _ = (R' * M * (C0 + C1)) * (1 / (1 + (2 * Real.pi * z) ^ 2)) := by ring))
          ((((Complex.continuous_ofReal.comp ((continuous_const.mul (hcont_z ρ hρ_cc).2.2.1).add (hcont_z ρ hρ_cc).2.1)).mul
              (hK0_cz ρ)).sub
            ((Complex.continuous_ofReal.comp (hcont_z ρ hρ_cc).1).mul
              ((continuous_const.mul (hK2_cz ρ)).add (hK1_cz ρ)))).aestronglyMeasurable)
          (ae_of_all _ fun z r hr => by
            have hr_cc : r ∈ Set.Icc (0 : ℝ) R' := ⟨hr.1.le, hr.2.le⟩
            have hb := hbd r hr_cc z
            have h0 := hC0 r hr_cc z
            have h1 : ‖K1 r z‖ ≤ C1 / (1 + (2 * Real.pi * z) ^ 2) := by rw [hK1_eq]; exact hC1 r hr_cc z
            have h2 : ‖K2 r z‖ ≤ C2 / (1 + (2 * Real.pi * z) ^ 2) := by rw [hK2_eq]; exact hC2 r hr_cc z
            have hU_b : |r * Uρρ r z + Uρ r z| ≤ (R' + 1) * M := by
              calc |r * Uρρ r z + Uρ r z| ≤ |r * Uρρ r z| + |Uρ r z| := abs_add_le _ _
                _ = r * |Uρρ r z| + |Uρ r z| := by rw [abs_mul, abs_of_pos hr.1]
                _ ≤ R' * M + M := add_le_add (mul_le_mul hr.2.le hb.2.2.1 (abs_nonneg _) hR'.le) hb.2.1
                _ = (R' + 1) * M := by ring
            have hK_b : ‖(r : ℂ) * K2 r z + K1 r z‖ ≤ ((R' + 1) * (C2 + C1)) / (1 + (2 * Real.pi * z) ^ 2) := by
              calc ‖(r : ℂ) * K2 r z + K1 r z‖ ≤ ‖(r : ℂ) * K2 r z‖ + ‖K1 r z‖ := norm_add_le _ _
                _ = r * ‖K2 r z‖ + ‖K1 r z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
                _ ≤ R' * (C2 / (1 + (2 * Real.pi * z) ^ 2)) + C1 / (1 + (2 * Real.pi * z) ^ 2) :=
                    add_le_add (mul_le_mul hr.2.le h2 (norm_nonneg _) hR'.le) h1
                _ ≤ ((R' + 1) * (C2 + C1)) / (1 + (2 * Real.pi * z) ^ 2) := by
                    have hd : 0 < 1 + (2 * Real.pi * z) ^ 2 := by positivity
                    rw [← mul_div_assoc, ← add_div]; refine div_le_div_of_nonneg_right ?_ hd.le
                    nlinarith [hR', hC1_nn, hC2_nn]
            calc ‖(((r * Uρρ r z + Uρ r z : ℝ) : ℂ) * K0 r z - (U r z : ℂ) * ((r : ℂ) * K2 r z + K1 r z))‖
                ≤ ‖(((r * Uρρ r z + Uρ r z : ℝ) : ℂ) * K0 r z)‖ + ‖(U r z : ℂ) * ((r : ℂ) * K2 r z + K1 r z)‖ := norm_sub_le _ _
              _ = |r * Uρρ r z + Uρ r z| * ‖K0 r z‖ + |U r z| * ‖(r : ℂ) * K2 r z + K1 r z‖ := by
                  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
              _ ≤ ((R' + 1) * M) * (C0 / (1 + (2 * Real.pi * z) ^ 2)) +
                  M * (((R' + 1) * (C2 + C1)) / (1 + (2 * Real.pi * z) ^ 2)) :=
                  add_le_add (mul_le_mul hU_b h0 (norm_nonneg _) (by positivity))
                    (mul_le_mul hb.1 hK_b (norm_nonneg _) hM_nn)
              _ ≤ Ctot * (1 / (1 + (2 * Real.pi * z) ^ 2)) := by
                  have hd : 0 < 1 + (2 * Real.pi * z) ^ 2 := by positivity
                  dsimp only [Ctot]
                  have heq1 : ((R' + 1) * M) * (C0 / (1 + (2 * Real.pi * z) ^ 2)) +
                      M * (((R' + 1) * (C2 + C1)) / (1 + (2 * Real.pi * z) ^ 2)) =
                      ((R' + 1) * M * (C0 + C1 + C2)) * (1 / (1 + (2 * Real.pi * z) ^ 2)) := by ring
                  rw [heq1]
                  exact mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hM_nn (add_nonneg hC0_nn hC1_nn)]) (by positivity))
          (integrable_inv_one_add_two_pi_sq.const_mul Ctot)
          (ae_of_all _ fun z r hr => by
            have hr_cc : r ∈ Set.Icc (0 : ℝ) R' := ⟨hr.1.le, hr.2.le⟩
            have hdU := (hder_ρ z r hr_cc).1.ofReal_comp
            have hdUρ := (hder_ρ z r hr_cc).2.ofReal_comp
            have hdK0 := hK0_dρ r z
            have hdK1 := hK1_dρ r z
            have hinner := (hdUρ.mul hdK0).sub (hdU.mul hdK1)
            have hprod := (Complex.ofRealCLM.hasDerivAt (x := r)).mul hinner
            exact hprod.congr_deriv (by simp only [Complex.ofRealCLM_apply, Pi.sub_apply, Pi.mul_apply]; push_cast; ring))
        exact hres.2
      -- Apply BOTH PDEs and 1D integration by parts in `z` (`integral_ibp2_eq_zero`)!
      have hint_zero : ∫ z : ℝ, ((((ρ * Uρρ ρ z + Uρ ρ z : ℝ) : ℂ) * K0 ρ z -
          (U ρ z : ℂ) * ((ρ : ℂ) * K2 ρ z + K1 ρ z))) = 0 := by
        have hrew : ∀ z : ℝ,
            (((ρ * Uρρ ρ z + Uρ ρ z : ℝ) : ℂ) * K0 ρ z - (U ρ z : ℂ) * ((ρ : ℂ) * K2 ρ z + K1 ρ z)) =
              -(ρ : ℂ) * ((Uzz ρ z : ℂ) * K0 ρ z - (U ρ z : ℂ) * K0zz ρ z) := fun z => by
          have h1 : ((ρ * Uρρ ρ z + Uρ ρ z : ℝ) : ℂ) = -(ρ : ℂ) * (Uzz ρ z : ℂ) := by
            have := hpde ρ ⟨hρ.1, hρ.2.le⟩ z
            have hreal : ρ * Uρρ ρ z + Uρ ρ z = -(ρ * Uzz ρ z) := by linarith
            rw [hreal]; push_cast; ring
          have h2 : (ρ : ℂ) * K2 ρ z + K1 ρ z = -(ρ : ℂ) * K0zz ρ z := by
            have := hK_pde ρ z
            linear_combination this
          rw [h1, h2]; ring
        simp_rw [hrew, integral_const_mul]
        have hibp : ∫ z : ℝ, ((Uzz ρ z : ℂ) * K0 ρ z - (U ρ z : ℂ) * K0zz ρ z) = 0 := by
          have hcont_ibp : Continuous (fun z : ℝ => (Uzz ρ z : ℂ) * K0 ρ z - (U ρ z : ℂ) * K0zz ρ z) :=
            ((Complex.continuous_ofReal.comp (hcont_z ρ hρ_cc).2.2.2.2).mul (hK0_cz ρ)).sub
              ((Complex.continuous_ofReal.comp (hcont_z ρ hρ_cc).1).mul (hK0zz_cz ρ))
          have hint_ibp : Integrable (fun z : ℝ => (Uzz ρ z : ℂ) * K0 ρ z - (U ρ z : ℂ) * K0zz ρ z) volume := by
            refine (integrable_inv_one_add_two_pi_sq.const_mul (M * (C0 + Czz))).mono'
              hcont_ibp.aestronglyMeasurable (ae_of_all _ fun z => ?_)
            have hb := hbd ρ hρ_cc z
            have h0 := hC0 ρ hρ_cc z
            have hzz : ‖K0zz ρ z‖ ≤ Czz / (1 + (2 * Real.pi * z) ^ 2) := by rw [hK0zz_eq]; exact hCzz ρ hρ_cc z
            calc ‖(Uzz ρ z : ℂ) * K0 ρ z - (U ρ z : ℂ) * K0zz ρ z‖
                ≤ |Uzz ρ z| * ‖K0 ρ z‖ + |U ρ z| * ‖K0zz ρ z‖ := by
                  have h := norm_sub_le ((Uzz ρ z : ℂ) * K0 ρ z) ((U ρ z : ℂ) * K0zz ρ z)
                  simpa [norm_mul] using h
              _ ≤ M * (C0 / (1 + (2 * Real.pi * z) ^ 2)) + M * (Czz / (1 + (2 * Real.pi * z) ^ 2)) :=
                  add_le_add (mul_le_mul hb.2.2.2.2 h0 (norm_nonneg _) hM_nn)
                    (mul_le_mul hb.1 hzz (norm_nonneg _) hM_nn)
              _ = (M * (C0 + Czz)) * (1 / (1 + (2 * Real.pi * z) ^ 2)) := by ring
          have hvan_top : Tendsto (fun z : ℝ => (Uz ρ z : ℂ) * K0 ρ z - (U ρ z : ℂ) * K0z ρ z) atTop (𝓝 0) := by
            have h1 : Tendsto (fun z : ℝ => (Uz ρ z : ℂ) * K0 ρ z) atTop (𝓝 0) := by
              rw [tendsto_zero_iff_norm_tendsto_zero]
              refine squeeze_zero (g := fun z : ℝ => M * (C0 / (1 + (2 * Real.pi * z) ^ 2)))
                (fun z => norm_nonneg _) (fun z => by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                exact mul_le_mul (hbd ρ hρ_cc z).2.2.2.1 (hC0 ρ hρ_cc z) (norm_nonneg _) hM_nn) ?_
              have hinv : Tendsto (fun z : ℝ => (1 + (2 * Real.pi * z) ^ 2)⁻¹) atTop (𝓝 0) :=
                tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1
                  ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_id.const_mul_atTop (by positivity))))
              have hfin := hinv.const_mul (M * C0)
              simpa [div_eq_mul_inv, mul_assoc] using hfin
            have h2 : Tendsto (fun z : ℝ => (U ρ z : ℂ) * K0z ρ z) atTop (𝓝 0) := by
              rw [tendsto_zero_iff_norm_tendsto_zero]
              refine squeeze_zero (g := fun z : ℝ => M * (Cz / (1 + (2 * Real.pi * z) ^ 2)))
                (fun z => norm_nonneg _) (fun z => by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                have hkz : ‖K0z ρ z‖ ≤ Cz / (1 + (2 * Real.pi * z) ^ 2) := by rw [hK0z_eq]; exact hCz ρ hρ_cc z
                exact mul_le_mul (hbd ρ hρ_cc z).1 hkz (norm_nonneg _) hM_nn) ?_
              have hinv : Tendsto (fun z : ℝ => (1 + (2 * Real.pi * z) ^ 2)⁻¹) atTop (𝓝 0) :=
                tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1
                  ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_id.const_mul_atTop (by positivity))))
              simpa [div_eq_mul_inv, mul_assoc] using hinv.const_mul (M * Cz)
            simpa using h1.sub h2
          have hvan_bot : Tendsto (fun z : ℝ => (Uz ρ z : ℂ) * K0 ρ z - (U ρ z : ℂ) * K0z ρ z) atBot (𝓝 0) := by
            have hinv : Tendsto (fun z : ℝ => (1 + (2 * Real.pi * z) ^ 2)⁻¹) atBot (𝓝 0) := by
              have hsq : Tendsto (fun z : ℝ => (2 * Real.pi * z) ^ 2) atBot atTop := by
                have h1 : Tendsto (fun z : ℝ => -(2 * Real.pi * z)) atBot atTop :=
                  tendsto_neg_atBot_atTop.comp (tendsto_id.const_mul_atBot (by positivity))
                have h2 := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1
                exact h2.congr fun z => by dsimp only [Function.comp_apply]; ring
              exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 hsq)
            have h1 : Tendsto (fun z : ℝ => (Uz ρ z : ℂ) * K0 ρ z) atBot (𝓝 0) := by
              rw [tendsto_zero_iff_norm_tendsto_zero]
              refine squeeze_zero (g := fun z : ℝ => M * (C0 / (1 + (2 * Real.pi * z) ^ 2)))
                (fun z => norm_nonneg _) (fun z => by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                exact mul_le_mul (hbd ρ hρ_cc z).2.2.2.1 (hC0 ρ hρ_cc z) (norm_nonneg _) hM_nn) ?_
              simpa [div_eq_mul_inv, mul_assoc] using hinv.const_mul (M * C0)
            have h2 : Tendsto (fun z : ℝ => (U ρ z : ℂ) * K0z ρ z) atBot (𝓝 0) := by
              rw [tendsto_zero_iff_norm_tendsto_zero]
              refine squeeze_zero (g := fun z : ℝ => M * (Cz / (1 + (2 * Real.pi * z) ^ 2)))
                (fun z => norm_nonneg _) (fun z => by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                have hkz : ‖K0z ρ z‖ ≤ Cz / (1 + (2 * Real.pi * z) ^ 2) := by rw [hK0z_eq]; exact hCz ρ hρ_cc z
                exact mul_le_mul (hbd ρ hρ_cc z).1 hkz (norm_nonneg _) hM_nn) ?_
              simpa [div_eq_mul_inv, mul_assoc] using hinv.const_mul (M * Cz)
            simpa using h1.sub h2
          exact integral_ibp2_eq_zero
            (fun z => (hder_z ρ hρ_cc z).1.ofReal_comp)
            (fun z => (hder_z ρ hρ_cc z).2.ofReal_comp)
            (hK0_dz ρ) (hK0z_dz ρ) hint_ibp hcont_ibp hvan_top hvan_bot
        rw [hibp, mul_zero]
      rwa [hint_zero] at hW'_int
    intro ρ hρ
    have hconst : W ρ = W 0 := by
      have hreal : ∀ (g : ℝ → ℝ), ContinuousOn g (Set.Icc 0 R') →
          (∀ r ∈ Set.Ioo (0 : ℝ) R', HasDerivAt g 0 r) → g ρ = g 0 := fun g hgc hgd => by
        have h1 := monotoneOn_of_deriv_nonneg (convex_Icc 0 R') hgc
          (fun r hr => (hgd r (by rwa [interior_Icc] at hr)).differentiableAt.differentiableWithinAt)
          (fun r hr => by rw [(hgd r (by rwa [interior_Icc] at hr)).deriv])
        have h2 := antitoneOn_of_deriv_nonpos (convex_Icc 0 R') hgc
          (fun r hr => (hgd r (by rwa [interior_Icc] at hr)).differentiableAt.differentiableWithinAt)
          (fun r hr => by rw [(hgd r (by rwa [interior_Icc] at hr)).deriv])
        exact le_antisymm (h2 ⟨le_refl 0, hR'.le⟩ hρ hρ.1) (h1 ⟨le_refl 0, hR'.le⟩ hρ hρ.1)
      apply Complex.ext
      · exact hreal (fun r => (W r).re) (Complex.continuous_re.comp_continuousOn hW_cont)
          (fun r hr => (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (hW_deriv r hr)).congr_deriv (map_zero _))
      · exact hreal (fun r => (W r).im) (Complex.continuous_im.comp_continuousOn hW_cont)
          (fun r hr => (Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (hW_deriv r hr)).congr_deriv (map_zero _))
    change W ρ = 0; rw [hconst]; simp [W]
  -- Step B: Quotient pairing `Q_η(ρ) = ∫ z, U(ρ, z) * 𝓕⁻(η / I₀(2π · ρ)) z` is constant on `[0, R']`!
  have hQ_const : ∀ (η : ℝ → ℂ), ContDiff ℝ ∞ η → HasCompactSupport η →
      ∀ ρ ∈ Set.Icc (0 : ℝ) R',
        ∫ z : ℝ, (U ρ z : ℂ) * 𝓕⁻ (fun ξ => ((besselI0 (2 * Real.pi * ξ * ρ))⁻¹ : ℂ) * η ξ) z =
        ∫ z : ℝ, (U 0 z : ℂ) * 𝓕⁻ η z := by
    intro η hη_cd hη_cs
    obtain ⟨K, hK_pos, hη_supp⟩ : ∃ K : ℝ, 0 < K ∧ ∀ ξ : ℝ, K ≤ |ξ| → η ξ = 0 := by
      obtain ⟨r, hr⟩ := hη_cs.isBounded.subset_closedBall (0 : ℝ)
      refine ⟨max r 0 + 1, by positivity, fun ξ hξ => ?_⟩
      by_contra hne
      have hmem : ξ ∈ Metric.closedBall (0 : ℝ) r := hr (subset_tsupport η hne)
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
      linarith [le_max_left r 0]
    let m : ℝ → ℝ := fun t => (besselI0 t)⁻¹
    have hm_cd : ContDiff ℝ ∞ m := hinv_I0_cd
    have hm_d : ∀ t : ℝ, deriv m t = -(besselI1 t / besselI0 t ^ 2) := fun t => by
      have hpos : besselI0 t ≠ 0 := by linarith [besselI0_nonneg t]
      have hd : HasDerivAt m (-besselI1 t / besselI0 t ^ 2) t := (hasDerivAt_besselI0 t).inv hpos
      rw [hd.deriv]; ring
    have hη_xi_cd : ContDiff ℝ ∞ (fun ξ : ℝ => ((2 * Real.pi * ξ : ℝ) : ℂ) * η ξ) :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul hη_cd
    obtain ⟨Cq0, hCq0_nn, hCq0⟩ := uniform_decay_fourierInv_mul hm_cd hη_cd hK_pos hR' hη_supp
    obtain ⟨Cq1, hCq1_nn, hCq1⟩ := uniform_decay_fourierInv_mul (contDiff_infty_iff_deriv.mp hm_cd).2
      hη_xi_cd hK_pos hR' (fun ξ hξ => by rw [hη_supp ξ hξ, mul_zero])
    let L0 : ℝ → ℝ → ℂ := fun ρ z => 𝓕⁻ (fun ξ : ℝ => (m (2 * Real.pi * ξ * ρ) : ℂ) * η ξ) z
    let L1 : ℝ → ℝ → ℂ := fun ρ z => 𝓕⁻ (fun ξ : ℝ => ((2 * Real.pi * ξ * deriv m (2 * Real.pi * ξ * ρ) : ℝ) : ℂ) * η ξ) z
    have hL1_eq : ∀ ρ z, L1 ρ z = 𝓕⁻ (fun ξ : ℝ => ((deriv m (2 * Real.pi * ξ * ρ) : ℝ) : ℂ) * (((2 * Real.pi * ξ : ℝ) : ℂ) * η ξ)) z :=
      fun ρ z => by
        dsimp only [L1]
        have hf : (fun ξ : ℝ => ((2 * Real.pi * ξ * deriv m (2 * Real.pi * ξ * ρ) : ℝ) : ℂ) * η ξ) =
            fun ξ : ℝ => ((deriv m (2 * Real.pi * ξ * ρ) : ℝ) : ℂ) * (((2 * Real.pi * ξ : ℝ) : ℂ) * η ξ) :=
          funext fun ξ => by push_cast; ring
        rw [hf]
    let Q : ℝ → ℂ := fun ρ => ∫ z : ℝ, (U ρ z : ℂ) * L0 ρ z
    have hQ_cont : ContinuousOn Q (Set.Icc 0 R') := by
      refine continuousOn_of_dominated (bound := fun z => (M * Cq0) * (1 / (1 + (2 * Real.pi * z) ^ 2)))
        (fun ρ hρ => ((Complex.continuous_ofReal.comp (hcont_z ρ hρ).1).mul
          (continuous_iff_continuousAt.mpr fun z => (fourierInv_mul_derivs hm_cd hη_cd hK_pos hη_supp ρ z).2.continuousAt)).aestronglyMeasurable)
        (fun ρ hρ => ae_of_all _ fun z => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have h1 := mul_le_mul (hbd ρ hρ z).1 (hCq0 ρ hρ z) (norm_nonneg _) hM_nn
          linarith [show M * (Cq0 / (1 + (2 * Real.pi * z) ^ 2)) = (M * Cq0) * (1 / (1 + (2 * Real.pi * z) ^ 2)) by ring])
        (integrable_inv_one_add_two_pi_sq.const_mul (M * Cq0))
        (ae_of_all _ fun z => (Complex.continuous_ofReal.comp_continuousOn (hcont_ρ z).1).mul
          (continuous_iff_continuousAt.mpr fun ρ => (fourierInv_mul_derivs hm_cd hη_cd hK_pos hη_supp ρ z).1.continuousAt).continuousOn)
    have hQ_deriv : ∀ ρ ∈ Set.Ioo (0 : ℝ) R', HasDerivAt Q 0 ρ := by
      intro ρ hρ
      have hρ_cc : ρ ∈ Set.Icc (0 : ℝ) R' := ⟨hρ.1.le, hρ.2.le⟩
      have hQd : HasDerivAt Q (∫ z : ℝ, ((Uρ ρ z : ℂ) * L0 ρ z + (U ρ z : ℂ) * L1 ρ z)) ρ := by
        have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.Ioo 0 R') (isOpen_Ioo.mem_nhds hρ)
          (F := fun (r : ℝ) (z : ℝ) => (U r z : ℂ) * L0 r z)
          (F' := fun (r : ℝ) (z : ℝ) => (Uρ r z : ℂ) * L0 r z + (U r z : ℂ) * L1 r z)
          (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hρ) fun r hr =>
            ((Complex.continuous_ofReal.comp (hcont_z r ⟨hr.1.le, hr.2.le⟩).1).mul
              (continuous_iff_continuousAt.mpr fun z => (fourierInv_mul_derivs hm_cd hη_cd hK_pos hη_supp r z).2.continuousAt)).aestronglyMeasurable)
          ((integrable_inv_one_add_two_pi_sq.const_mul (M * Cq0)).mono'
            ((Complex.continuous_ofReal.comp (hcont_z ρ hρ_cc).1).mul
              (continuous_iff_continuousAt.mpr fun z => (fourierInv_mul_derivs hm_cd hη_cd hK_pos hη_supp ρ z).2.continuousAt)).aestronglyMeasurable
            (ae_of_all _ fun z => by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              have h1 := mul_le_mul (hbd ρ hρ_cc z).1 (hCq0 ρ hρ_cc z) (norm_nonneg _) hM_nn
              linarith [show M * (Cq0 / (1 + (2 * Real.pi * z) ^ 2)) = (M * Cq0) * (1 / (1 + (2 * Real.pi * z) ^ 2)) by ring]))
          ((((Complex.continuous_ofReal.comp (hcont_z ρ hρ_cc).2.1).mul
              (continuous_iff_continuousAt.mpr fun z => (fourierInv_mul_derivs hm_cd hη_cd hK_pos hη_supp ρ z).2.continuousAt)).add
            ((Complex.continuous_ofReal.comp (hcont_z ρ hρ_cc).1).mul
              (by
                have hf : L1 ρ = fun t => 𝓕⁻ (fun ξ : ℝ => ((deriv m (2 * Real.pi * ξ * ρ) : ℝ) : ℂ) * (((2 * Real.pi * ξ : ℝ) : ℂ) * η ξ)) t :=
                  funext (hL1_eq ρ)
                rw [hf]
                exact continuous_iff_continuousAt.mpr fun z =>
                  (fourierInv_mul_derivs (contDiff_infty_iff_deriv.mp hm_cd).2 hη_xi_cd hK_pos
                    (fun ξ hξ => by rw [hη_supp ξ hξ, mul_zero]) ρ z).2.continuousAt))).aestronglyMeasurable)
          (ae_of_all _ fun z r hr => by
            have hr_cc : r ∈ Set.Icc (0 : ℝ) R' := ⟨hr.1.le, hr.2.le⟩
            have hb := hbd r hr_cc z
            have h0 := hCq0 r hr_cc z
            have h1 : ‖L1 r z‖ ≤ Cq1 / (1 + (2 * Real.pi * z) ^ 2) := by rw [hL1_eq]; exact hCq1 r hr_cc z
            calc ‖(Uρ r z : ℂ) * L0 r z + (U r z : ℂ) * L1 r z‖
                ≤ |Uρ r z| * ‖L0 r z‖ + |U r z| * ‖L1 r z‖ := by
                  have h := norm_add_le ((Uρ r z : ℂ) * L0 r z) ((U r z : ℂ) * L1 r z)
                  simpa [norm_mul] using h
              _ ≤ M * (Cq0 / (1 + (2 * Real.pi * z) ^ 2)) + M * (Cq1 / (1 + (2 * Real.pi * z) ^ 2)) :=
                  add_le_add (mul_le_mul hb.2.1 h0 (norm_nonneg _) hM_nn) (mul_le_mul hb.1 h1 (norm_nonneg _) hM_nn)
              _ = (M * (Cq0 + Cq1)) * (1 / (1 + (2 * Real.pi * z) ^ 2)) := by ring)
          (integrable_inv_one_add_two_pi_sq.const_mul (M * (Cq0 + Cq1)))
          (ae_of_all _ fun z r hr => by
            have hr_cc : r ∈ Set.Icc (0 : ℝ) R' := ⟨hr.1.le, hr.2.le⟩
            exact ((hder_ρ z r hr_cc).1.ofReal_comp).mul
              (fourierInv_mul_derivs hm_cd hη_cd hK_pos hη_supp r z).1)
        exact hres.2
      -- Key identity: `Q'(ρ) = (1/ρ) * W_ζ(ρ) = 0` with `ζ(ξ) = η(ξ) / I₀(2π ξ ρ)²`!
      let ζ : ℝ → ℂ := fun ξ => ((besselI0 (2 * Real.pi * ξ * ρ) : ℂ) ^ 2)⁻¹ * η ξ
      have harg_cd : ContDiff ℝ ∞ (fun ξ : ℝ => 2 * Real.pi * ξ * ρ) :=
        (contDiff_const.mul contDiff_id).mul contDiff_const
      have hζ_cd : ContDiff ℝ ∞ ζ :=
        (((Complex.ofRealCLM.contDiff.comp (hI0_cd.comp harg_cd)).pow 2).inv
          fun ξ => by
            dsimp only [Function.comp_apply, Pi.pow_apply, Complex.ofRealCLM_apply]
            exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ne_of_gt (by linarith [besselI0_nonneg (2 * Real.pi * ξ * ρ)])))).mul hη_cd
      have hζ_cs : HasCompactSupport ζ := hη_cs.mul_left
      have hWζ := hW_zero ζ hζ_cd hζ_cs ρ hρ_cc
      have hρc_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.1.ne'
      have hint_Wζ : ∫ z : ℝ, ((Uρ ρ z : ℂ) * 𝓕⁻ (fun ξ => (besselI0 (2 * Real.pi * ξ * ρ) : ℂ) * ζ ξ) z -
          (U ρ z : ℂ) * 𝓕⁻ (fun ξ => ((2 * Real.pi * ξ * besselI1 (2 * Real.pi * ξ * ρ) : ℝ) : ℂ) * ζ ξ) z) = 0 :=
        (mul_eq_zero.mp hWζ).resolve_left hρc_ne
      have heq_int : (∫ z : ℝ, ((Uρ ρ z : ℂ) * L0 ρ z + (U ρ z : ℂ) * L1 ρ z)) = 0 := by
        rw [← hint_Wζ]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        dsimp only
        have hL0 : L0 ρ z = 𝓕⁻ (fun ξ => (besselI0 (2 * Real.pi * ξ * ρ) : ℂ) * ζ ξ) z := by
          dsimp only [L0, m, ζ]
          have hf : (fun ξ : ℝ => (((besselI0 (2 * Real.pi * ξ * ρ))⁻¹ : ℝ) : ℂ) * η ξ) =
              fun ξ : ℝ => (besselI0 (2 * Real.pi * ξ * ρ) : ℂ) * (((besselI0 (2 * Real.pi * ξ * ρ) : ℂ) ^ 2)⁻¹ * η ξ) := by
            ext ξ
            have hpos : (besselI0 (2 * Real.pi * ξ * ρ) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (ne_of_gt (by linarith [besselI0_nonneg (2 * Real.pi * ξ * ρ)]))
            push_cast; field_simp [hpos]
          rw [hf]
        have hL1 : L1 ρ z = -𝓕⁻ (fun ξ => ((2 * Real.pi * ξ * besselI1 (2 * Real.pi * ξ * ρ) : ℝ) : ℂ) * ζ ξ) z := by
          dsimp only [L1]
          rw [Real.fourierInv_eq', Real.fourierInv_eq', ← integral_neg]
          refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
          simp only [hm_d, ζ, smul_eq_mul]
          have hpos : (besselI0 (2 * Real.pi * ξ * ρ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (ne_of_gt (by linarith [besselI0_nonneg (2 * Real.pi * ξ * ρ)]))
          push_cast; field_simp [hpos]
        rw [hL0, hL1]; ring
      rwa [heq_int] at hQd
    intro ρ hρ
    have hconst : Q ρ = Q 0 := by
      have hreal : ∀ (g : ℝ → ℝ), ContinuousOn g (Set.Icc 0 R') →
          (∀ r ∈ Set.Ioo (0 : ℝ) R', HasDerivAt g 0 r) → g ρ = g 0 := fun g hgc hgd => by
        have h1 := monotoneOn_of_deriv_nonneg (convex_Icc 0 R') hgc
          (fun r hr => (hgd r (by rwa [interior_Icc] at hr)).differentiableAt.differentiableWithinAt)
          (fun r hr => by rw [(hgd r (by rwa [interior_Icc] at hr)).deriv])
        have h2 := antitoneOn_of_deriv_nonpos (convex_Icc 0 R') hgc
          (fun r hr => (hgd r (by rwa [interior_Icc] at hr)).differentiableAt.differentiableWithinAt)
          (fun r hr => by rw [(hgd r (by rwa [interior_Icc] at hr)).deriv])
        exact le_antisymm (h2 ⟨le_refl 0, hR'.le⟩ hρ hρ.1) (h1 ⟨le_refl 0, hR'.le⟩ hρ hρ.1)
      apply Complex.ext
      · exact hreal (fun r => (Q r).re) (Complex.continuous_re.comp_continuousOn hQ_cont)
          (fun r hr => (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (hQ_deriv r hr)).congr_deriv (map_zero _))
      · exact hreal (fun r => (Q r).im) (Complex.continuous_im.comp_continuousOn hQ_cont)
          (fun r hr => (Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (hQ_deriv r hr)).congr_deriv (map_zero _))
    have hQ0 : Q 0 = ∫ z : ℝ, (U 0 z : ℂ) * 𝓕⁻ η z := by
      dsimp only [Q, L0, m]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      have h0 : (fun ξ : ℝ => (((besselI0 (2 * Real.pi * ξ * 0))⁻¹ : ℝ) : ℂ) * η ξ) = η := by
        ext ξ; simp [besselI0_zero]
      rw [h0]
    have hQρ : Q ρ = ∫ z : ℝ, (U ρ z : ℂ) * 𝓕⁻ (fun ξ => ((besselI0 (2 * Real.pi * ξ * ρ))⁻¹ : ℂ) * η ξ) z := by
      dsimp only [Q, L0, m]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      have hf : (fun ξ : ℝ => (((besselI0 (2 * Real.pi * ξ * ρ))⁻¹ : ℝ) : ℂ) * η ξ) =
          fun ξ : ℝ => ((besselI0 (2 * Real.pi * ξ * ρ))⁻¹ : ℂ) * η ξ := by
        ext ξ; simp
      rw [hf]
    rw [← hQρ, ← hQ0]; exact hconst
  -- Step C: Convert `Q_η(ρ) = Q_η(0)` to `L²` inner product via `Lp.inner_fourier_eq` and conclude by density!
  intro ρ hρ
  have hI0_le1 : ∀ ξ : ℝ, ‖((besselI0 (2 * Real.pi * ξ * ρ))⁻¹ : ℂ)‖ ≤ 1 := fun ξ => by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith [besselI0_nonneg (2 * Real.pi * ξ * ρ)])]
    exact inv_le_one_of_one_le₀ (besselI0_nonneg _)
  have harg_cd : ContDiff ℝ ∞ (fun ξ : ℝ => 2 * Real.pi * ξ * ρ) :=
    (contDiff_const.mul contDiff_id).mul contDiff_const
  have hI0c_inv_cd : ContDiff ℝ ∞ (fun ξ : ℝ => ((besselI0 (2 * Real.pi * ξ * ρ) : ℂ))⁻¹) :=
    (Complex.ofRealCLM.contDiff.comp (hI0_cd.comp harg_cd)).inv
      fun ξ => by
        dsimp only [Function.comp_apply, Complex.ofRealCLM_apply]
        exact Complex.ofReal_ne_zero.mpr (ne_of_gt (by linarith [besselI0_nonneg (2 * Real.pi * ξ * ρ)]))
  let Uhat : ∀ ρ ∈ Set.Icc (0 : ℝ) R', Lp ℂ 2 (volume : Measure ℝ) := fun ρ hρ => 𝓕 (U_L2 ρ hρ)
  have hquot_L2 : MemLp (fun ξ : ℝ => ((besselI0 (2 * Real.pi * ξ * ρ))⁻¹ : ℂ) * (Uhat ρ hρ : ℝ → ℂ) ξ) 2 volume := by
    have hF_L2 : MemLp (Uhat ρ hρ : ℝ → ℂ) 2 volume := Lp.memLp (Uhat ρ hρ)
    refine hF_L2.mono (hI0c_inv_cd.continuous.aestronglyMeasurable.mul hF_L2.aestronglyMeasurable)
      (ae_of_all _ fun ξ => ?_)
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hI0_le1 ξ) (norm_nonneg _)).trans (by rw [one_mul])
  let diff : Lp ℂ 2 (volume : Measure ℝ) :=
    hquot_L2.toLp (fun ξ => ((besselI0 (2 * Real.pi * ξ * ρ))⁻¹ : ℂ) * (Uhat ρ hρ : ℝ → ℂ) ξ) -
      Uhat 0 ⟨le_refl 0, hR'.le⟩
  have hS_inv : ∀ ψ : 𝓢(ℝ, ℂ), 𝓕 (𝓕⁻ ψ) = ψ := fun ψ => by
    ext ξ
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe]
    have hint1 : Integrable (ψ : ℝ → ℂ) volume := ψ.integrable
    have hint2 : Integrable (𝓕 (ψ : ℝ → ℂ)) volume := by
      rw [← SchwartzMap.fourier_coe]; exact (𝓕 ψ).integrable
    exact congr_fun (ψ.continuous.fourier_fourierInv_eq hint1 hint2) ξ
  have hdiff_zero : diff = 0 := by
    apply lp_eq_zero_of_ortho_compactSupport
    intro η hη_cs
    let ψ_ρ : 𝓢(ℝ, ℂ) := (hη_cs.mul_left (f := fun ξ : ℝ => ((besselI0 (2 * Real.pi * ξ * ρ))⁻¹ : ℂ))).toSchwartzMap
      (hI0c_inv_cd.mul η.smooth')
    have hψ_fun : (ψ_ρ : ℝ → ℂ) = fun ξ : ℝ => ((besselI0 (2 * Real.pi * ξ * ρ))⁻¹ : ℂ) * η ξ := rfl
    have hL : inner ℂ (hquot_L2.toLp _) (η.toLp 2 volume) =
        ∫ z : ℝ, (U ρ z : ℂ) * 𝓕⁻ (fun ξ => ((besselI0 (2 * Real.pi * ξ * ρ))⁻¹ : ℂ) * η ξ) z := by
      have h1 : inner ℂ (hquot_L2.toLp _) (η.toLp 2 volume) = inner ℂ (Uhat ρ hρ) (ψ_ρ.toLp 2 volume) := by
        rw [L2.inner_def, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hquot_L2.coeFn_toLp, η.coeFn_toLp (p := 2) (by norm_num) volume,
          ψ_ρ.coeFn_toLp (p := 2) (by norm_num) volume] with ξ h1 h2 h3
        rw [h1, h2, h3, hψ_fun]
        dsimp only
        simp only [RCLike.inner_apply, map_mul, map_inv₀, Complex.conj_ofReal]
        ring
      rw [h1]
      dsimp only [Uhat]
      rw [← hS_inv ψ_ρ, ← SchwartzMap.toLp_fourier_eq (𝓕⁻ ψ_ρ), Lp.inner_fourier_eq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hU_coe ρ hρ, (𝓕⁻ ψ_ρ).coeFn_toLp (p := 2) (by norm_num) volume] with z hz1 hz2
      rw [hz1, hz2, SchwartzMap.fourierInv_coe, hψ_fun]
      simp only [RCLike.inner_apply, Complex.conj_ofReal]
      ring
    have hR : inner ℂ (Uhat 0 ⟨le_refl 0, hR'.le⟩) (η.toLp 2 volume) =
        ∫ z : ℝ, (U 0 z : ℂ) * 𝓕⁻ (η : ℝ → ℂ) z := by
      dsimp only [Uhat]
      conv_lhs => rw [← hS_inv η]
      rw [← SchwartzMap.toLp_fourier_eq (𝓕⁻ η), Lp.inner_fourier_eq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hU_coe 0 ⟨le_refl 0, hR'.le⟩, (𝓕⁻ η).coeFn_toLp (p := 2) (by norm_num) volume] with z hz1 hz2
      rw [hz1, hz2, SchwartzMap.fourierInv_coe, RCLike.inner_apply, Complex.conj_ofReal]
      ring
    dsimp only [diff]
    rw [inner_sub_left, hL, hR, hQ_const η η.smooth' hη_cs ρ hρ, sub_self]
  have hae : (hquot_L2.toLp (fun ξ => ((besselI0 (2 * Real.pi * ξ * ρ))⁻¹ : ℂ) * (Uhat ρ hρ : ℝ → ℂ) ξ) : ℝ → ℂ) =ᵐ[volume]
      (Uhat 0 ⟨le_refl 0, hR'.le⟩ : ℝ → ℂ) := by
    have hsub : hquot_L2.toLp (fun ξ => ((besselI0 (2 * Real.pi * ξ * ρ))⁻¹ : ℂ) * (Uhat ρ hρ : ℝ → ℂ) ξ) =
        Uhat 0 ⟨le_refl 0, hR'.le⟩ := sub_eq_zero.mp hdiff_zero
    rw [hsub]
  filter_upwards [hquot_L2.coeFn_toLp, hae] with ξ h1 h2
  have hpos : (besselI0 (2 * Real.pi * ξ * ρ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith [besselI0_nonneg (2 * Real.pi * ξ * ρ)])
  have heq : ((besselI0 (2 * Real.pi * ξ * ρ))⁻¹ : ℂ) * (Uhat ρ hρ : ℝ → ℂ) ξ =
      (Uhat 0 ⟨le_refl 0, hR'.le⟩ : ℝ → ℂ) ξ := h1.symm.trans h2
  change (Uhat ρ hρ : ℝ → ℂ) ξ = (besselI0 (2 * Real.pi * ξ * ρ) : ℂ) * (Uhat 0 ⟨le_refl 0, hR'.le⟩ : ℝ → ℂ) ξ
  calc (Uhat ρ hρ : ℝ → ℂ) ξ
      = (besselI0 (2 * Real.pi * ξ * ρ) : ℂ) * (((besselI0 (2 * Real.pi * ξ * ρ))⁻¹ : ℂ) * (Uhat ρ hρ : ℝ → ℂ) ξ) := by
          field_simp [hpos]
    _ = (besselI0 (2 * Real.pi * ξ * ρ) : ℂ) * (Uhat 0 ⟨le_refl 0, hR'.le⟩ : ℝ → ℂ) ξ := by rw [heq]

/-! ## Section 6: Plancherel + Tonelli + Lommel + Inversion → Unconditional Theorem 1(b) (Eqs. 3.4 & 3.6) -/

/-- **Unconditional 3D Harmonic Cylindrical Bessel Central-Field Inequality (Theorem 1(b), Eq. 3.4):**
For any `R_in > 0` and any `u ∈ C²(cylBore R_in) ∩ L²(cylBore R_in)` satisfying `lap3 u = 0` on
`cylBore R_in`:
`cCyl * R_in * u 0 ^ 2 ≤ ∫ x in cylBore R_in, u x ^ 2 / (π R_in²)`.
Zero external Fourier–Bessel hypotheses! -/
theorem thm_1b_harmonic_bessel_inequality {R_in : ℝ} (hRin : 0 < R_in) {u : E3 → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u (cylBore R_in))
    (hu_harm : ∀ x ∈ cylBore R_in, lap3 u x = 0)
    (hu_L2 : MemLp u 2 (volume.restrict (cylBore R_in))) :
    cCyl * R_in * u 0 ^ 2 ≤ ∫ x in cylBore R_in, u x ^ 2 / (Real.pi * R_in ^ 2) := by
  -- Step 1: Prove the inequality for every `R' ∈ (0, R_in)`!
  have hsub_R' : ∀ R' : ℝ, 0 < R' → R' < R_in →
      cCyl * R' * u 0 ^ 2 ≤ (R_in / R') ^ 2 * ∫ x in cylBore R_in, u x ^ 2 / (Real.pi * R_in ^ 2) := by
    intro R' hR' hRlt
    obtain ⟨_, _, _, _, _, _, _, _, _, hcont_z, _, _, _, hcyl_cs⟩ :=
      azimAvg_pde_and_bounds hR' hRlt hu_cd hu_harm hu_L2
    obtain ⟨U_L2, hU_coe, hfac⟩ := azimAvg_fourier_bessel_factorization hR' hRlt hu_cd hu_harm hu_L2
    let f0 : ℝ → ℂ := ((𝓕 (U_L2 0 ⟨le_refl 0, hR'.le⟩) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ)
    have hf0_L2 : MemLp f0 2 volume := Lp.memLp (𝓕 (U_L2 0 ⟨le_refl 0, hR'.le⟩) : Lp ℂ 2 (volume : Measure ℝ))
    -- Plancherel for each `ρ ∈ [0, R']`: `∫ U(ρ, z)² dz = ∫ I₀(2π ξ ρ)² ‖f0 ξ‖² dξ`!
    have hplanch : ∀ (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) R'),
        ∫ z : ℝ, azimAvg u ρ z ^ 2 = ∫ ξ : ℝ, besselI0 (2 * Real.pi * ξ * ρ) ^ 2 * ‖f0 ξ‖ ^ 2 := by
      intro ρ hρ
      have hn : ‖U_L2 ρ hρ‖ ^ 2 = ‖𝓕 (U_L2 ρ hρ)‖ ^ 2 := by rw [Lp.norm_fourier_eq]
      have hL : ‖U_L2 ρ hρ‖ ^ 2 = ∫ z : ℝ, azimAvg u ρ z ^ 2 := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def]
        have heq : (fun z : ℝ => inner ℂ ((U_L2 ρ hρ : ℝ → ℂ) z) ((U_L2 ρ hρ : ℝ → ℂ) z)) =ᵐ[volume]
            fun z => ((azimAvg u ρ z ^ 2 : ℝ) : ℂ) := by
          filter_upwards [hU_coe ρ hρ] with z hz
          rw [hz, RCLike.inner_apply, Complex.conj_ofReal]
          push_cast; ring
        have hintU : Integrable (fun z : ℝ => azimAvg u ρ z ^ 2) volume := by
          have h1 := (Lp.memLp (U_L2 ρ hρ)).norm.integrable_sq
          refine h1.congr ?_
          filter_upwards [hU_coe ρ hρ] with z hz
          rw [hz, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have hof := Complex.ofRealCLM.integral_comp_comm hintU
        change ∫ z : ℝ, ((azimAvg u ρ z ^ 2 : ℝ) : ℂ) = ((∫ z : ℝ, azimAvg u ρ z ^ 2 : ℝ) : ℂ) at hof
        rw [integral_congr_ae heq, hof]; simp
      have hR : ‖(𝓕 (U_L2 ρ hρ) : Lp ℂ 2 (volume : Measure ℝ))‖ ^ 2 = ∫ ξ : ℝ, besselI0 (2 * Real.pi * ξ * ρ) ^ 2 * ‖f0 ξ‖ ^ 2 := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def]
        have heq : (fun ξ : ℝ => inner ℂ (((𝓕 (U_L2 ρ hρ) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ)
            (((𝓕 (U_L2 ρ hρ) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ)) =ᵐ[volume]
            fun ξ => ((besselI0 (2 * Real.pi * ξ * ρ) ^ 2 * ‖f0 ξ‖ ^ 2 : ℝ) : ℂ) := by
          filter_upwards [hfac ρ hρ] with ξ hξ
          dsimp only [f0]
          rw [hξ, inner_self_eq_norm_sq_to_K, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by linarith [besselI0_nonneg (2 * Real.pi * ξ * ρ)]),
            RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, mul_pow]
        have hintF : Integrable (fun ξ : ℝ => besselI0 (2 * Real.pi * ξ * ρ) ^ 2 * ‖f0 ξ‖ ^ 2) volume := by
          have h1 := (Lp.memLp (𝓕 (U_L2 ρ hρ) : Lp ℂ 2 (volume : Measure ℝ))).norm.integrable_sq
          refine h1.congr ?_
          filter_upwards [hfac ρ hρ] with ξ hξ
          rw [hξ, norm_mul, mul_pow, Complex.norm_real,
            Real.norm_of_nonneg (by linarith [besselI0_nonneg (2 * Real.pi * ξ * ρ)])]
        have hof := Complex.ofRealCLM.integral_comp_comm hintF
        change ∫ ξ : ℝ, ((besselI0 (2 * Real.pi * ξ * ρ) ^ 2 * ‖f0 ξ‖ ^ 2 : ℝ) : ℂ) =
          ((∫ ξ : ℝ, besselI0 (2 * Real.pi * ξ * ρ) ^ 2 * ‖f0 ξ‖ ^ 2 : ℝ) : ℂ) at hof
        rw [integral_congr_ae heq, hof]; simp
      linarith
    -- Tonelli + `lommel_integral`: `∫ ξ, ‖f0 ξ‖² * besselW (2π |ξ| R') ≤ (1/(π R'²)) ∫_{cylBore R'} u²`!
    have hlom_ρ : ∀ ξ : ℝ, ∫ ρ in Set.Ioo (0 : ℝ) R', ρ * besselI0 (2 * Real.pi * ξ * ρ) ^ 2 =
        (R' ^ 2 / 2) * besselW (2 * Real.pi * |ξ| * R') := fun ξ => by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR'.le]
      by_cases hξ : ξ = 0
      · subst hξ
        simp [besselI0_zero, besselW, besselI1_zero, integral_id]
      · have hpos : 0 < 2 * Real.pi * |ξ| := by positivity
        have heven : ∀ ρ : ℝ, besselI0 (2 * Real.pi * ξ * ρ) ^ 2 = besselI0 ((2 * Real.pi * |ξ|) * ρ) ^ 2 := fun ρ => by
          rcases le_or_gt 0 ξ with hge | hlt
          · rw [abs_of_nonneg hge]
          · rw [abs_of_neg hlt, show 2 * Real.pi * (-ξ) * ρ = -(2 * Real.pi * ξ * ρ) by ring, besselI0_even]
        simp_rw [heven]
        have hsub := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := R')
          (f := fun t : ℝ => t * besselI0 t ^ 2) (c := 2 * Real.pi * |ξ|) hpos.ne'
        rw [mul_zero, lommel_integral] at hsub
        have hpull : ∫ ρ in (0 : ℝ)..R', ρ * besselI0 (2 * Real.pi * |ξ| * ρ) ^ 2 =
            (2 * Real.pi * |ξ|)⁻¹ * ∫ ρ in (0 : ℝ)..R', (2 * Real.pi * |ξ| * ρ) * besselI0 (2 * Real.pi * |ξ| * ρ) ^ 2 := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun ρ _ => by field_simp [hpos.ne']
        rw [hpull, hsub, smul_eq_mul]
        field_simp [hpos.ne']
    -- Apply Tonelli (`lintegral_prod`) to `F(ρ, ξ) = ρ * I₀(2π ξ ρ)² * ‖f0 ξ‖² ≥ 0`!
    have hW_int : Integrable (fun ξ : ℝ => ‖f0 ξ‖ ^ 2 * besselW (2 * Real.pi * |ξ| * R')) volume ∧
        ∫ ξ : ℝ, ‖f0 ξ‖ ^ 2 * besselW (2 * Real.pi * |ξ| * R') ≤
          (1 / (Real.pi * R' ^ 2)) * ∫ x in cylBore R', u x ^ 2 := by
      let G : ℝ × ℝ → ℝ := fun p =>
        (Set.Ioo (0 : ℝ) R').indicator (fun ρ => ρ * besselI0 (2 * Real.pi * p.2 * ρ) ^ 2 * ‖f0 p.2‖ ^ 2) p.1
      have hG_nn : ∀ p : ℝ × ℝ, 0 ≤ G p := fun ⟨ρ, ξ⟩ => by
        dsimp only [G]; by_cases h : ρ ∈ Set.Ioo (0 : ℝ) R'
        · rw [Set.indicator_of_mem h]; exact mul_nonneg (mul_nonneg h.1.le (sq_nonneg _)) (sq_nonneg _)
        · rw [Set.indicator_of_notMem h]
      have hG_meas : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (G p)) (volume.prod volume) := by
        have h1 : G = fun p : ℝ × ℝ =>
            ((Set.Ioo (0 : ℝ) R' ×ˢ Set.univ).indicator
              (fun q : ℝ × ℝ => q.1 * besselI0 (2 * Real.pi * q.2 * q.1) ^ 2) p) * ‖f0 p.2‖ ^ 2 := by
          ext ⟨ρ, ξ⟩; dsimp only [G]
          by_cases h : ρ ∈ Set.Ioo (0 : ℝ) R'
          · rw [Set.indicator_of_mem h, Set.indicator_of_mem (Set.mk_mem_prod h (Set.mem_univ ξ))]
          · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun hm : (ρ, ξ) ∈ Set.Ioo (0 : ℝ) R' ×ˢ Set.univ => h hm.1), zero_mul]
        rw [h1]
        have hm1 : Measurable (fun p : ℝ × ℝ => (Set.Ioo (0 : ℝ) R' ×ˢ Set.univ).indicator
            (fun q : ℝ × ℝ => q.1 * besselI0 (2 * Real.pi * q.2 * q.1) ^ 2) p) :=
          (continuous_fst.mul ((contDiff_besselI0.continuous.comp
            ((continuous_const.mul continuous_snd).mul continuous_fst)).pow 2)).measurable.indicator
            (measurableSet_Ioo.prod MeasurableSet.univ)
        have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ => ‖f0 p.2‖ ^ 2) (volume.prod volume) :=
          (hf0_L2.aestronglyMeasurable.norm.pow 2).comp_snd
        exact (hm1.aestronglyMeasurable.mul hm2).aemeasurable.ennreal_ofReal
      have hton := lintegral_prod (fun p => ENNReal.ofReal (G p)) hG_meas
      have hton_symm := lintegral_prod_symm (fun p => ENNReal.ofReal (G p)) hG_meas
      -- LHS (`∫ ρ ∫ ξ`) is bounded by `ENNReal.ofReal ((1/(2π)) ∫_{cylBore R'} u²)`!
      have hLHS_le : ∫⁻ ρ : ℝ, ∫⁻ ξ : ℝ, ENNReal.ofReal (G (ρ, ξ)) ≤
          ENNReal.ofReal ((1 / (2 * Real.pi)) * ∫ x in cylBore R', u x ^ 2) := by
        have hinner : ∀ ρ : ℝ, ∫⁻ ξ : ℝ, ENNReal.ofReal (G (ρ, ξ)) =
            ENNReal.ofReal ((Set.Ioo (0 : ℝ) R').indicator (fun r => r * ∫ z : ℝ, azimAvg u r z ^ 2) ρ) := fun ρ => by
          by_cases hρ : ρ ∈ Set.Ioo (0 : ℝ) R'
          · rw [Set.indicator_of_mem hρ]
            have hcongr : ∀ ξ : ℝ, G (ρ, ξ) = ρ * (besselI0 (2 * Real.pi * ξ * ρ) ^ 2 * ‖f0 ξ‖ ^ 2) := fun ξ => by
              dsimp only [G]; rw [Set.indicator_of_mem hρ]; ring
            simp_rw [hcongr]
            have hint_ξ : Integrable (fun ξ : ℝ => besselI0 (2 * Real.pi * ξ * ρ) ^ 2 * ‖f0 ξ‖ ^ 2) volume := by
              have h1 := (Lp.memLp (𝓕 (U_L2 ρ ⟨hρ.1.le, hρ.2.le⟩) : Lp ℂ 2 (volume : Measure ℝ))).norm.integrable_sq
              refine h1.congr ?_
              filter_upwards [hfac ρ ⟨hρ.1.le, hρ.2.le⟩] with ξ hξ
              rw [hξ, norm_mul, mul_pow, Complex.norm_real,
                Real.norm_of_nonneg (by linarith [besselI0_nonneg (2 * Real.pi * ξ * ρ)])]
            rw [← ofReal_integral_eq_lintegral_ofReal (hint_ξ.const_mul ρ)
              (ae_of_all _ fun ξ => mul_nonneg hρ.1.le (mul_nonneg (sq_nonneg _) (sq_nonneg _))),
              integral_const_mul, ← hplanch ρ ⟨hρ.1.le, hρ.2.le⟩]
          · rw [Set.indicator_of_notMem hρ]
            have h0 : ∀ ξ : ℝ, G (ρ, ξ) = 0 := fun ξ => Set.indicator_of_notMem hρ _
            simp_rw [h0, ENNReal.ofReal_zero, lintegral_zero]
        simp_rw [hinner]
        have hint_ρ : Integrable ((Set.Ioo (0 : ℝ) R').indicator (fun r => r * ∫ z : ℝ, azimAvg u r z ^ 2)) volume := by
          rw [integrable_indicator_iff measurableSet_Ioo]
          have hmono_cc : MonotoneOn (fun r : ℝ => ∫ z : ℝ, azimAvg u r z ^ 2) (Set.Icc (0 : ℝ) R') := by
            intro r1 hr1 r2 hr2 hle
            dsimp only
            rw [hplanch r1 hr1, hplanch r2 hr2]
            have hint1 : Integrable (fun ξ : ℝ => besselI0 (2 * Real.pi * ξ * r1) ^ 2 * ‖f0 ξ‖ ^ 2) volume := by
              refine ((Lp.memLp (𝓕 (U_L2 r1 hr1) : Lp ℂ 2 (volume : Measure ℝ))).norm.integrable_sq).congr ?_
              filter_upwards [hfac r1 hr1] with ξ hξ
              rw [hξ, norm_mul, mul_pow, Complex.norm_real,
                Real.norm_of_nonneg (by linarith [besselI0_nonneg (2 * Real.pi * ξ * r1)])]
            have hint2 : Integrable (fun ξ : ℝ => besselI0 (2 * Real.pi * ξ * r2) ^ 2 * ‖f0 ξ‖ ^ 2) volume := by
              refine ((Lp.memLp (𝓕 (U_L2 r2 hr2) : Lp ℂ 2 (volume : Measure ℝ))).norm.integrable_sq).congr ?_
              filter_upwards [hfac r2 hr2] with ξ hξ
              rw [hξ, norm_mul, mul_pow, Complex.norm_real,
                Real.norm_of_nonneg (by linarith [besselI0_nonneg (2 * Real.pi * ξ * r2)])]
            refine integral_mono hint1 hint2 fun ξ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have hmono0 : MonotoneOn besselI0 (Set.Ici (0 : ℝ)) :=
              monotoneOn_of_deriv_nonneg (convex_Ici 0) contDiff_besselI0.continuous.continuousOn
                (fun t _ => (hasDerivAt_besselI0 t).differentiableAt.differentiableWithinAt)
                (fun t ht => by
                  rw [(hasDerivAt_besselI0 t).deriv]
                  have ht0 : 0 ≤ t := interior_subset ht
                  linarith [besselI1_ge_half ht0])
            have he1 : besselI0 (2 * Real.pi * ξ * r1) = besselI0 (2 * Real.pi * |ξ| * r1) := by
              rcases le_or_gt 0 ξ with h | h
              · rw [abs_of_nonneg h]
              · rw [abs_of_neg h, show 2 * Real.pi * (-ξ) * r1 = -(2 * Real.pi * ξ * r1) by ring, besselI0_even]
            have he2 : besselI0 (2 * Real.pi * ξ * r2) = besselI0 (2 * Real.pi * |ξ| * r2) := by
              rcases le_or_gt 0 ξ with h | h
              · rw [abs_of_nonneg h]
              · rw [abs_of_neg h, show 2 * Real.pi * (-ξ) * r2 = -(2 * Real.pi * ξ * r2) by ring, besselI0_even]
            rw [he1, he2]
            have ha1 : 0 ≤ 2 * Real.pi * |ξ| * r1 := mul_nonneg (by positivity) hr1.1
            have ha2 : 0 ≤ 2 * Real.pi * |ξ| * r2 := mul_nonneg (by positivity) hr2.1
            exact pow_le_pow_left₀ (by linarith [besselI0_nonneg (2 * Real.pi * |ξ| * r1)])
              (hmono0 ha1 ha2 (mul_le_mul_of_nonneg_left hle (by positivity))) 2
          have hmeas_ρ : AEStronglyMeasurable (fun r : ℝ => r * ∫ z : ℝ, azimAvg u r z ^ 2)
              (volume.restrict (Set.Ioo (0 : ℝ) R')) := by
            let g : ℝ → ℝ := fun r =>
              if r ≤ 0 then ∫ z : ℝ, azimAvg u 0 z ^ 2
              else if r < R' then ∫ z : ℝ, azimAvg u r z ^ 2
              else ∫ z : ℝ, azimAvg u R' z ^ 2
            have hg_mono : Monotone g := by
              intro x y hxy
              dsimp only [g]
              by_cases hx0 : x ≤ 0 <;> by_cases hy0 : y ≤ 0
              · simp [hx0, hy0]
              · by_cases hyR : y < R'
                · simp only [hx0, ↓reduceIte, hy0, hyR]
                  exact hmono_cc ⟨le_refl 0, hR'.le⟩ ⟨by linarith, by linarith⟩ (by linarith)
                · simp only [hx0, ↓reduceIte, hy0, hyR]
                  exact hmono_cc ⟨le_refl 0, hR'.le⟩ ⟨hR'.le, le_refl R'⟩ hR'.le
              · linarith
              · by_cases hxR : x < R' <;> by_cases hyR : y < R'
                · simp only [hx0, ↓reduceIte, hy0, hxR, hyR]
                  exact hmono_cc ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hxy
                · simp only [hx0, ↓reduceIte, hy0, hxR, hyR]
                  exact hmono_cc ⟨by linarith, by linarith⟩ ⟨hR'.le, le_refl R'⟩ (by linarith)
                · linarith
                · simp [hx0, hy0, hxR, hyR]
            have hge : (fun r : ℝ => ∫ z : ℝ, azimAvg u r z ^ 2) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) R')] g := by
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
              dsimp only [g]
              rw [if_neg (not_le.mpr hr.1), if_pos hr.2]
            exact continuous_id.aestronglyMeasurable.mul (hg_mono.measurable.aestronglyMeasurable.congr hge.symm)
          have hfin_Ioo : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) R')) :=
            ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
          refine (integrable_const (R' * ∫ z : ℝ, azimAvg u R' z ^ 2)).mono' hmeas_ρ ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          rw [Real.norm_of_nonneg (mul_nonneg hr.1.le (integral_nonneg fun z => sq_nonneg _))]
          exact mul_le_mul hr.2.le (hmono_cc ⟨hr.1.le, hr.2.le⟩ ⟨hR'.le, le_refl R'⟩ hr.2.le)
            (integral_nonneg fun z => sq_nonneg _) hR'.le
        rw [← ofReal_integral_eq_lintegral_ofReal hint_ρ (ae_of_all _ fun r => by
          by_cases h : r ∈ Set.Ioo (0 : ℝ) R'
          · rw [Set.indicator_of_mem h]; exact mul_nonneg h.1.le (integral_nonneg fun z => sq_nonneg _)
          · simp [Set.indicator_of_notMem h]),
          integral_indicator measurableSet_Ioo]
        exact ENNReal.ofReal_le_ofReal hcyl_cs
      -- RHS (`∫ ξ ∫ ρ`) equals `ENNReal.ofReal (R'² / 2) * ∫⁻ ξ, ENNReal.ofReal (‖f0 ξ‖² * W(2π |ξ| R'))`!
      have hRHS_eq : ∫⁻ ξ : ℝ, ∫⁻ ρ : ℝ, ENNReal.ofReal (G (ρ, ξ)) =
          ∫⁻ ξ : ℝ, ENNReal.ofReal ((R' ^ 2 / 2) * (‖f0 ξ‖ ^ 2 * besselW (2 * Real.pi * |ξ| * R'))) := by
        refine lintegral_congr fun ξ => ?_
        have hint_r : Integrable ((Set.Ioo (0 : ℝ) R').indicator
            (fun ρ => ρ * besselI0 (2 * Real.pi * ξ * ρ) ^ 2 * ‖f0 ξ‖ ^ 2)) volume := by
          rw [integrable_indicator_iff measurableSet_Ioo]
          exact ((continuous_id.mul ((contDiff_besselI0.continuous.comp
            (continuous_const.mul continuous_id)).pow 2)).mul continuous_const).continuousOn.integrableOn_Icc.mono_set
            Set.Ioo_subset_Icc_self
        rw [← ofReal_integral_eq_lintegral_ofReal hint_r (ae_of_all _ fun ρ => hG_nn (ρ, ξ)),
          integral_indicator measurableSet_Ioo, integral_mul_const, hlom_ρ ξ]
        congr 1; ring
      have hlint_le : ∫⁻ ξ : ℝ, ENNReal.ofReal ((R' ^ 2 / 2) * (‖f0 ξ‖ ^ 2 * besselW (2 * Real.pi * |ξ| * R'))) ≤
          ENNReal.ofReal ((1 / (2 * Real.pi)) * ∫ x in cylBore R', u x ^ 2) := by
        rw [← hRHS_eq, ← hton_symm, hton]; exact hLHS_le
      have hW_meas : AEStronglyMeasurable (fun ξ : ℝ => ‖f0 ξ‖ ^ 2 * besselW (2 * Real.pi * |ξ| * R')) volume := by
        have hW_cont : Continuous besselW := (contDiff_besselI0.continuous.pow 2).sub (contDiff_besselI1.continuous.pow 2)
        exact (hf0_L2.aestronglyMeasurable.norm.pow 2).mul
          (hW_cont.comp ((continuous_const.mul continuous_abs).mul continuous_const)).aestronglyMeasurable
      have hW_nn : ∀ ξ : ℝ, 0 ≤ ‖f0 ξ‖ ^ 2 * besselW (2 * Real.pi * |ξ| * R') := fun ξ => by
        have harg : 0 ≤ 2 * Real.pi * |ξ| * R' := by positivity
        exact mul_nonneg (sq_nonneg _) (by linarith [besselW_ge_one_add_sq_div_four harg, sq_nonneg (2 * Real.pi * |ξ| * R')])
      have hscaled_int : Integrable (fun ξ : ℝ => (R' ^ 2 / 2) * (‖f0 ξ‖ ^ 2 * besselW (2 * Real.pi * |ξ| * R'))) volume := by
        refine ⟨hW_meas.const_mul _, ?_⟩
        rw [HasFiniteIntegral]
        have heq : ∀ ξ : ℝ, ‖(R' ^ 2 / 2) * (‖f0 ξ‖ ^ 2 * besselW (2 * Real.pi * |ξ| * R'))‖ₑ =
            ENNReal.ofReal ((R' ^ 2 / 2) * (‖f0 ξ‖ ^ 2 * besselW (2 * Real.pi * |ξ| * R'))) := fun ξ =>
          Real.eNorm_eq_ofReal (mul_nonneg (by positivity) (hW_nn ξ))
        simp_rw [heq]
        exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
      have hW_int' : Integrable (fun ξ : ℝ => ‖f0 ξ‖ ^ 2 * besselW (2 * Real.pi * |ξ| * R')) volume := by
        have h := hscaled_int.const_mul (2 / R' ^ 2)
        refine h.congr (ae_of_all _ fun ξ => by field_simp [hR'.ne'])
      refine ⟨hW_int', ?_⟩
      rw [← ofReal_integral_eq_lintegral_ofReal hscaled_int (ae_of_all _ fun ξ => mul_nonneg (by positivity) (hW_nn ξ)),
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg _)),
        integral_const_mul] at hlint_le
      have hmul := mul_le_mul_of_nonneg_left hlint_le (by positivity : (0 : ℝ) ≤ 2 / R' ^ 2)
      have hL : (2 / R' ^ 2) * ((R' ^ 2 / 2) * ∫ ξ : ℝ, ‖f0 ξ‖ ^ 2 * besselW (2 * Real.pi * |ξ| * R')) =
          ∫ ξ : ℝ, ‖f0 ξ‖ ^ 2 * besselW (2 * Real.pi * |ξ| * R') := by field_simp [hR'.ne']
      have hR : (2 / R' ^ 2) * ((1 / (2 * Real.pi)) * ∫ x in cylBore R', u x ^ 2) =
          (1 / (Real.pi * R' ^ 2)) * ∫ x in cylBore R', u x ^ 2 := by field_simp [hR'.ne', Real.pi_pos.ne']
      linarith
    -- Change of variables `k = 2π ξ`, `a(k) := (f0 (k / (2π))).re`!
    let a : ℝ → ℝ := fun k => (f0 (k / (2 * Real.pi))).re
    have ha_meas : AEStronglyMeasurable a volume := by
      have hw_cont : Continuous (fun ξ : ℝ => (1 + ξ ^ 2)⁻¹) :=
        ((continuous_const (y := (1 : ℝ))).add (continuous_id.pow 2)).inv₀ fun ξ => by
          dsimp only [Pi.add_apply, Pi.pow_apply, id_eq]; exact ne_of_gt (by positivity)
      have hw_L2 : MemLp (fun ξ : ℝ => (1 + ξ ^ 2)⁻¹) 2 volume := by
        rw [memLp_two_iff_integrable_sq hw_cont.aestronglyMeasurable]
        refine integrable_inv_one_add_sq.mono' (hw_cont.pow 2).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _), inv_pow]
        exact inv_anti₀ (by positivity : (0 : ℝ) < 1 + ξ ^ 2) (by nlinarith [sq_nonneg ξ])
      have hre_L2 : MemLp (fun ξ : ℝ => (f0 ξ).re) 2 volume := Complex.reCLM.comp_memLp' hf0_L2
      have hint_re : Integrable (fun ξ : ℝ => (f0 ξ).re * (1 + ξ ^ 2)⁻¹) volume := hre_L2.integrable_mul hw_L2
      have hdiv_meas := (hint_re.comp_div (show 2 * Real.pi ≠ 0 by positivity)).aestronglyMeasurable
      have hmul_c : Continuous (fun k : ℝ => (1 : ℝ) + (k / (2 * Real.pi)) ^ 2) :=
        continuous_const.add ((continuous_id.div_const (2 * Real.pi)).pow 2)
      exact (hdiv_meas.mul hmul_c.aestronglyMeasurable).congr
        (ae_of_all _ fun k => by
          dsimp only [Pi.mul_apply, a]
          have hne : (1 : ℝ) + (k / (2 * Real.pi)) ^ 2 ≠ 0 := ne_of_gt (by positivity)
          rw [mul_assoc, inv_mul_cancel₀ hne, mul_one])
    have ha_L2W : Integrable (fun k : ℝ => a k ^ 2 * besselW (|k| * R')) volume ∧
        (1 / (2 * Real.pi)) * ∫ k : ℝ, a k ^ 2 * besselW (|k| * R') ≤
          (1 / (Real.pi * R' ^ 2)) * ∫ x in cylBore R', u x ^ 2 := by
      have hcomp : Integrable (fun k : ℝ => ‖f0 (k / (2 * Real.pi))‖ ^ 2 * besselW (|k| * R')) volume := by
        have h1 := hW_int.1.comp_div (show 2 * Real.pi ≠ 0 by positivity)
        refine h1.congr (ae_of_all _ fun k => ?_)
        dsimp only
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        have : 2 * Real.pi * (|k| / (2 * Real.pi)) * R' = |k| * R' := by field_simp [Real.pi_pos.ne']
        rw [this]
      have hcomp_eq : (1 / (2 * Real.pi)) * ∫ k : ℝ, ‖f0 (k / (2 * Real.pi))‖ ^ 2 * besselW (|k| * R') =
          ∫ ξ : ℝ, ‖f0 ξ‖ ^ 2 * besselW (2 * Real.pi * |ξ| * R') := by
        have h1 := Measure.integral_comp_div (fun ξ : ℝ => ‖f0 ξ‖ ^ 2 * besselW (2 * Real.pi * |ξ| * R')) (2 * Real.pi)
        rw [abs_of_pos (by positivity : 0 < 2 * Real.pi), smul_eq_mul] at h1
        have hcongr : (fun k : ℝ => ‖f0 (k / (2 * Real.pi))‖ ^ 2 * besselW (2 * Real.pi * |k / (2 * Real.pi)| * R')) =
            fun k => ‖f0 (k / (2 * Real.pi))‖ ^ 2 * besselW (|k| * R') := by
          ext k; rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
          have : 2 * Real.pi * (|k| / (2 * Real.pi)) * R' = |k| * R' := by field_simp [Real.pi_pos.ne']
          rw [this]
        rw [hcongr] at h1
        have h2 := congrArg (fun t => (1 / (2 * Real.pi)) * t) h1
        rw [h2, ← mul_assoc, one_div_mul_cancel (show (2 * Real.pi : ℝ) ≠ 0 by positivity), one_mul]
      have ha_int : Integrable (fun k : ℝ => a k ^ 2 * besselW (|k| * R')) volume := by
        have hW_cont : Continuous besselW := (contDiff_besselI0.continuous.pow 2).sub (contDiff_besselI1.continuous.pow 2)
        refine hcomp.mono' ((ha_meas.pow 2).mul (hW_cont.comp (continuous_abs.mul continuous_const)).aestronglyMeasurable)
          (ae_of_all _ fun k => ?_)
        have hW_nn : 0 ≤ besselW (|k| * R') := by
          linarith [besselW_ge_one_add_sq_div_four (mul_nonneg (abs_nonneg k) hR'.le), sq_nonneg (|k| * R')]
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hW_nn)]
        refine mul_le_mul_of_nonneg_right ?_ hW_nn
        have hre_le : |a k| ≤ ‖f0 (k / (2 * Real.pi))‖ := Complex.abs_re_le_norm _
        nlinarith [sq_abs (a k), abs_nonneg (a k), norm_nonneg (f0 (k / (2 * Real.pi)))]
      refine ⟨ha_int, ?_⟩
      have hmono : ∫ k : ℝ, a k ^ 2 * besselW (|k| * R') ≤
          ∫ k : ℝ, ‖f0 (k / (2 * Real.pi))‖ ^ 2 * besselW (|k| * R') := by
        refine integral_mono ha_int hcomp fun k => ?_
        have hW_nn : 0 ≤ besselW (|k| * R') := by
          linarith [besselW_ge_one_add_sq_div_four (mul_nonneg (abs_nonneg k) hR'.le), sq_nonneg (|k| * R')]
        refine mul_le_mul_of_nonneg_right ?_ hW_nn
        have hre_le : |a k| ≤ ‖f0 (k / (2 * Real.pi))‖ := Complex.abs_re_le_norm _
        nlinarith [sq_abs (a k), abs_nonneg (a k), norm_nonneg (f0 (k / (2 * Real.pi)))]
      have h1 := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))
      linarith [hcomp_eq, hW_int.2]
    -- Fourier inversion at `z = 0`: `u 0 = (1/(2π)) ∫ k, a k`!
    have hf0_L1 : Integrable f0 volume := by
      have hinvW : Integrable (fun ξ : ℝ => 1 / besselW (2 * Real.pi * |ξ| * R')) volume := by
        have hW_ne : ∀ k : ℝ, besselW (|k| * R') ≠ 0 := fun k =>
          ne_of_gt (by linarith [besselW_ge_one_add_sq_div_four (mul_nonneg (abs_nonneg k) hR'.le), sq_nonneg (|k| * R')])
        have hW_cont : Continuous besselW := (contDiff_besselI0.continuous.pow 2).sub (contDiff_besselI1.continuous.pow 2)
        have hcs_inv := (thm_1b_bessel_cauchy_schwarz hR' (a := fun k => 1 / besselW (|k| * R'))
          (continuous_const.div (hW_cont.comp (continuous_abs.mul continuous_const)) hW_ne).aestronglyMeasurable
          (by
            have hdom : Integrable (fun k : ℝ => 1 / (1 + (|k| * R' / 2) ^ 2)) volume := by
              have h1 := integrable_inv_one_add_sq.comp_mul_left' (show R' / 2 ≠ 0 by positivity)
              refine h1.congr (ae_of_all _ fun k => ?_)
              simp only [one_div]; congr 1
              have : (|k| * R' / 2) ^ 2 = (R' / 2 * k) ^ 2 := by rw [div_pow, mul_pow, sq_abs, mul_pow, div_pow]; ring
              rw [this]
            refine hdom.mono' (((continuous_const.div (hW_cont.comp (continuous_abs.mul continuous_const)) hW_ne).pow 2).mul
              (hW_cont.comp (continuous_abs.mul continuous_const))).aestronglyMeasurable (ae_of_all _ fun k => ?_)
            have hW_ge := besselW_ge_one_add_sq_div_four (mul_nonneg (abs_nonneg k) hR'.le)
            have hW_pos : 0 < besselW (|k| * R') := by linarith [sq_nonneg (|k| * R')]
            rw [Real.norm_of_nonneg (by positivity)]
            have heq : (1 / besselW (|k| * R')) ^ 2 * besselW (|k| * R') = 1 / besselW (|k| * R') := by
              field_simp [hW_pos.ne']
            rw [heq]
            have hrew : 1 + (|k| * R' / 2) ^ 2 = 1 + (|k| * R') ^ 2 / 4 := by ring
            rw [hrew]; exact one_div_le_one_div_of_le (by positivity) hW_ge)).1
        have hcomp := hcs_inv.comp_mul_left' (show 2 * Real.pi ≠ 0 by positivity)
        refine hcomp.congr (ae_of_all _ fun ξ => ?_)
        dsimp only; rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      refine ((hW_int.1.add hinvW).const_mul (1 / 2 : ℝ)).mono' hf0_L2.aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
      have hWk : 0 < besselW (2 * Real.pi * |ξ| * R') := by
        linarith [besselW_ge_one_add_sq_div_four (by positivity : 0 ≤ 2 * Real.pi * |ξ| * R'),
          sq_nonneg (2 * Real.pi * |ξ| * R')]
      have hsq : 0 ≤ (‖f0 ξ‖ * Real.sqrt (besselW (2 * Real.pi * |ξ| * R')) -
          1 / Real.sqrt (besselW (2 * Real.pi * |ξ| * R'))) ^ 2 := sq_nonneg _
      have hrt2 : Real.sqrt (besselW (2 * Real.pi * |ξ| * R')) ^ 2 = besselW (2 * Real.pi * |ξ| * R') :=
        Real.sq_sqrt hWk.le
      have hrt_pos : 0 < Real.sqrt (besselW (2 * Real.pi * |ξ| * R')) := Real.sqrt_pos.mpr hWk
      have hexp : (‖f0 ξ‖ * Real.sqrt (besselW (2 * Real.pi * |ξ| * R')) -
          1 / Real.sqrt (besselW (2 * Real.pi * |ξ| * R'))) ^ 2 =
          ‖f0 ξ‖ ^ 2 * besselW (2 * Real.pi * |ξ| * R') - 2 * ‖f0 ξ‖ + 1 / besselW (2 * Real.pi * |ξ| * R') := by
        calc _ = ‖f0 ξ‖ ^ 2 * Real.sqrt (besselW (2 * Real.pi * |ξ| * R')) ^ 2 -
              2 * (‖f0 ξ‖ * (Real.sqrt (besselW (2 * Real.pi * |ξ| * R')) *
                (1 / Real.sqrt (besselW (2 * Real.pi * |ξ| * R'))))) +
              1 / Real.sqrt (besselW (2 * Real.pi * |ξ| * R')) ^ 2 := by ring
          _ = _ := by rw [hrt2, mul_one_div_cancel hrt_pos.ne', mul_one]
      rw [hexp] at hsq
      change ‖f0 ξ‖ ≤ (1 / 2 : ℝ) * (‖f0 ξ‖ ^ 2 * besselW (2 * Real.pi * |ξ| * R') + 1 / besselW (2 * Real.pi * |ξ| * R'))
      linarith
    have hu0_eq : u 0 = (1 / (2 * Real.pi)) * ∫ k : ℝ, a k := by
      -- Define continuous `V z = ∫ ξ, exp(2π i ξ z) * f0 ξ` and show `V 0 = (U 0 0 : ℂ)` via Fubini + bump!
      let V : ℝ → ℂ := fun z => ∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (z : ℂ))) * f0 ξ
      have hnorm_exp : ∀ ξ z : ℝ, ‖Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (z : ℂ)))‖ = 1 := fun ξ z => by
        have hre : (2 * Real.pi * Complex.I * ((ξ : ℂ) * (z : ℂ))).re = 0 := by
          simp [Complex.mul_re, Complex.I_re, Complex.I_im]
        rw [Complex.norm_exp, hre, Real.exp_zero]
      have hV_cont : Continuous V :=
        continuous_of_dominated (bound := fun ξ => ‖f0 ξ‖)
          (fun z => (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.mul continuous_const))).aestronglyMeasurable.mul
            hf0_L2.aestronglyMeasurable)
          (fun z => ae_of_all _ fun ξ => by rw [norm_mul, hnorm_exp ξ z, one_mul])
          hf0_L1.norm
          (ae_of_all _ fun ξ => (Complex.continuous_exp.comp (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal))).mul continuous_const)
      have hpair : ∀ φ : 𝓢(ℝ, ℂ), ∫ z : ℝ, star (φ z) * V z = ∫ z : ℝ, star (φ z) * (azimAvg u 0 z : ℂ) := by
        intro φ
        -- Fubini on `ℝ × ℝ`: `(z, ξ) ↦ star (φ z) * exp(2π i ξ z) * f0 ξ` is integrable since `φ, f0 ∈ L¹`!
        let P : ℝ × ℝ → ℂ := fun p => star (φ p.1) * (Complex.exp (2 * Real.pi * Complex.I * ((p.2 : ℂ) * (p.1 : ℂ))) * f0 p.2)
        have hP_int : Integrable P (volume.prod volume) := by
          have hdom : Integrable (fun p : ℝ × ℝ => ‖φ p.1‖ * ‖f0 p.2‖) (volume.prod volume) :=
            φ.integrable.norm.mul_prod hf0_L1.norm
          have hm : AEStronglyMeasurable P (volume.prod volume) :=
            (continuous_star.comp (φ.continuous.comp continuous_fst)).aestronglyMeasurable.mul
              ((Complex.continuous_exp.comp (continuous_const.mul
                ((Complex.continuous_ofReal.comp continuous_snd).mul (Complex.continuous_ofReal.comp continuous_fst)))).aestronglyMeasurable.mul
                hf0_L2.aestronglyMeasurable.comp_snd)
          exact hdom.mono' hm (ae_of_all _ fun ⟨z, ξ⟩ => by
            dsimp only [P]; rw [norm_mul, norm_mul, norm_star, hnorm_exp ξ z, one_mul])
        have hLHS : ∫ z : ℝ, star (φ z) * V z = ∫ p : ℝ × ℝ, P p ∂(volume.prod volume) := by
          rw [MeasureTheory.integral_prod _ hP_int]
          refine integral_congr_ae (ae_of_all _ fun z => by dsimp only [P, V]; rw [integral_const_mul])
        rw [hLHS, MeasureTheory.integral_prod_symm _ hP_int]
        have hinner : ∀ ξ : ℝ, ∫ z : ℝ, P (z, ξ) = star ((𝓕 φ : 𝓢(ℝ, ℂ)) ξ) * f0 ξ := fun ξ => by
          dsimp only [P]
          have hpull : (fun z : ℝ => star (φ z) * (Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (z : ℂ))) * f0 ξ)) =
              fun z => (star (φ z) * Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (z : ℂ)))) * f0 ξ := by
            ext z; ring
          rw [hpull, integral_mul_const]
          congr 1
          rw [SchwartzMap.fourier_coe, Real.fourier_eq', Complex.star_def, ← integral_conj]
          refine integral_congr_ae (ae_of_all _ fun z => ?_)
          simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, map_mul, ← Complex.exp_conj,
            Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
          rw [mul_comm]
          congr 2; push_cast; ring
        simp_rw [hinner]
        have hIp : ∫ ξ : ℝ, star ((𝓕 φ : 𝓢(ℝ, ℂ)) ξ) * f0 ξ =
            inner ℂ ((𝓕 φ : 𝓢(ℝ, ℂ)).toLp 2 volume) (𝓕 (U_L2 0 ⟨le_refl 0, hR'.le⟩)) := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [(𝓕 φ : 𝓢(ℝ, ℂ)).coeFn_toLp (p := 2) (by norm_num) volume] with ξ hξ
          rw [hξ]; dsimp only [f0]; rw [RCLike.inner_apply, starRingEnd_apply, mul_comm]
        rw [hIp, ← SchwartzMap.toLp_fourier_eq φ, Lp.inner_fourier_eq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [φ.coeFn_toLp (p := 2) (by norm_num) volume, hU_coe 0 ⟨le_refl 0, hR'.le⟩] with z hz1 hz2
        rw [hz1, hz2, RCLike.inner_apply, starRingEnd_apply, mul_comm]
      -- Since `V - U(0, ·)` is continuous and orthogonal to every bump `φ ∈ 𝓢(ℝ, ℂ)`, `V 0 = U 0 0`!
      have hV0 : V 0 = (azimAvg u 0 0 : ℂ) := by
        by_contra hne
        let g : ℝ → ℂ := fun z => V z - (azimAvg u 0 z : ℂ)
        have hg_cont : Continuous g := hV_cont.sub (Complex.continuous_ofReal.comp (hcont_z 0 ⟨le_refl 0, hR'.le⟩).1)
        let d := ‖g 0‖
        have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        have hnhds : ∀ᶠ z in 𝓝 (0 : ℝ), ‖g z - g 0‖ < d / 2 := by
          have hlim : Tendsto (fun z : ℝ => ‖g z - g 0‖) (𝓝 (0 : ℝ)) (𝓝 ‖g 0 - g 0‖) :=
            (hg_cont.continuousAt.sub continuousAt_const).norm.tendsto
          rw [sub_self, norm_zero] at hlim
          have hd2 : (0 : ℝ) < d / 2 := by linarith
          exact hlim.eventually (Iio_mem_nhds hd2)
        rw [Metric.eventually_nhds_iff] at hnhds
        obtain ⟨ε, hε, hbd_ε⟩ := hnhds
        let b : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, by linarith, by linarith⟩
        let φ : 𝓢(ℝ, ℂ) := (b.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
          (Complex.ofRealCLM.contDiff.comp b.contDiff)
        have hzero : ∫ z : ℝ, (b z : ℂ) * g z = 0 := by
          have h1 := hpair φ
          have hint1 : Integrable (fun z : ℝ => (b z : ℂ) * V z) volume :=
            (Complex.continuous_ofReal.comp b.continuous |>.mul hV_cont).integrable_of_hasCompactSupport
              (b.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
          have hint2 : Integrable (fun z : ℝ => (b z : ℂ) * (azimAvg u 0 z : ℂ)) volume :=
            (Complex.continuous_ofReal.comp b.continuous |>.mul
              (Complex.continuous_ofReal.comp (hcont_z 0 ⟨le_refl 0, hR'.le⟩).1)).integrable_of_hasCompactSupport
              (b.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
          have hrew : (fun z : ℝ => (b z : ℂ) * g z) = fun z => (b z : ℂ) * V z - (b z : ℂ) * (azimAvg u 0 z : ℂ) := by
            ext z; dsimp only [g]; ring
          rw [hrew, integral_sub hint1 hint2]
          have hφ_eq : ∀ z : ℝ, star (φ z) = (b z : ℂ) := fun z => by
            change star ((b z : ℂ)) = (b z : ℂ)
            rw [Complex.star_def, Complex.conj_ofReal]
          simp_rw [hφ_eq] at h1
          exact sub_eq_zero.mpr h1
        have hb_int : Integrable b volume := b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
        have hb_pos : 0 < ∫ z : ℝ, b z := by
          have h1 : ∫ z in Set.Ioo (-(ε / 2)) (ε / 2), (1 : ℝ) ≤ ∫ z in Set.Ioo (-(ε / 2)) (ε / 2), b z := by
            have hfin_e : IsFiniteMeasure (volume.restrict (Set.Ioo (-(ε / 2)) (ε / 2))) :=
              ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
            refine setIntegral_mono_on (integrable_const (1 : ℝ))
              hb_int.integrableOn measurableSet_Ioo fun z hz => ?_
            have hb1 : b z = 1 := b.one_of_mem_closedBall (by
              rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
              dsimp only [b]; constructor <;> linarith [hz.1, hz.2])
            rw [hb1]
          have h2 : ∫ z in Set.Ioo (-(ε / 2)) (ε / 2), b z ≤ ∫ z : ℝ, b z :=
            setIntegral_le_integral hb_int (ae_of_all _ fun z => b.nonneg)
          have h3 : 0 < ∫ _z in Set.Ioo (-(ε / 2)) (ε / 2), (1 : ℝ) := by
            rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul, mul_one]; linarith
          linarith
        have hdiff_le : ‖(∫ z : ℝ, (b z : ℂ) * g z) - (∫ z : ℝ, (b z : ℂ)) * g 0‖ ≤ (d / 2) * ∫ z : ℝ, b z := by
          have h1 : (∫ z : ℝ, (b z : ℂ) * g z) - (∫ z : ℝ, (b z : ℂ)) * g 0 =
              ∫ z : ℝ, (b z : ℂ) * (g z - g 0) := by
            have hi1 : Integrable (fun z : ℝ => (b z : ℂ) * g z) volume :=
              ((Complex.continuous_ofReal.comp b.continuous).mul hg_cont).integrable_of_hasCompactSupport
                (b.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
            have hi2 : Integrable (fun z : ℝ => (b z : ℂ) * g 0) volume :=
              ((Complex.continuous_ofReal.comp b.continuous).mul continuous_const).integrable_of_hasCompactSupport
                (b.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
            rw [← integral_mul_const, ← integral_sub hi1 hi2]
            refine integral_congr_ae (ae_of_all _ fun z => by ring)
          rw [h1]
          have hnorm := norm_integral_le_of_norm_le (f := fun z : ℝ => (b z : ℂ) * (g z - g 0))
            (hb_int.const_mul (d / 2)) (ae_of_all _ fun z => by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (b.nonneg (x := z))]
            by_cases hz : |z| < ε
            · have hlt := hbd_ε (by simpa [Real.dist_eq] using hz)
              have hbn : 0 ≤ b z := b.nonneg
              nlinarith
            · have hb0 : b z = 0 := b.zero_of_le_dist (by
                change ε ≤ dist z 0; simpa [Real.dist_eq] using le_of_not_gt hz)
              rw [hb0, zero_mul, mul_zero])
          rwa [integral_const_mul] at hnorm
        have hofb := Complex.ofRealCLM.integral_comp_comm hb_int
        change ∫ z : ℝ, (b z : ℂ) = ((∫ z : ℝ, b z : ℝ) : ℂ) at hofb
        rw [hofb, hzero, zero_sub, norm_neg, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hb_pos.le] at hdiff_le
        change (∫ z : ℝ, b z) * d ≤ (d / 2) * ∫ z : ℝ, b z at hdiff_le
        nlinarith
      have hu0_c : (u 0 : ℂ) = ∫ ξ : ℝ, f0 ξ := by
        rw [← azimAvg_zero_zero u, ← hV0]
        dsimp only [V]; simp
      have hu0_re : u 0 = ∫ ξ : ℝ, (f0 ξ).re := by
        have h1 := congrArg Complex.re hu0_c
        rw [Complex.ofReal_re, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hf0_L1] at h1
        exact h1
      rw [hu0_re]
      have hchg := Measure.integral_comp_div (fun ξ : ℝ => (f0 ξ).re) (2 * Real.pi)
      rw [abs_of_pos (by positivity : 0 < 2 * Real.pi), smul_eq_mul] at hchg
      change ∫ ξ : ℝ, (f0 ξ).re = (1 / (2 * Real.pi)) * ∫ k : ℝ, (f0 (k / (2 * Real.pi))).re
      rw [hchg]; field_simp [Real.pi_pos.ne']
    -- Apply `thm_1b_bessel_cauchy_schwarz hR'`!
    have hcs := (thm_1b_bessel_cauchy_schwarz hR' ha_meas ha_L2W.1).2
    rw [← hu0_eq] at hcs
    have hbore_mono : ∫ x in cylBore R', u x ^ 2 ≤ ∫ x in cylBore R_in, u x ^ 2 :=
      setIntegral_mono_set hu_L2.integrable_sq (ae_of_all _ fun x => sq_nonneg _)
        (Eventually.of_forall fun x hx => lt_trans (show cylRho x < R' from hx) hRlt)
    have hscale : (1 / (Real.pi * R' ^ 2)) * ∫ x in cylBore R', u x ^ 2 ≤
        (R_in / R') ^ 2 * ∫ x in cylBore R_in, u x ^ 2 / (Real.pi * R_in ^ 2) := by
      have hdiv_pull : ∫ x in cylBore R_in, u x ^ 2 / (Real.pi * R_in ^ 2) =
          (1 / (Real.pi * R_in ^ 2)) * ∫ x in cylBore R_in, u x ^ 2 := by
        rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun x => by ring)
      rw [hdiv_pull]
      have h1 := mul_le_mul_of_nonneg_left hbore_mono (by positivity : (0 : ℝ) ≤ 1 / (Real.pi * R' ^ 2))
      have heq : (R_in / R') ^ 2 * ((1 / (Real.pi * R_in ^ 2)) * ∫ x in cylBore R_in, u x ^ 2) =
          (1 / (Real.pi * R' ^ 2)) * ∫ x in cylBore R_in, u x ^ 2 := by
        field_simp [hR'.ne', hRin.ne', Real.pi_pos.ne']
      linarith
    exact hcs.trans (ha_L2W.2.trans hscale)
  -- Step 2: Take limit `R' → R_in⁻`!
  have hL : Tendsto (fun R' : ℝ => cCyl * R' * u 0 ^ 2) (𝓝[<] R_in) (𝓝 (cCyl * R_in * u 0 ^ 2)) :=
    (((continuous_const.mul continuous_id).mul continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hR : Tendsto (fun R' : ℝ => (R_in / R') ^ 2 * ∫ x in cylBore R_in, u x ^ 2 / (Real.pi * R_in ^ 2))
      (𝓝[<] R_in) (𝓝 (∫ x in cylBore R_in, u x ^ 2 / (Real.pi * R_in ^ 2))) := by
    have hc : ContinuousAt (fun R' : ℝ => (R_in / R') ^ 2 * ∫ x in cylBore R_in, u x ^ 2 / (Real.pi * R_in ^ 2)) R_in :=
      (((continuousAt_const.div continuousAt_id hRin.ne').pow 2).mul continuousAt_const)
    have hval : (R_in / R_in) ^ 2 * ∫ x in cylBore R_in, u x ^ 2 / (Real.pi * R_in ^ 2) =
        ∫ x in cylBore R_in, u x ^ 2 / (Real.pi * R_in ^ 2) := by rw [div_self hRin.ne', one_pow, one_mul]
    have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio R_in))
    rwa [hval] at ht
  refine le_of_tendsto_of_tendsto hL hR ?_
  have hmem : Set.Ioo (0 : ℝ) R_in ∈ 𝓝[<] R_in := Ioo_mem_nhdsLT hRin
  filter_upwards [hmem] with R' hR'
  exact hsub_R' R' hR'.1 hR'.2

/-- **Unconditional Theorem 1(b) (Eqs. 3.4 & 3.6 — ZERO `hFourierBessel` hypothesis!):**
For any static magnet equilibrium `h : StaticEquilibrium μ₀ Ωs σ B p` with `Ωs ⊆ cylAnnulus R_in R_out L`,
poloidal exterior field `B_φ = 0` a.e. on `cylExt R_in`, `p ≥ 0` a.e., and a current-free `C²`
magnetic field (`∇·B = 0` and `∇×B = 0`) inside the clear cylindrical bore `cylBore R_in`:
1. Exact Lommel integral `∀ x, ∫₀^x t I₀(t)² dt = (x²/2) W(x)`.
2. Unconditional Bessel central-field inequality
   `cCyl * R_in * B 0 2 ^ 2 ≤ ∫ x in cylBore R_in, B x 2 ^ 2 / (π R_in²)` (Eq. 3.4).
3. Unconditional pointwise Tresca and von Mises central-field ceilings (Eq. 3.6). -/
theorem thm_1b_unconditional {μ₀ R_in R_out L σY : ℝ}
    (hRin : 0 < R_in) (hRout : R_in ≤ R_out) (hL : 0 < L) (hσY : 0 ≤ σY)
    {Ωs : Set E3} {σ : E3 → Mat3} {B : E3 → E3} {p : E3 → ℝ}
    (h : StaticEquilibrium μ₀ Ωs σ B p)
    (hΩ_sub : Ωs ⊆ cylAnnulus R_in R_out L)
    (hpoloidal : ∀ᵐ x ∂(volume.restrict (cylExt R_in)), vecPhi (B x) x = 0)
    (hp_nn : ∀ᵐ x ∂volume, 0 ≤ p x)
    (hB_cd : ContDiffOn ℝ 3 B (cylBore R_in))
    (hdivB : ∀ x ∈ cylBore R_in, divV B x = 0)
    (hcurlB : ∀ x ∈ cylBore R_in, curl3 B x = 0) :
    (∀ x : ℝ, ∫ t in (0 : ℝ)..x, t * besselI0 t ^ 2 = (x ^ 2 / 2) * besselW x) ∧
    (cCyl * R_in * B 0 2 ^ 2 ≤ ∫ x in cylBore R_in, B x 2 ^ 2 / (Real.pi * R_in ^ 2)) ∧
    ((∀ᵐ x ∂(volume.restrict Ωs), ObeysTresca (σ x) σY) →
      B 0 2 ^ 2 / (2 * μ₀) ≤ (1 / cCyl) * (L / R_in) * σY * Real.log (R_out / R_in)) ∧
    ((∀ᵐ x ∂(volume.restrict Ωs), ObeysVonMises (σ x) σY) →
      B 0 2 ^ 2 / (2 * μ₀) ≤ (2 / (Real.sqrt 3 * cCyl)) * (L / R_in) * σY * Real.log (R_out / R_in)) := by
  -- Step 1: Prove `u(x) = B x 2` is `C²`, harmonic on `cylBore R_in`, and `L²(cylBore R_in)`!
  have hu_cd : ContDiffOn ℝ 2 (fun x : E3 => B x 2) (cylBore R_in) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp_contDiffOn hB_cd).of_le (by norm_num)
  have hu_harm : ∀ x ∈ cylBore R_in, lap3 (fun y : E3 => B y 2) x = 0 := by
    intro x hx
    let δ := R_in - cylRho x
    have hδ : 0 < δ := sub_pos.mpr hx
    have hsub : ∀ y ∈ sphBall δ, x + y ∈ cylBore R_in := fun y hy => by
      have h1 := cylRho_add_le x y
      have h2 := cylRho_le_norm y
      have h3 : ‖y‖ < δ := hy
      change cylRho (x + y) < R_in; dsimp only [δ] at h3; linarith
    let Bx : E3 → E3 := fun y => B (x + y)
    have hBx_cd : ∀ i : Fin 3, ContDiffOn ℝ 3 (fun y => Bx y i) (sphBall δ) := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
        (hB_cd.comp (contDiff_const.add contDiff_id).contDiffOn hsub)
    have hfd_shift : ∀ y : E3, fderiv ℝ Bx y = fderiv ℝ B (x + y) := fun y => by
      dsimp only [Bx]; exact fderiv_comp_add_left x
    have hshift_p : ∀ (k : Fin 3) (f : E3 → ℝ) (z : E3),
        partialDeriv k (fun w => f (x + w)) z = partialDeriv k f (x + z) := fun k f z => by
      unfold partialDeriv; rw [fderiv_comp_add_left]
    have hBx_div : ∀ y ∈ sphBall δ, divV Bx y = 0 := fun y hy => by
      have heq : divV Bx y = divV B (x + y) := by
        unfold divV symGrad; simp only [hfd_shift]
      rw [heq]; exact hdivB (x + y) (hsub y hy)
    have hBx_curl : ∀ y ∈ sphBall δ, curl3 Bx y = 0 := fun y hy => by
      have heq : curl3 Bx y = curl3 B (x + y) := by
        unfold curl3; ext i; dsimp only [Bx]
        fin_cases i
        · exact congrArg₂ (· - ·) (hshift_p 1 (fun w => B w 2) y) (hshift_p 2 (fun w => B w 1) y)
        · exact congrArg₂ (· - ·) (hshift_p 2 (fun w => B w 0) y) (hshift_p 0 (fun w => B w 2) y)
        · exact congrArg₂ (· - ·) (hshift_p 0 (fun w => B w 1) y) (hshift_p 1 (fun w => B w 0) y)
      rw [heq]; exact hcurlB (x + y) (hsub y hy)
    have h0 := harmonic_of_div_curl_zero hBx_cd hBx_div hBx_curl 2 0 (by simp [sphBall, hδ])
    have hlap_shift : lap3 (fun y => Bx y 2) 0 = lap3 (fun y => B y 2) x := by
      unfold lap3
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : partialDeriv k (fun y => Bx y 2) = fun w => partialDeriv k (fun y => B y 2) (x + w) :=
        funext (hshift_p k (fun y => B y 2))
      rw [h1, hshift_p k (partialDeriv k (fun y => B y 2)) 0, add_zero]
    rwa [hlap_shift] at h0
  have hu_L2 : MemLp (fun x : E3 => B x 2) 2 (volume.restrict (cylBore R_in)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp_memLp' h.hB_L2).restrict (cylBore R_in)
  have hcs := thm_1b_harmonic_bessel_inequality hRin hu_cd hu_harm hu_L2
  -- Step 2: Combine `hcs` with `thm_1a_cylindrical_log` to derive Eq. (3.6) directly!
  have hμ := h.hμ₀
  have hlog := thm_1a_cylindrical_log hRin hRout hL hσY h hΩ_sub hpoloidal
  have hp_bore : 0 ≤ ∫ x in cylBore R_in, p x / (Real.pi * R_in ^ 2) :=
    integral_nonneg_of_ae (ae_restrict_of_ae (hp_nn.mono fun x hx => div_nonneg hx (by positivity)))
  have hBz_int : IntegrableOn (fun x : E3 => B x 2 ^ 2 / (2 * μ₀) / (Real.pi * R_in ^ 2)) (cylBore R_in) volume := by
    have h1 := hu_L2.integrable_sq.div_const (2 * μ₀ * Real.pi * R_in ^ 2)
    exact h1.congr (ae_of_all _ fun x => by dsimp only; ring)
  have hp_int : IntegrableOn (fun x : E3 => p x / (Real.pi * R_in ^ 2)) (cylBore R_in) volume :=
    h.hp_int.integrableOn.div_const (Real.pi * R_in ^ 2)
  have hbore_le : (1 / (2 * μ₀)) * ∫ x in cylBore R_in, B x 2 ^ 2 / (Real.pi * R_in ^ 2) ≤
      ∫ x in cylBore R_in, (p x + B x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R_in ^ 2) := by
    have hsplit : ∫ x in cylBore R_in, (p x + B x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R_in ^ 2) =
        (∫ x in cylBore R_in, p x / (Real.pi * R_in ^ 2)) +
        (∫ x in cylBore R_in, B x 2 ^ 2 / (2 * μ₀) / (Real.pi * R_in ^ 2)) := by
      rw [← integral_add hp_int hBz_int]
      refine integral_congr_ae (ae_of_all _ fun x => by ring)
    have hpull : ∫ x in cylBore R_in, B x 2 ^ 2 / (2 * μ₀) / (Real.pi * R_in ^ 2) =
        (1 / (2 * μ₀)) * ∫ x in cylBore R_in, B x 2 ^ 2 / (Real.pi * R_in ^ 2) := by
      rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun x => by ring)
    linarith
  have hpeak_le : cCyl * R_in * (B 0 2 ^ 2 / (2 * μ₀)) ≤
      ∫ x in cylBore R_in, (p x + B x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R_in ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hcs (by positivity : (0 : ℝ) ≤ 1 / (2 * μ₀))
    linarith [show (1 / (2 * μ₀)) * (cCyl * R_in * B 0 2 ^ 2) = cCyl * R_in * (B 0 2 ^ 2 / (2 * μ₀)) by ring]
  have hcpos : 0 < cCyl := cCyl_pos
  refine ⟨lommel_integral, hcs, fun hT => ?_, fun hVM => ?_⟩
  · have h1 := hlog.1 hT
    have h2 : (1 / L) * (cCyl * R_in * (B 0 2 ^ 2 / (2 * μ₀))) ≤ σY * Real.log (R_out / R_in) :=
      (mul_le_mul_of_nonneg_left hpeak_le (by positivity : (0 : ℝ) ≤ 1 / L)).trans h1
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ L / (cCyl * R_in))
    have hL_eq : (L / (cCyl * R_in)) * ((1 / L) * (cCyl * R_in * (B 0 2 ^ 2 / (2 * μ₀)))) = B 0 2 ^ 2 / (2 * μ₀) := by
      field_simp [hL.ne', hcpos.ne', hRin.ne']
    have hR_eq : (L / (cCyl * R_in)) * (σY * Real.log (R_out / R_in)) =
        (1 / cCyl) * (L / R_in) * σY * Real.log (R_out / R_in) := by
      field_simp [hcpos.ne', hRin.ne']
    linarith
  · have h1 := hlog.2 hVM
    have h2 : (1 / L) * (cCyl * R_in * (B 0 2 ^ 2 / (2 * μ₀))) ≤
        (2 / Real.sqrt 3) * σY * Real.log (R_out / R_in) :=
      (mul_le_mul_of_nonneg_left hpeak_le (by positivity : (0 : ℝ) ≤ 1 / L)).trans h1
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ L / (cCyl * R_in))
    have hL_eq : (L / (cCyl * R_in)) * ((1 / L) * (cCyl * R_in * (B 0 2 ^ 2 / (2 * μ₀)))) = B 0 2 ^ 2 / (2 * μ₀) := by
      field_simp [hL.ne', hcpos.ne', hRin.ne']
    have hR_eq : (L / (cCyl * R_in)) * ((2 / Real.sqrt 3) * σY * Real.log (R_out / R_in)) =
        (2 / (Real.sqrt 3 * cCyl)) * (L / R_in) * σY * Real.log (R_out / R_in) := by
      have hs3 : Real.sqrt 3 ≠ 0 := by positivity
      field_simp [hcpos.ne', hRin.ne', hs3]
    linarith

end MagnetStrength
