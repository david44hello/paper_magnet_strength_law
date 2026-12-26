-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MagnetStrength.Defs
public import MagnetStrength.Proofs.SphericalFull
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# 3D Harmonic Mean-Value Property and Maxwell Harmonicity

Self-contained Lean 4 proof (zero external hypotheses) of:
1. `integral_partialDeriv_eq_zero`: `∫_{ℝ³} ∂_k h = 0` for `h ∈ C¹_c(ℝ³)`.
2. `integral_lap3_mul_eq`: Green's second identity `∫ (Δ u) φ = ∫ u (Δ φ)` for `u ∈ C²(B_R)`
   and `φ ∈ C²_c(B_R)`.
3. `integral_eq_integral_toSphere`: 3D spherical-coordinate Fubini formula on `E3`.
4. `meanValue_ball_of_harmonic`: solid-ball mean-value theorem
   `u 0 = (1 / |B_R|) ∫_{B_R} u` for every `C²` harmonic function `u` on `B_R`.
5. `meanValue_sq_of_harmonic_vec`: `‖B 0‖² ≤ (1 / |B_R|) ∫_{B_R} ‖B‖²` directly from
   harmonicity (discharging `hMV` in Theorem 4(a)!).
6. `harmonic_of_div_curl_zero`: for any `C³` current-free magnetic field (`divV B = 0` and
   `curl3 B = 0` on `B_R`), each Cartesian component `B_i` satisfies `lap3 (B · i) = 0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ContDiff RealInnerProductSpace

namespace MagnetStrength

/-! ## 1. 3D Integration by Parts for Compactly Supported `C¹` Functions -/

/-- The coordinate-split measurable equivalence `E3 ≃ᵐ ℝ × (Fin 2 → ℝ)` placing coordinate `k` first,
preserving Lebesgue volume. -/
private def splitCoordEquiv (k : Fin 3) : E3 ≃ᵐ ℝ × (Fin 2 → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) k)

private lemma measurePreserving_splitCoordEquiv (k : Fin 3) :
    MeasurePreserving (splitCoordEquiv k) volume (volume.prod volume) :=
  (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) k).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))

/-- For any compactly supported `C¹` function `h : E3 → ℝ`, `∫_{ℝ³} ∂_k h = 0`. -/
theorem integral_partialDeriv_eq_zero (k : Fin 3) {h : E3 → ℝ}
    (hh : ContDiff ℝ 1 h) (hsupp : HasCompactSupport h) :
    ∫ x : E3, partialDeriv k h x = 0 := by
  have hmp := measurePreserving_splitCoordEquiv k
  have hcont_d : Continuous (partialDeriv k h) := by
    unfold partialDeriv
    exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).continuous).comp
      (hh.continuous_fderiv (by simp))
  have hsupp_d : HasCompactSupport (partialDeriv k h) :=
    (hsupp.fderiv ℝ).comp_left (g := fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single k 1)) rfl
  have hint_d : Integrable (partialDeriv k h) volume :=
    hcont_d.integrable_of_hasCompactSupport hsupp_d
  rw [← hmp.symm.integral_comp (splitCoordEquiv k).symm.measurableEmbedding (partialDeriv k h)]
  have hint_prod : Integrable (fun p : ℝ × (Fin 2 → ℝ) => partialDeriv k h ((splitCoordEquiv k).symm p))
      (volume.prod volume) :=
    (hmp.symm.integrable_comp_emb (splitCoordEquiv k).symm.measurableEmbedding).mpr hint_d
  rw [MeasureTheory.integral_prod_symm _ hint_prod]
  have hzero_slice : ∀ bc : Fin 2 → ℝ,
      ∫ t : ℝ, partialDeriv k h ((splitCoordEquiv k).symm (t, bc)) = 0 := by
    intro bc
    let γ : ℝ → E3 := fun t => (splitCoordEquiv k).symm (t, bc)
    have haff : γ = fun s => γ 0 + s • EuclideanSpace.single k (1 : ℝ) := by
      ext s i
      change (k.insertNth (α := fun _ => ℝ) s bc) i =
        (k.insertNth (α := fun _ => ℝ) (0 : ℝ) bc) i + s * (EuclideanSpace.single k (1 : ℝ)) i
      fin_cases k <;> fin_cases i <;>
        simp [EuclideanSpace.single, Fin.insertNth, Fin.succAboveCases]
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (EuclideanSpace.single k (1 : ℝ)) t := fun t => by
      rw [haff]
      have h1 : HasDerivAt (fun s : ℝ => s • EuclideanSpace.single k (1 : ℝ))
          ((1 : ℝ) • EuclideanSpace.single k (1 : ℝ)) t :=
        (hasDerivAt_id t).smul_const (EuclideanSpace.single k (1 : ℝ))
      rw [one_smul] at h1
      exact h1.const_add (γ 0)
    have hcomp_deriv : ∀ t : ℝ,
        HasDerivAt (fun s => h (γ s)) (partialDeriv k h (γ t)) t := fun t =>
      (hh.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    obtain ⟨M, hM⟩ := hsupp.isBounded.subset_closedBall (0 : E3)
    let R := max M 0 + 1
    let R' := R + 1
    have hR' : 0 < R' := by positivity
    have hzero_out : ∀ t : ℝ, R ≤ |t| → h (γ t) = 0 := by
      intro t ht
      by_contra hne
      have hmem : γ t ∈ tsupport h := subset_tsupport h hne
      have hle : ‖γ t‖ ≤ M := by simpa [mem_closedBall_zero_iff] using hM hmem
      have htk : |t| ≤ ‖γ t‖ := by
        have h1 : (γ t) k = t := by
          change (k.insertNth (α := fun _ => ℝ) t bc) k = t
          exact Fin.insertNth_apply_same (α := fun _ => ℝ) k t bc
        simpa [h1, Real.norm_eq_abs] using PiLp.norm_apply_le (γ t) k
      linarith [le_max_left M 0]
    have hzero_d_out : ∀ t : ℝ, R < |t| → partialDeriv k h (γ t) = 0 := by
      intro t ht
      have hopen : IsOpen {s : ℝ | R < |s|} := isOpen_lt continuous_const continuous_abs
      have hloc : (fun s => h (γ s)) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds ht] with s hs
        exact hzero_out s hs.le
      exact (hcomp_deriv t).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hloc)
    have h1d_eq : ∫ t : ℝ, partialDeriv k h (γ t) = ∫ t in (-R')..R', partialDeriv k h (γ t) := by
      rw [intervalIntegral.integral_of_le (by linarith : -R' ≤ R'),
        ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      by_cases ht : t ∈ Set.Ioc (-R') R'
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht]
        have hgt : R < |t| := by
          simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
          rcases ht with hle | hgt
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        exact hzero_d_out t hgt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hcomp_deriv t)
      ((hcont_d.comp (by rw [haff]; fun_prop)).intervalIntegrable (-R') R')
    rw [h1d_eq, hftc, hzero_out R' (by rw [abs_of_pos hR']; linarith),
      hzero_out (-R') (by rw [abs_neg, abs_of_pos hR']; linarith), sub_self]
  simp [hzero_slice]

/-- Integration by parts for a single partial derivative `∂_k` when `φ ∈ C¹_c(sphBall R)` and
`u ∈ C¹(sphBall R)`. -/
theorem integral_partialDeriv_mul_eq_neg (k : Fin 3) {R : ℝ} {u φ : E3 → ℝ}
    (hu : ContDiffOn ℝ 1 u (sphBall R)) (hφ : ContDiff ℝ 1 φ)
    (hφ_supp : HasCompactSupport φ) (hφ_ball : tsupport φ ⊆ sphBall R) :
    ∫ x : E3, partialDeriv k u x * φ x = -∫ x : E3, u x * partialDeriv k φ x := by
  have hopen : IsOpen (sphBall R) := isOpen_lt continuous_norm continuous_const
  have hprod_cd : ContDiff ℝ 1 (fun x => u x * φ x) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport φ
    · exact (hu.contDiffAt (hopen.mem_nhds (hφ_ball hx))).mul hφ.contDiffAt
    · have hloc : (fun y => u y * φ y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
        simp [image_eq_zero_of_notMem_tsupport hy]
      exact contDiffAt_const.congr_of_eventuallyEq hloc
  have h0 := integral_partialDeriv_eq_zero k hprod_cd hφ_supp.mul_left
  have hrule : ∀ x : E3, partialDeriv k (fun y => u y * φ y) x =
      partialDeriv k u x * φ x + u x * partialDeriv k φ x := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · have hu_d : DifferentiableAt ℝ u x :=
        (hu.contDiffAt (hopen.mem_nhds (hφ_ball hx))).differentiableAt (by simp)
      have hφ_d : DifferentiableAt ℝ φ x := hφ.differentiable (by simp) x
      have hmul := hu_d.hasFDerivAt.mul hφ_d.hasFDerivAt
      change fderiv ℝ (u * φ) x (EuclideanSpace.single k 1) =
        partialDeriv k u x * φ x + u x * partialDeriv k φ x
      rw [hmul.fderiv]
      simp [partialDeriv, mul_comm]; ring
    · have hopen_c : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
      have hφ_loc : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hopen_c.mem_nhds hx] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hprod_loc : (fun y => u y * φ y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        hφ_loc.mono fun y hy => by simp [hy]
      have hφx : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hd1 : partialDeriv k (fun y => u y * φ y) x = 0 := by
        unfold partialDeriv; rw [hprod_loc.fderiv_eq, fderiv_const_apply]; simp
      have hd2 : partialDeriv k φ x = 0 := by
        unfold partialDeriv; rw [hφ_loc.fderiv_eq, fderiv_const_apply]; simp
      rw [hd1, hd2, hφx]; ring
  have hint1 : Integrable (fun x => partialDeriv k u x * φ x) volume := by
    have hcont : Continuous (fun x => partialDeriv k u x * φ x) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ tsupport φ
      · have hcd := hu.contDiffAt (hopen.mem_nhds (hφ_ball hx))
        have hd_cont : ContinuousAt (partialDeriv k u) x := by
          unfold partialDeriv
          exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).continuous.continuousAt).comp
            (hcd.continuousAt_fderiv (by simp))
        exact hd_cont.mul hφ.continuous.continuousAt
      · have hloc : (fun y => partialDeriv k u y * φ y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
          simp [image_eq_zero_of_notMem_tsupport hy]
        exact continuousAt_const.congr hloc.symm
    exact hcont.integrable_of_hasCompactSupport hφ_supp.mul_left
  have hint2 : Integrable (fun x => u x * partialDeriv k φ x) volume := by
    have hcont : Continuous (fun x => u x * partialDeriv k φ x) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ tsupport φ
      · have hu_c : ContinuousAt u x :=
          (hu.contDiffAt (hopen.mem_nhds (hφ_ball hx))).continuousAt
        have hd_c : ContinuousAt (partialDeriv k φ) x := by
          unfold partialDeriv
          exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).continuous.continuousAt).comp
            (hφ.continuous_fderiv (by simp)).continuousAt
        exact hu_c.mul hd_c
      · have hopen_c : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
        have hloc : (fun y => u y * partialDeriv k φ y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [hopen_c.mem_nhds hx] with y hy
          have hφ_loc : φ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
            filter_upwards [hopen_c.mem_nhds hy] with z hz
            exact image_eq_zero_of_notMem_tsupport hz
          have hd : partialDeriv k φ y = 0 := by
            unfold partialDeriv; rw [hφ_loc.fderiv_eq, fderiv_const_apply]; simp
          simp [hd]
        exact continuousAt_const.congr hloc.symm
    have hsupp2 : HasCompactSupport (fun x => u x * partialDeriv k φ x) :=
      ((hφ_supp.fderiv ℝ).comp_left (g := fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single k 1)) rfl).mul_left
    exact hcont.integrable_of_hasCompactSupport hsupp2
  have hfun : (fun x => partialDeriv k (fun y => u y * φ y) x) =
      fun x => partialDeriv k u x * φ x + u x * partialDeriv k φ x := funext hrule
  rw [hfun, integral_add hint1 hint2] at h0
  linarith

/-- **Green's Second Identity on `B_R`:**
For any `u ∈ C²(B_R)` and `φ ∈ C²_c(B_R)`, `∫ (Δ u) φ = ∫ u (Δ φ)`. -/
theorem integral_lap3_mul_eq {R : ℝ} {u φ : E3 → ℝ}
    (hu : ContDiffOn ℝ 2 u (sphBall R)) (hφ : ContDiff ℝ 2 φ)
    (hφ_supp : HasCompactSupport φ) (hφ_ball : tsupport φ ⊆ sphBall R) :
    ∫ x : E3, lap3 u x * φ x = ∫ x : E3, u x * lap3 φ x := by
  have hopen : IsOpen (sphBall R) := isOpen_lt continuous_norm continuous_const
  have hstep : ∀ k : Fin 3,
      ∫ x : E3, partialDeriv k (partialDeriv k u) x * φ x =
        ∫ x : E3, u x * partialDeriv k (partialDeriv k φ) x := by
    intro k
    have hdu : ContDiffOn ℝ 1 (partialDeriv k u) (sphBall R) := by
      unfold partialDeriv
      exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).contDiff.comp_contDiffOn
        (hu.fderiv_of_isOpen hopen (by norm_num))
    have hdφ : ContDiff ℝ 1 (partialDeriv k φ) := by
      unfold partialDeriv
      exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).contDiff.comp
        (hφ.fderiv_right (by norm_num))
    have hdφ_supp : HasCompactSupport (partialDeriv k φ) :=
      (hφ_supp.fderiv ℝ).comp_left (g := fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single k 1)) rfl
    have hdφ_ball : tsupport (partialDeriv k φ) ⊆ sphBall R := by
      have hsub : tsupport (partialDeriv k φ) ⊆ tsupport φ := by
        refine closure_minimal (fun x hx => ?_) (isClosed_tsupport φ)
        by_contra hnot
        have hloc : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        have h0 : partialDeriv k φ x = 0 := by
          unfold partialDeriv; rw [hloc.fderiv_eq, fderiv_const_apply]; simp
        exact hx h0
      exact hsub.trans hφ_ball
    rw [integral_partialDeriv_mul_eq_neg k hdu (hφ.of_le (by norm_num)) hφ_supp hφ_ball,
      integral_partialDeriv_mul_eq_neg k (hu.of_le (by norm_num)) hdφ hdφ_supp hdφ_ball, neg_neg]
  have hint_L : ∀ k : Fin 3, Integrable (fun x => partialDeriv k (partialDeriv k u) x * φ x) volume := by
    intro k
    have hdu : ContDiffOn ℝ 1 (partialDeriv k u) (sphBall R) := by
      unfold partialDeriv
      exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).contDiff.comp_contDiffOn
        (hu.fderiv_of_isOpen hopen (by norm_num))
    have hcont : Continuous (fun x => partialDeriv k (partialDeriv k u) x * φ x) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ tsupport φ
      · have hcd := hdu.contDiffAt (hopen.mem_nhds (hφ_ball hx))
        have hd_c : ContinuousAt (partialDeriv k (partialDeriv k u)) x := by
          unfold partialDeriv
          exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).continuous.continuousAt).comp
            (hcd.continuousAt_fderiv (by simp))
        exact hd_c.mul hφ.continuous.continuousAt
      · have hloc : (fun y => partialDeriv k (partialDeriv k u) y * φ y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
          simp [image_eq_zero_of_notMem_tsupport hy]
        exact continuousAt_const.congr hloc.symm
    exact hcont.integrable_of_hasCompactSupport hφ_supp.mul_left
  have hint_R : ∀ k : Fin 3, Integrable (fun x => u x * partialDeriv k (partialDeriv k φ) x) volume := by
    intro k
    have hdφ : ContDiff ℝ 1 (partialDeriv k φ) := by
      unfold partialDeriv
      exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).contDiff.comp
        (hφ.fderiv_right (by norm_num))
    have hcont : Continuous (fun x => u x * partialDeriv k (partialDeriv k φ) x) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ tsupport φ
      · have hu_c : ContinuousAt u x := (hu.contDiffAt (hopen.mem_nhds (hφ_ball hx))).continuousAt
        have hd2_c : ContinuousAt (partialDeriv k (partialDeriv k φ)) x := by
          unfold partialDeriv
          exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).continuous.continuousAt).comp
            (hdφ.continuous_fderiv (by simp)).continuousAt
        exact hu_c.mul hd2_c
      · have hopen_c : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
        have hloc : (fun y => u y * partialDeriv k (partialDeriv k φ) y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [hopen_c.mem_nhds hx] with y hy
          have hd1_loc : partialDeriv k φ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
            filter_upwards [hopen_c.mem_nhds hy] with z hz
            have hlocz : φ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
              filter_upwards [hopen_c.mem_nhds hz] with w hw
              exact image_eq_zero_of_notMem_tsupport hw
            unfold partialDeriv; rw [hlocz.fderiv_eq, fderiv_const_apply]; simp
          have hd2 : partialDeriv k (partialDeriv k φ) y = 0 := by
            change fderiv ℝ (partialDeriv k φ) y (EuclideanSpace.single k 1) = 0
            rw [hd1_loc.fderiv_eq, fderiv_const_apply]; simp
          simp [hd2]
        exact continuousAt_const.congr hloc.symm
    have hsupp2 : HasCompactSupport (fun x => u x * partialDeriv k (partialDeriv k φ) x) :=
      (((hφ_supp.fderiv ℝ).comp_left (g := fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single k 1)) rfl).fderiv ℝ
        |>.comp_left (g := fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single k 1)) rfl).mul_left
    exact hcont.integrable_of_hasCompactSupport hsupp2
  have hfunL : (fun x => lap3 u x * φ x) =
      fun x => (partialDeriv 0 (partialDeriv 0 u) x * φ x + partialDeriv 1 (partialDeriv 1 u) x * φ x) +
        partialDeriv 2 (partialDeriv 2 u) x * φ x := by
    ext x; simp [lap3, Fin.sum_univ_three, add_mul]
  have hfunR : (fun x => u x * lap3 φ x) =
      fun x => (u x * partialDeriv 0 (partialDeriv 0 φ) x + u x * partialDeriv 1 (partialDeriv 1 φ) x) +
        u x * partialDeriv 2 (partialDeriv 2 φ) x := by
    ext x; simp [lap3, Fin.sum_univ_three, mul_add]
  have hL01 : Integrable (fun x => partialDeriv 0 (partialDeriv 0 u) x * φ x +
      partialDeriv 1 (partialDeriv 1 u) x * φ x) volume := (hint_L 0).add (hint_L 1)
  have hR01 : Integrable (fun x => u x * partialDeriv 0 (partialDeriv 0 φ) x +
      u x * partialDeriv 1 (partialDeriv 1 φ) x) volume := (hint_R 0).add (hint_R 1)
  rw [hfunL, hfunR, integral_add hL01 (hint_L 2), integral_add (hint_L 0) (hint_L 1),
    integral_add hR01 (hint_R 2), integral_add (hint_R 0) (hint_R 1), hstep 0, hstep 1, hstep 2]

/-! ## 2. 3D Spherical-Coordinate Fubini Formula -/

/-- General 3D spherical-coordinate Fubini formula on `E3`:
for any integrable `g : E3 → ℝ`,
`∫ x : E3, g x = ∫ r in Ioi 0, r ^ 2 * ∫ uS : sphere 0 1, g (r • uS.val) ∂volume.toSphere`. -/
theorem integral_eq_integral_toSphere {g : E3 → ℝ} (hg : Integrable g volume) :
    ∫ x : E3, g x =
      ∫ r in Set.Ioi (0 : ℝ),
        r ^ 2 * ∫ uS : Metric.sphere (0 : E3) 1, g (r • uS.val) ∂(volume : Measure E3).toSphere := by
  have hmp := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
  have hdim : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  have h1 : ∫ x : E3, g x = ∫ x : ({(0 : E3)}ᶜ : Set E3), g x.val ∂((volume : Measure E3).comap Subtype.val) := by
    rw [integral_subtype_comap (measurableSet_singleton (0 : E3)).compl g, restrict_compl_singleton]
  have h2 : ∫ x : ({(0 : E3)}ᶜ : Set E3), g x.val ∂((volume : Measure E3).comap Subtype.val) =
      ∫ p : Metric.sphere (0 : E3) 1 × Set.Ioi (0 : ℝ), g (p.2.val • p.1.val)
        ∂((volume : Measure E3).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E3 - 1))) := by
    have hemb := (homeomorphUnitSphereProd E3).measurableEmbedding
    have hcomp := hmp.integral_comp hemb
      (fun p : Metric.sphere (0 : E3) 1 × Set.Ioi (0 : ℝ) => g (p.2.val • p.1.val))
    refine Eq.trans ?_ hcomp
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have hx : ((homeomorphUnitSphereProd E3 x).2.val) • ((homeomorphUnitSphereProd E3 x).1.val) = x.val :=
      congrArg Subtype.val ((homeomorphUnitSphereProd E3).symm_apply_apply x)
    dsimp only; rw [hx]
  have hint_prod : Integrable (fun p : Metric.sphere (0 : E3) 1 × Set.Ioi (0 : ℝ) => g (p.2.val • p.1.val))
      ((volume : Measure E3).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E3 - 1))) := by
    have hemb := (homeomorphUnitSphereProd E3).measurableEmbedding
    rw [← hmp.integrable_comp_emb hemb]
    have hcomap : Integrable (g ∘ (Subtype.val : ({(0 : E3)}ᶜ : Set E3) → E3))
        ((volume : Measure E3).comap (Subtype.val : ({(0 : E3)}ᶜ : Set E3) → E3)) := by
      rw [← integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : E3)).compl]
      exact hg.integrableOn
    refine hcomap.congr (ae_of_all _ fun x => ?_)
    have hx : ((homeomorphUnitSphereProd E3 x).2.val) • ((homeomorphUnitSphereProd E3 x).1.val) = x.val :=
      congrArg Subtype.val ((homeomorphUnitSphereProd E3).symm_apply_apply x)
    change g x.val = g (((homeomorphUnitSphereProd E3 x).2.val) • ((homeomorphUnitSphereProd E3 x).1.val))
    rw [hx]
  rw [h1, h2, MeasureTheory.integral_prod_symm _ hint_prod]
  simp only [Measure.volumeIoiPow, hdim, Nat.reduceSub, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul (measurable_subtypeVal.pow_const 2).real_toNNReal,
    integral_subtype_comap measurableSet_Ioi
      (fun r : ℝ => Real.toNNReal (r ^ 2) •
        ∫ uS : Metric.sphere (0 : E3) 1, g (r • uS.val) ∂(volume : Measure E3).toSphere)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg r), smul_eq_mul]

/-- Total `volume.toSphere` measure of the unit sphere `S²` in `E3` equals `4 π`. -/
theorem toSphere_real_univ_E3 :
    (volume : Measure E3).toSphere.real Set.univ = 4 * Real.pi := by
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]
  have hball : Metric.ball (0 : E3) 1 = sphBall 1 := by ext x; simp [sphBall]
  rw [hball, volume_real_sphBall zero_le_one]
  ring

/-! ## 3. Laplacian of a Radial Function `f(‖x‖)` -/

/-- Exact formula for the 3D Laplacian of a radial `C²` function `f(‖x‖)` at `x ≠ 0`:
`Δ (f ‖·‖) x = f''(‖x‖) + (2 / ‖x‖) f'(‖x‖)`. -/
theorem lap3_radial {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {x : E3} (hx : 0 < ‖x‖) :
    lap3 (fun y => f ‖y‖) x = deriv (deriv f) ‖x‖ + (2 / ‖x‖) * deriv f ‖x‖ := by
  have hopen : IsOpen {y : E3 | 0 < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hnorm_fd : ∀ y : E3, 0 < ‖y‖ →
      HasFDerivAt (fun z : E3 => ‖z‖) ((1 / ‖y‖) • innerSL ℝ y) y := fun y hy => by
    have hsq : HasFDerivAt (fun z : E3 => inner ℝ z z) ((2 : ℝ) • innerSL ℝ y) y := by
      have h1 := (hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)
      have hL : fderivInnerCLM ℝ (id y, id y) ∘SL
          (ContinuousLinearMap.id ℝ E3).prod (ContinuousLinearMap.id ℝ E3) =
          (2 : ℝ) • innerSL ℝ y := by
        ext w; simp; linarith [real_inner_comm y w]
      rw [hL] at h1; exact h1
    have hsqrt := hsq.sqrt (by rw [real_inner_self_eq_norm_sq]; positivity)
    have hfun : (fun z : E3 => Real.sqrt (inner ℝ z z)) = fun z : E3 => ‖z‖ := by
      ext z; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg z)]
    rw [hfun] at hsqrt
    have hL : (1 / (2 * Real.sqrt (inner ℝ y y))) • ((2 : ℝ) • innerSL ℝ y) = (1 / ‖y‖) • innerSL ℝ y := by
      ext w; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq hy.le]; simp; field_simp [hy.ne']
    rw [hL] at hsqrt; exact hsqrt
  have hpart1 : ∀ (k : Fin 3) (y : E3), 0 < ‖y‖ →
      partialDeriv k (fun z => f ‖z‖) y = deriv f ‖y‖ * (y k / ‖y‖) := by
    intro k y hy
    have hf' : HasDerivAt f (deriv f ‖y‖) ‖y‖ :=
      (hf.differentiable (by norm_num) ‖y‖).hasDerivAt
    have hcomp := hf'.comp_hasFDerivAt y (hnorm_fd y hy)
    change fderiv ℝ (f ∘ Norm.norm) y (EuclideanSpace.single k 1) = deriv f ‖y‖ * (y k / ‖y‖)
    rw [hcomp.fderiv]
    have hinner_k : inner ℝ y (EuclideanSpace.single k (1 : ℝ)) = y k := by
      rw [real_inner_comm, EuclideanSpace.inner_single_left]; simp
    simp [hinner_k]; left; ring
  have hpart2 : ∀ k : Fin 3,
      partialDeriv k (partialDeriv k (fun z => f ‖z‖)) x =
        deriv (deriv f) ‖x‖ * (x k ^ 2 / ‖x‖ ^ 2) +
          deriv f ‖x‖ * (1 / ‖x‖ - x k ^ 2 / ‖x‖ ^ 3) := by
    intro k
    have hloc : partialDeriv k (fun z => f ‖z‖) =ᶠ[𝓝 x] fun y => deriv f ‖y‖ * (y k / ‖y‖) := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact hpart1 k y hy
    have hdf_cd : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
    have hdf' : HasDerivAt (deriv f) (deriv (deriv f) ‖x‖) ‖x‖ :=
      (hdf_cd.differentiable (by simp) ‖x‖).hasDerivAt
    have hfd_df : HasFDerivAt (fun y : E3 => deriv f ‖y‖)
        ((deriv (deriv f) ‖x‖ / ‖x‖) • innerSL ℝ x) x := by
      have h1 := hdf'.comp_hasFDerivAt x (hnorm_fd x hx)
      have hL : deriv (deriv f) ‖x‖ • ((1 / ‖x‖) • innerSL ℝ x) =
          (deriv (deriv f) ‖x‖ / ‖x‖) • innerSL ℝ x := by ext w; simp; ring
      rw [hL] at h1; exact h1
    have hfd_inv : HasFDerivAt (fun y : E3 => 1 / ‖y‖) (-(1 / ‖x‖ ^ 3) • innerSL ℝ x) x := by
      have h1 := (hasDerivAt_inv hx.ne').comp_hasFDerivAt x (hnorm_fd x hx)
      have hfn : (Inv.inv ∘ fun y : E3 => ‖y‖) = fun y : E3 => 1 / ‖y‖ := by ext y; simp [one_div]
      rw [hfn] at h1
      have hL : (-(‖x‖ ^ 2)⁻¹ : ℝ) • ((1 / ‖x‖) • innerSL ℝ x) = -(1 / ‖x‖ ^ 3) • innerSL ℝ x := by
        ext w; simp; field_simp [hx.ne']
      rw [hL] at h1; exact h1
    have hfd_xk : HasFDerivAt (fun y : E3 => y k) (EuclideanSpace.proj (𝕜 := ℝ) k) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
    have hfd_div : HasFDerivAt (fun y : E3 => y k / ‖y‖)
        ((1 / ‖x‖) • EuclideanSpace.proj (𝕜 := ℝ) k +
          (-(x k / ‖x‖ ^ 3)) • innerSL ℝ x) x := by
      have hmul := hfd_xk.mul hfd_inv
      have hfn : ((fun y : E3 => y k) * fun y : E3 => 1 / ‖y‖) = fun y : E3 => y k / ‖y‖ := by
        ext y; simp [div_eq_mul_inv]
      rw [hfn] at hmul
      have hL : x k • (-(1 / ‖x‖ ^ 3) • innerSL ℝ x) + (1 / ‖x‖) • EuclideanSpace.proj (𝕜 := ℝ) k =
          (1 / ‖x‖) • EuclideanSpace.proj (𝕜 := ℝ) k + (-(x k / ‖x‖ ^ 3)) • innerSL ℝ x := by
        ext w; simp; ring
      rw [hL] at hmul; exact hmul
    have hmul_all := hfd_df.mul hfd_div
    change fderiv ℝ (partialDeriv k (fun z => f ‖z‖)) x (EuclideanSpace.single k 1) = _
    rw [hloc.fderiv_eq]
    change fderiv ℝ ((fun y : E3 => deriv f ‖y‖) * fun y : E3 => y k / ‖y‖) x (EuclideanSpace.single k 1) = _
    rw [hmul_all.fderiv]
    have hinner_k : inner ℝ x (EuclideanSpace.single k (1 : ℝ)) = x k := by
      rw [real_inner_comm, EuclideanSpace.inner_single_left]; simp
    have hproj_k : (EuclideanSpace.proj (𝕜 := ℝ) k) (EuclideanSpace.single k (1 : ℝ)) = 1 := by
      simp [EuclideanSpace.single]
    simp [hinner_k, hproj_k]
    field_simp [hx.ne']
    ring
  unfold lap3
  simp only [hpart2, Fin.sum_univ_three]
  have hnorm2 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  field_simp [hx.ne']
  linear_combination (deriv (deriv f) ‖x‖ * ‖x‖ - deriv f ‖x‖) * hnorm2

/-! ## 4. 1D Du Bois-Reymond Constancy Lemma -/

/-- If `g : ℝ → ℝ` is continuous on `(0, R)` and `∫_0^R g(r) f'(r) dr = 0` for every
`f ∈ C^2(ℝ)` with compact support in `(0, R)`, then `g` is constant on `(0, R)`. -/
private lemma eq_const_of_integral_mul_deriv_eq_zero {R : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ioo 0 R))
    (horth : ∀ f : ℝ → ℝ, ContDiff ℝ 2 f → HasCompactSupport f → tsupport f ⊆ Set.Ioo 0 R →
      ∫ r in Set.Ioo 0 R, g r * deriv f r = 0) :
    ∀ r₁ ∈ Set.Ioo 0 R, ∀ r₂ ∈ Set.Ioo 0 R, g r₁ = g r₂ := by
  intro r₁ hr₁ r₂ hr₂
  by_contra hne
  let d := |g r₁ - g r₂|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hne)
  -- Pick `ε > 0` small enough that `(r_i - ε, r_i + ε) ⊆ (0, R)` and `|g r - g r_i| < d/4` on it
  have hnhds1 : ∀ᶠ r in 𝓝 r₁, |g r - g r₁| < d / 4 := by
    have hc : ContinuousAt g r₁ := hg.continuousAt (isOpen_Ioo.mem_nhds hr₁)
    have hlim : Tendsto (fun r => |g r - g r₁|) (𝓝 r₁) (𝓝 0) := by
      simpa only [Pi.sub_apply, sub_self, abs_zero] using (hc.sub (continuousAt_const (y := g r₁))).abs.tendsto
    exact hlim.eventually (gt_mem_nhds (by linarith))
  have hnhds2 : ∀ᶠ r in 𝓝 r₂, |g r - g r₂| < d / 4 := by
    have hc : ContinuousAt g r₂ := hg.continuousAt (isOpen_Ioo.mem_nhds hr₂)
    have hlim : Tendsto (fun r => |g r - g r₂|) (𝓝 r₂) (𝓝 0) := by
      simpa only [Pi.sub_apply, sub_self, abs_zero] using (hc.sub (continuousAt_const (y := g r₂))).abs.tendsto
    exact hlim.eventually (gt_mem_nhds (by linarith))
  rw [Metric.eventually_nhds_iff] at hnhds1 hnhds2
  obtain ⟨ε₁, hε₁, hbd1⟩ := hnhds1
  obtain ⟨ε₂, hε₂, hbd2⟩ := hnhds2
  let ε := min (min (ε₁ / 2) (ε₂ / 2)) (min (min (r₁ / 2) ((R - r₁) / 2)) (min (r₂ / 2) ((R - r₂) / 2)))
  have hε : 0 < ε := by
    dsimp only [ε]
    exact lt_min (lt_min (by linarith) (by linarith))
      (lt_min (lt_min (by linarith [hr₁.1]) (by linarith [hr₁.2]))
        (lt_min (by linarith [hr₂.1]) (by linarith [hr₂.2])))
  have hε_lt1 : ε < ε₁ := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
  have hε_lt2 : ε < ε₂ := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith)
  have hε_r1l : ε < r₁ := lt_of_le_of_lt
    (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))) (by linarith [hr₁.1])
  have hε_r1r : ε < R - r₁ := lt_of_le_of_lt
    (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))) (by linarith [hr₁.2])
  have hε_r2l : ε < r₂ := lt_of_le_of_lt
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))) (by linarith [hr₂.1])
  have hε_r2r : ε < R - r₂ := lt_of_le_of_lt
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))) (by linarith [hr₂.2])
  -- Construct two shifted copies `b₁(s) = b(s - r₁)` and `b₂(s) = b(s - r₂)` of the same `ContDiffBump`
  let b : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, by linarith, by linarith⟩
  let b₁ : ℝ → ℝ := fun s => b (s - r₁)
  let b₂ : ℝ → ℝ := fun s => b (s - r₂)
  have hb_cd : ContDiff ℝ 2 (b : ℝ → ℝ) := (b.contDiff (n := ⊤)).of_le (by simp)
  have hb1_cd : ContDiff ℝ 2 b₁ := hb_cd.comp (contDiff_id.sub contDiff_const)
  have hb2_cd : ContDiff ℝ 2 b₂ := hb_cd.comp (contDiff_id.sub contDiff_const)
  have hb_supp : ∀ s : ℝ, ε ≤ |s| → b s = 0 := fun s hs => by
    apply b.zero_of_le_dist; simpa [Real.dist_eq] using hs
  have hb_pos : 0 < ∫ s : ℝ, b s := by
    have hint : Integrable (b : ℝ → ℝ) volume := b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
    have hpos_int : 0 < ∫ s in Set.Ioo (-(ε / 2)) (ε / 2), (1 : ℝ) := by
      rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith)]; simp; linarith
    have hle : ∫ s in Set.Ioo (-(ε / 2)) (ε / 2), (1 : ℝ) ≤ ∫ s : ℝ, b s := by
      calc ∫ s in Set.Ioo (-(ε / 2)) (ε / 2), (1 : ℝ)
          = ∫ s in Set.Ioo (-(ε / 2)) (ε / 2), b s := by
            refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
            exact (b.one_of_mem_closedBall (by
              rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
              dsimp only [b]; constructor <;> linarith [hs.1, hs.2])).symm
        _ ≤ ∫ s : ℝ, b s := setIntegral_le_integral hint (ae_of_all _ fun s => b.nonneg)
    linarith
  have hb1_int_eq : ∫ s : ℝ, b₁ s = ∫ s : ℝ, b s := MeasureTheory.integral_sub_right_eq_self (b : ℝ → ℝ) r₁
  have hb2_int_eq : ∫ s : ℝ, b₂ s = ∫ s : ℝ, b s := MeasureTheory.integral_sub_right_eq_self (b : ℝ → ℝ) r₂
  -- Define `f(r) = ∫ t in 0..r, (b₁ t - b₂ t)`!
  let ψ : ℝ → ℝ := fun t => b₁ t - b₂ t
  have hψ_cd : ContDiff ℝ 1 ψ := (hb1_cd.sub hb2_cd).of_le (by norm_num)
  let f : ℝ → ℝ := fun r => ∫ t in (0 : ℝ)..r, ψ t
  have hf_deriv : ∀ r : ℝ, HasDerivAt f (ψ r) r := fun r =>
    intervalIntegral.integral_hasDerivAt_right (hψ_cd.continuous.intervalIntegrable 0 r)
      (hψ_cd.continuous.stronglyMeasurableAtFilter _ _) hψ_cd.continuous.continuousAt
  have hf_deriv_eq : deriv f = ψ := funext fun r => (hf_deriv r).deriv
  have hf_cd : ContDiff ℝ 2 f := by
    show ContDiff ℝ (1 + 1) f
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun r => (hf_deriv r).differentiableAt, by simp, ?_⟩
    rw [hf_deriv_eq]; exact hψ_cd
  -- Support of `f` lies strictly inside `(0, R)`
  let a_lo := min (r₁ - ε) (r₂ - ε)
  let a_hi := max (r₁ + ε) (r₂ + ε)
  have ha_lo_pos : 0 < a_lo := lt_min (by linarith) (by linarith)
  have ha_hi_lt : a_hi < R := max_lt (by linarith) (by linarith)
  have hψ_zero_lo : ∀ t : ℝ, t ≤ a_lo → ψ t = 0 := fun t ht => by
    have h1 : ε ≤ |t - r₁| := by
      have : t ≤ r₁ - ε := ht.trans (min_le_left _ _)
      rw [abs_of_nonpos (by linarith)]; linarith
    have h2 : ε ≤ |t - r₂| := by
      have : t ≤ r₂ - ε := ht.trans (min_le_right _ _)
      rw [abs_of_nonpos (by linarith)]; linarith
    simp [ψ, b₁, b₂, hb_supp _ h1, hb_supp _ h2]
  have hψ_zero_hi : ∀ t : ℝ, a_hi ≤ t → ψ t = 0 := fun t ht => by
    have h1 : ε ≤ |t - r₁| := by
      have : r₁ + ε ≤ t := (le_max_left _ _).trans ht
      rw [abs_of_nonneg (by linarith)]; linarith
    have h2 : ε ≤ |t - r₂| := by
      have : r₂ + ε ≤ t := (le_max_right _ _).trans ht
      rw [abs_of_nonneg (by linarith)]; linarith
    simp [ψ, b₁, b₂, hb_supp _ h1, hb_supp _ h2]
  have hf_zero_out : ∀ r : ℝ, r ∉ Set.Icc a_lo a_hi → f r = 0 := by
    intro r hr
    simp only [Set.mem_Icc, not_and_or, not_le] at hr
    rcases hr with hlt | hgt
    · dsimp only [f]
      have hcongr : Set.EqOn ψ (fun _ => (0 : ℝ)) (Set.uIcc 0 r) := fun t ht => by
        have hle : t ≤ a_lo := by
          rcases le_total 0 r with h0r | hr0
          · rw [Set.uIcc_of_le h0r] at ht; linarith [ht.2]
          · rw [Set.uIcc_of_ge hr0] at ht; linarith [ht.2]
        exact hψ_zero_lo t hle
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    · -- `f r = ∫_0^r ψ = ∫_ℝ ψ = ∫ b₁ - ∫ b₂ = 0`
      have hb1_int : Integrable b₁ volume :=
        (b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport).comp_sub_right r₁
      have hb2_int : Integrable b₂ volume :=
        (b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport).comp_sub_right r₂
      have hψ_int : Integrable ψ volume := hb1_int.sub hb2_int
      have hfull : ∫ t : ℝ, ψ t = 0 := by
        rw [integral_sub hb1_int hb2_int, hb1_int_eq, hb2_int_eq, sub_self]
      have heq_r : f r = ∫ t : ℝ, ψ t := by
        dsimp only [f]
        have h0r : (0 : ℝ) ≤ r := by
          have : a_lo ≤ a_hi := (min_le_left (r₁ - ε) (r₂ - ε)).trans ((by linarith : r₁ - ε ≤ r₁ + ε).trans (le_max_left _ _))
          linarith
        rw [intervalIntegral.integral_of_le h0r,
          ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        by_cases ht : t ∈ Set.Ioc 0 r
        · rw [Set.indicator_of_mem ht]
        · rw [Set.indicator_of_notMem ht]
          simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
          rcases ht with hle0 | hgtr
          · exact (hψ_zero_lo t (by linarith)).symm
          · exact (hψ_zero_hi t (by linarith)).symm
      rw [heq_r, hfull]
  have hf_tsupp : tsupport f ⊆ Set.Icc a_lo a_hi :=
    closure_minimal (fun r hr => by_contra fun hnot => hr (hf_zero_out r hnot)) isClosed_Icc
  have hf_supp : HasCompactSupport f := isCompact_Icc.of_isClosed_subset (isClosed_tsupport f) hf_tsupp
  have hf_sub : tsupport f ⊆ Set.Ioo 0 R := hf_tsupp.trans fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h0 := horth f hf_cd hf_supp hf_sub
  rw [hf_deriv_eq] at h0
  -- Split `∫_{(0, R)} g (b₁ - b₂) = ∫_{(0, R)} g b₁ - ∫_{(0, R)} g b₂ = 0`
  have hbi_int : ∀ (ri : ℝ) (bi : ℝ → ℝ),
      (bi = fun s => b (s - ri)) → ε < ri → ε < R - ri →
      IntegrableOn (fun r => g r * bi r) (Set.Ioo 0 R) volume ∧
      ∫ r in Set.Ioo 0 R, g r * bi r = ∫ r in Set.Icc (ri - ε) (ri + ε), g r * bi r := by
    intro ri bi hbi hrl hrr
    have hsub : Set.Icc (ri - ε) (ri + ε) ⊆ Set.Ioo 0 R := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hcont_i : ContinuousOn (fun r => g r * bi r) (Set.Icc (ri - ε) (ri + ε)) := by
      rw [hbi]
      exact (hg.mono hsub).mul (hb_cd.continuous.comp (continuous_id.sub continuous_const)).continuousOn
    have hint_icc : IntegrableOn (fun r => g r * bi r) (Set.Icc (ri - ε) (ri + ε)) volume :=
      hcont_i.integrableOn_Icc
    have hzero_bi : ∀ r : ℝ, r ∉ Set.Icc (ri - ε) (ri + ε) → bi r = 0 := fun r hr => by
      rw [hbi]; apply hb_supp
      simp only [Set.mem_Icc, not_and_or, not_le] at hr
      rcases hr with hlt | hgt
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    have heq_ind : (Set.Ioo 0 R).indicator (fun r => g r * bi r) =
        (Set.Icc (ri - ε) (ri + ε)).indicator (fun r => g r * bi r) := by
      ext r
      by_cases h1 : r ∈ Set.Icc (ri - ε) (ri + ε)
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hsub h1)]
      · rw [Set.indicator_of_notMem h1]
        by_cases h2 : r ∈ Set.Ioo 0 R
        · rw [Set.indicator_of_mem h2, hzero_bi r h1, mul_zero]
        · rw [Set.indicator_of_notMem h2]
    constructor
    · rw [← integrable_indicator_iff measurableSet_Ioo, heq_ind, integrable_indicator_iff measurableSet_Icc]
      exact hint_icc
    · rw [← integral_indicator measurableSet_Ioo, heq_ind, integral_indicator measurableSet_Icc]
  obtain ⟨hint1, heq1⟩ := hbi_int r₁ b₁ rfl hε_r1l hε_r1r
  obtain ⟨hint2, heq2⟩ := hbi_int r₂ b₂ rfl hε_r2l hε_r2r
  have hdiff_eq : ∫ r in Set.Ioo 0 R, g r * ψ r =
      (∫ r in Set.Ioo 0 R, g r * b₁ r) - (∫ r in Set.Ioo 0 R, g r * b₂ r) := by
    rw [← integral_sub hint1 hint2]
    refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_; dsimp only [ψ]; ring
  rw [hdiff_eq, heq1, heq2] at h0
  -- Compare `∫ g b_i` with `g(r_i) * ∫ b` using `|g r - g r_i| < d/4` on `[r_i - ε, r_i + ε]`!
  have happrox : ∀ (ri : ℝ) (bi : ℝ → ℝ),
      (bi = fun s => b (s - ri)) →
      (∀ r ∈ Set.Icc (ri - ε) (ri + ε), |g r - g ri| ≤ d / 4) →
      IntegrableOn (fun r => g r * bi r) (Set.Icc (ri - ε) (ri + ε)) volume →
      |(∫ r in Set.Icc (ri - ε) (ri + ε), g r * bi r) - g ri * ∫ s : ℝ, b s| ≤ (d / 4) * ∫ s : ℝ, b s := by
    intro ri bi hbi hclose hint_i
    have hbi_eq : ∫ r in Set.Icc (ri - ε) (ri + ε), bi r = ∫ s : ℝ, b s := by
      rw [← integral_indicator measurableSet_Icc]
      have heq_f : (Set.Icc (ri - ε) (ri + ε)).indicator bi = bi := by
        ext r; by_cases hr : r ∈ Set.Icc (ri - ε) (ri + ε)
        · rw [Set.indicator_of_mem hr]
        · rw [Set.indicator_of_notMem hr, hbi]; apply (hb_supp _ ?_).symm
          simp only [Set.mem_Icc, not_and_or, not_le] at hr
          rcases hr with hlt | hgt
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_nonneg (by linarith)]; linarith
      rw [heq_f, hbi]; exact MeasureTheory.integral_sub_right_eq_self (b : ℝ → ℝ) ri
    have hbi_int_icc : IntegrableOn bi (Set.Icc (ri - ε) (ri + ε)) volume := by
      rw [hbi]; exact (hb_cd.continuous.comp (continuous_id.sub continuous_const)).continuousOn.integrableOn_Icc
    rw [← hbi_eq, ← integral_const_mul, ← integral_sub hint_i (hbi_int_icc.const_mul (g ri))]
    have hnorm := norm_integral_le_of_norm_le (f := fun r => g r * bi r - g ri * bi r)
      (hbi_int_icc.const_mul (d / 4)) (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
        have hbi_nn : 0 ≤ bi r := by rw [hbi]; exact b.nonneg
        rw [Real.norm_eq_abs, show g r * bi r - g ri * bi r = (g r - g ri) * bi r by ring,
          abs_mul, abs_of_nonneg hbi_nn]
        exact mul_le_mul_of_nonneg_right (hclose r hr) hbi_nn)
    rw [Real.norm_eq_abs, integral_const_mul] at hnorm
    exact hnorm
  have hcl1 : ∀ r ∈ Set.Icc (r₁ - ε) (r₁ + ε), |g r - g r₁| ≤ d / 4 := fun r hr =>
    (hbd1 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])).le
  have hcl2 : ∀ r ∈ Set.Icc (r₂ - ε) (r₂ + ε), |g r - g r₂| ≤ d / 4 := fun r hr =>
    (hbd2 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])).le
  have hint_icc1 : IntegrableOn (fun r => g r * b₁ r) (Set.Icc (r₁ - ε) (r₁ + ε)) volume :=
    ((hg.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩).mul hb1_cd.continuous.continuousOn).integrableOn_Icc
  have hint_icc2 : IntegrableOn (fun r => g r * b₂ r) (Set.Icc (r₂ - ε) (r₂ + ε)) volume :=
    ((hg.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩).mul hb2_cd.continuous.continuousOn).integrableOn_Icc
  have ha1 := happrox r₁ b₁ rfl hcl1 hint_icc1
  have ha2 := happrox r₂ b₂ rfl hcl2 hint_icc2
  have heq_vals : ∫ r in Set.Icc (r₁ - ε) (r₁ + ε), g r * b₁ r =
      ∫ r in Set.Icc (r₂ - ε) (r₂ + ε), g r * b₂ r := sub_eq_zero.mp h0
  rw [heq_vals] at ha1
  have htri : |(g r₁ - g r₂) * ∫ s : ℝ, b s| ≤ (d / 2) * ∫ s : ℝ, b s := by
    have hsplit : (g r₁ - g r₂) * ∫ s : ℝ, b s =
        ((∫ r in Set.Icc (r₂ - ε) (r₂ + ε), g r * b₂ r) - g r₂ * ∫ s : ℝ, b s) -
        ((∫ r in Set.Icc (r₂ - ε) (r₂ + ε), g r * b₂ r) - g r₁ * ∫ s : ℝ, b s) := by ring
    rw [hsplit]
    calc _ ≤ _ + _ := abs_sub _ _
      _ ≤ (d / 4 * ∫ s : ℝ, b s) + (d / 4 * ∫ s : ℝ, b s) := add_le_add ha2 ha1
      _ = (d / 2) * ∫ s : ℝ, b s := by ring
  rw [abs_mul, abs_of_pos hb_pos] at htri
  change d * ∫ s : ℝ, b s ≤ (d / 2) * ∫ s : ℝ, b s at htri
  nlinarith

/-! ## 5. 3D Solid-Ball Harmonic Mean-Value Theorem and Maxwell Harmonicity -/

/-- **3D Harmonic Mean-Value Property on `B_R`:**
For any `R > 0` and any `u ∈ C²(B_R) ∩ L¹(B_R)` satisfying `lap3 u x = 0` on `B_R`,
`u 0 = (1 / volume.real (sphBall R)) * ∫ x in sphBall R, u x`. -/
theorem meanValue_ball_of_harmonic {R : ℝ} (hR : 0 < R) {u : E3 → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u (sphBall R))
    (hu_int : IntegrableOn u (sphBall R) volume)
    (hu_harm : ∀ x ∈ sphBall R, lap3 u x = 0) :
    u 0 = (1 / volume.real (sphBall R)) * ∫ x in sphBall R, u x := by
  let μS : Measure (Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere
  have : IsFiniteMeasure μS := by
    refine ⟨?_⟩
    rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin]
    exact ENNReal.mul_lt_top (by simp) measure_ball_lt_top
  let M : ℝ → ℝ := fun r => ∫ uS : Metric.sphere (0 : E3) 1, u (r • uS.val) ∂μS
  let M' : ℝ → ℝ := fun r => ∫ uS : Metric.sphere (0 : E3) 1, fderiv ℝ u (r • uS.val) uS.val ∂μS
  have hopen : IsOpen (sphBall R) := isOpen_lt continuous_norm continuous_const
  -- Step 1: `M` is `C¹` on `[0, R)` with derivative `M'`, and `M'` is continuous on `[0, R)`.
  have hM_deriv : ∀ r ∈ Set.Ico 0 R, HasDerivAt M (M' r) r := by
    intro r hr
    let δ := (R - r) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith [hr.2]
    let rmax := r + δ
    have hrmax_lt : rmax < R := by dsimp only [rmax, δ]; linarith [hr.2]
    have hball_sub : Metric.closedBall (0 : E3) rmax ⊆ sphBall R := fun y hy =>
      lt_of_le_of_lt (by simpa [mem_closedBall_zero_iff] using hy) hrmax_lt
    have hcont_fd : ContinuousOn (fun y => ‖fderiv ℝ u y‖) (Metric.closedBall 0 rmax) :=
      (hu_cd.continuousOn_fderiv_of_isOpen hopen (by norm_num)).norm.mono hball_sub
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E3) rmax).exists_bound_of_continuousOn hcont_fd
    have hB_nn : 0 ≤ B := le_trans (norm_nonneg _) (hB 0 (Metric.mem_closedBall_self (by dsimp only [rmax]; linarith [hr.1])))
    have hmem_ball : ∀ s ∈ Metric.ball r δ, ∀ uS : Metric.sphere (0 : E3) 1,
        s • uS.val ∈ Metric.closedBall (0 : E3) rmax := fun s hs uS => by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp uS.property,
        mul_one]
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      rw [abs_le]; dsimp only [rmax]; constructor <;> linarith [hr.1, hs.1, hs.2]
    have hcont_s : ∀ s ∈ Metric.ball r δ, Continuous (fun uS : Metric.sphere (0 : E3) 1 => u (s • uS.val)) :=
      fun s hs => hu_cd.continuousOn.comp_continuous (continuous_subtypeVal.const_smul s)
        fun uS => hball_sub (hmem_ball s hs uS)
    have hc1_r : Continuous (fun uS : Metric.sphere (0 : E3) 1 => fderiv ℝ u (r • uS.val)) :=
      (hu_cd.continuousOn_fderiv_of_isOpen hopen (by norm_num)).comp_continuous
        (continuous_subtypeVal.const_smul r)
        fun uS => hball_sub (hmem_ball r (Metric.mem_ball_self hδ) uS)
    have hderiv_meas : AEStronglyMeasurable
        (fun uS : Metric.sphere (0 : E3) 1 => fderiv ℝ u (r • uS.val) uS.val) μS :=
      (isBoundedBilinearMap_apply.continuous.comp (hc1_r.prodMk continuous_subtypeVal)).aestronglyMeasurable
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds r hδ)
      (Filter.eventually_iff_exists_mem.mpr ⟨Metric.ball r δ, Metric.ball_mem_nhds r hδ,
        fun s hs => (hcont_s s hs).aestronglyMeasurable⟩)
      ((hcont_s r (Metric.mem_ball_self hδ)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      hderiv_meas
      (ae_of_all _ fun uS s hs => by
        have hmem := hmem_ball s hs uS
        have h1 : ‖fderiv ℝ u (s • uS.val) uS.val‖ ≤ ‖fderiv ℝ u (s • uS.val)‖ * ‖uS.val‖ :=
          ContinuousLinearMap.le_opNorm _ _
        rw [mem_sphere_zero_iff_norm.mp uS.property, mul_one] at h1
        have h2 : ‖fderiv ℝ u (s • uS.val)‖ ≤ B := by
          simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hB (s • uS.val) hmem
        exact h1.trans h2)
      (integrable_const B)
      (ae_of_all _ fun uS s hs => by
        have hmem := hball_sub (hmem_ball s hs uS)
        have hu_d : DifferentiableAt ℝ u (s • uS.val) :=
          (hu_cd.contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by norm_num)
        have hlin : HasDerivAt (fun t : ℝ => t • uS.val) uS.val s := by
          simpa using (hasDerivAt_id s).smul_const uS.val
        exact hu_d.hasFDerivAt.comp_hasDerivAt s hlin)).2
  have hM'_cont : ContinuousOn M' (Set.Ico 0 R) := by
    intro r hr
    let δ := (R - r) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith [hr.2]
    let rmax := r + δ
    have hrmax_lt : rmax < R := by dsimp only [rmax, δ]; linarith [hr.2]
    have hball_sub : Metric.closedBall (0 : E3) rmax ⊆ sphBall R := fun y hy =>
      lt_of_le_of_lt (by simpa [mem_closedBall_zero_iff] using hy) hrmax_lt
    have hcont_fd : ContinuousOn (fun y => ‖fderiv ℝ u y‖) (Metric.closedBall 0 rmax) :=
      (hu_cd.continuousOn_fderiv_of_isOpen hopen (by norm_num)).norm.mono hball_sub
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E3) rmax).exists_bound_of_continuousOn hcont_fd
    have hmem_ball : ∀ s ∈ Metric.ball r δ, ∀ uS : Metric.sphere (0 : E3) 1,
        s • uS.val ∈ Metric.closedBall (0 : E3) rmax := fun s hs uS => by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp uS.property,
        mul_one]
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      rw [abs_le]; dsimp only [rmax]; constructor <;> linarith [hr.1, hs.1, hs.2]
    refine (continuousAt_of_dominated
      (Filter.eventually_iff_exists_mem.mpr ⟨Metric.ball r δ, Metric.ball_mem_nhds r hδ, fun s hs =>
        Continuous.aestronglyMeasurable (by
          have hc1 : Continuous (fun uS : Metric.sphere (0 : E3) 1 => fderiv ℝ u (s • uS.val)) :=
            (hu_cd.continuousOn_fderiv_of_isOpen hopen (by norm_num)).comp_continuous
              (continuous_subtypeVal.const_smul s) fun uS => hball_sub (hmem_ball s hs uS)
          exact isBoundedBilinearMap_apply.continuous.comp (hc1.prodMk continuous_subtypeVal))⟩)
      (Filter.eventually_iff_exists_mem.mpr ⟨Metric.ball r δ, Metric.ball_mem_nhds r hδ, fun s hs =>
        ae_of_all _ fun uS => by
          have h1 : ‖fderiv ℝ u (s • uS.val) uS.val‖ ≤ ‖fderiv ℝ u (s • uS.val)‖ * ‖uS.val‖ :=
            ContinuousLinearMap.le_opNorm _ _
          rw [mem_sphere_zero_iff_norm.mp uS.property, mul_one] at h1
          have h2 : ‖fderiv ℝ u (s • uS.val)‖ ≤ B := by
            simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hB (s • uS.val) (hmem_ball s hs uS)
          exact h1.trans h2⟩)
      (integrable_const B)
      (ae_of_all _ fun uS => by
        have hlin : Continuous (fun s : ℝ => s • uS.val) := continuous_id.smul continuous_const
        have hfd_c : ContinuousAt (fderiv ℝ u) (r • uS.val) :=
          (hu_cd.continuousOn_fderiv_of_isOpen hopen (by norm_num)).continuousAt
            (hopen.mem_nhds (hball_sub (hmem_ball r (Metric.mem_ball_self hδ) uS)))
        have hc : ContinuousAt (fun s : ℝ => fderiv ℝ u (s • uS.val)) r :=
          hfd_c.comp (f := fun s : ℝ => s • uS.val) (hlin.continuousAt (x := r))
        exact ((ContinuousLinearMap.apply ℝ ℝ uS.val).continuous.continuousAt).comp hc)).continuousWithinAt
  -- Step 2: For every `f ∈ C²_c(0, R)`, `∫_{(0, R)} (r² M'(r)) f'(r) dr = 0`!
  have horth : ∀ f : ℝ → ℝ, ContDiff ℝ 2 f → HasCompactSupport f → tsupport f ⊆ Set.Ioo 0 R →
      ∫ r in Set.Ioo 0 R, (r ^ 2 * M' r) * deriv f r = 0 := by
    intro f hf hf_supp hf_sub
    let φ : E3 → ℝ := fun x => f ‖x‖
    have h0_not : (0 : ℝ) ∉ tsupport f := fun h0 => (hf_sub h0).1.ne rfl
    have hφ_cd : ContDiff ℝ 2 φ := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hx : ‖x‖ ∈ tsupport f
      · have hx_pos : 0 < ‖x‖ := (hf_sub hx).1
        have hnorm_cd : ContDiffAt ℝ 2 (fun y : E3 => ‖y‖) x :=
          contDiffAt_id.norm ℝ (norm_pos_iff.mp hx_pos)
        exact hf.contDiffAt.comp x hnorm_cd
      · have hloc : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          have hopen_c : IsOpen (tsupport f)ᶜ := (isClosed_tsupport f).isOpen_compl
          filter_upwards [(continuous_norm.continuousAt.preimage_mem_nhds (hopen_c.mem_nhds hx))] with y hy
          exact image_eq_zero_of_notMem_tsupport (f := f) hy
        exact contDiffAt_const.congr_of_eventuallyEq hloc
    -- Get explicit `[a, b] ⊂ (0, R)` containing `tsupport f`!
    obtain ⟨a, b, ha_pos, hb_lt, hab_sub⟩ : ∃ a b : ℝ, 0 < a ∧ b < R ∧ tsupport f ⊆ Set.Icc a b := by
      by_cases hemp : (tsupport f).Nonempty
      · obtain ⟨a, ha_mem, ha_min⟩ := hf_supp.exists_isMinOn hemp continuousOn_id
        obtain ⟨b, hb_mem, hb_max⟩ := hf_supp.exists_isMaxOn hemp continuousOn_id
        exact ⟨a, b, (hf_sub ha_mem).1, (hf_sub hb_mem).2, fun r hr => ⟨ha_min hr, hb_max hr⟩⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hemp
        exact ⟨R / 3, 2 * R / 3, by linarith, by linarith, by rw [hemp]; exact Set.empty_subset _⟩
    have hφ_tsupp' : tsupport φ ⊆ Metric.closedBall 0 b :=
      closure_minimal (fun x hx => by
        rw [mem_closedBall_zero_iff]; exact (hab_sub (subset_tsupport f hx)).2) Metric.isClosed_closedBall
    have hφ_supp : HasCompactSupport φ :=
      (isCompact_closedBall (0 : E3) b).of_isClosed_subset (isClosed_tsupport φ) hφ_tsupp'
    have hφ_ball : tsupport φ ⊆ sphBall R :=
      hφ_tsupp'.trans fun x hx => lt_of_le_of_lt (by simpa [mem_closedBall_zero_iff] using hx) hb_lt
    -- Green's second identity gives `0 = ∫ (Δ u) φ = ∫ u (Δ φ)`!
    have hgreen := integral_lap3_mul_eq hu_cd hφ_cd hφ_supp hφ_ball
    have hL0 : ∫ x : E3, lap3 u x * φ x = 0 := by
      have hae : (fun x => lap3 u x * φ x) = fun _ => (0 : ℝ) := by
        ext x
        by_cases hx : x ∈ sphBall R
        · rw [hu_harm x hx, zero_mul]
        · have hnot : x ∉ tsupport φ := fun hm => hx (hφ_ball hm)
          rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
      rw [hae, integral_zero]
    rw [hL0] at hgreen
    -- Compute `∫ u (Δ φ)` via `integral_eq_integral_toSphere`
    have hint_uLφ : Integrable (fun x => u x * lap3 φ x) volume := by
      have hcont : Continuous (fun x => u x * lap3 φ x) := by
        rw [continuous_iff_continuousAt]
        intro x
        by_cases hx : x ∈ tsupport φ
        · have hu_c : ContinuousAt u x := (hu_cd.contDiffAt (hopen.mem_nhds (hφ_ball hx))).continuousAt
          have hl_c : ContinuousAt (lap3 φ) x := by
            have hck : ∀ k : Fin 3, ContinuousAt (partialDeriv k (partialDeriv k φ)) x := fun k => by
              have hd1 : ContDiff ℝ 1 (partialDeriv k φ) := by
                unfold partialDeriv
                exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).contDiff.comp
                  (hφ_cd.fderiv_right (by norm_num))
              exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).continuous.continuousAt).comp
                (hd1.continuous_fderiv (by simp)).continuousAt
            have hfun : lap3 φ = fun y =>
                partialDeriv 0 (partialDeriv 0 φ) y + partialDeriv 1 (partialDeriv 1 φ) y +
                  partialDeriv 2 (partialDeriv 2 φ) y := by
              ext y; simp [lap3, Fin.sum_univ_three]
            rw [hfun]; exact ((hck 0).add (hck 1)).add (hck 2)
          exact hu_c.mul hl_c
        · have hopen_c : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
          have hloc : (fun y => u y * lap3 φ y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
            filter_upwards [hopen_c.mem_nhds hx] with y hy
            have h0 : lap3 φ y = 0 := by
              unfold lap3
              refine Finset.sum_eq_zero fun k _ => ?_
              have hd1_loc : partialDeriv k φ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
                filter_upwards [hopen_c.mem_nhds hy] with z hz
                have hlocz : φ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
                  filter_upwards [hopen_c.mem_nhds hz] with w hw
                  exact image_eq_zero_of_notMem_tsupport hw
                unfold partialDeriv; rw [hlocz.fderiv_eq, fderiv_const_apply]; simp
              change fderiv ℝ (partialDeriv k φ) y (EuclideanSpace.single k 1) = 0
              rw [hd1_loc.fderiv_eq, fderiv_const_apply]; simp
            simp [h0]
          exact continuousAt_const.congr hloc.symm
      have hsupp_l : HasCompactSupport (fun x => u x * lap3 φ x) := by
        refine (isCompact_closedBall (0 : E3) b).of_isClosed_subset (isClosed_tsupport _) ?_
        refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
        by_contra hnot
        have hopen_c : IsOpen (Metric.closedBall (0 : E3) b)ᶜ := Metric.isClosed_closedBall.isOpen_compl
        have hloc : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [hopen_c.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport (fun hm => hy (hφ_tsupp' hm))
        have h0 : lap3 φ x = 0 := by
          unfold lap3
          refine Finset.sum_eq_zero fun k _ => ?_
          have hd1_loc : partialDeriv k φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
            filter_upwards [hopen_c.mem_nhds hnot] with z hz
            have hlocz : φ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
              filter_upwards [hopen_c.mem_nhds hz] with w hw
              exact image_eq_zero_of_notMem_tsupport (fun hm => hw (hφ_tsupp' hm))
            unfold partialDeriv; rw [hlocz.fderiv_eq, fderiv_const_apply]; simp
          change fderiv ℝ (partialDeriv k φ) x (EuclideanSpace.single k 1) = 0
          rw [hd1_loc.fderiv_eq, fderiv_const_apply]; simp
        exact hx (by simp [h0])
      exact hcont.integrable_of_hasCompactSupport hsupp_l
    rw [integral_eq_integral_toSphere hint_uLφ] at hgreen
    -- Simplify inner spherical integral using `lap3_radial`
    have hinner_eq : ∀ r ∈ Set.Ioi (0 : ℝ),
        r ^ 2 * ∫ uS : Metric.sphere (0 : E3) 1, u (r • uS.val) * lap3 φ (r • uS.val) ∂μS =
          (r ^ 2 * deriv (deriv f) r + 2 * r * deriv f r) * M r := by
      intro r hr
      have hr_pos : 0 < r := hr
      have hnorm : ∀ uS : Metric.sphere (0 : E3) 1, ‖r • uS.val‖ = r := fun uS => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, mem_sphere_zero_iff_norm.mp uS.property, mul_one]
      have hcongr : ∀ uS : Metric.sphere (0 : E3) 1,
          u (r • uS.val) * lap3 φ (r • uS.val) =
            (deriv (deriv f) r + (2 / r) * deriv f r) * u (r • uS.val) := fun uS => by
        have hpos_x : 0 < ‖r • uS.val‖ := by rw [hnorm uS]; exact hr_pos
        rw [lap3_radial hf hpos_x, hnorm uS, mul_comm]
      simp_rw [hcongr, integral_const_mul]
      dsimp only [M]
      field_simp [hr_pos.ne']
    rw [setIntegral_congr_fun measurableSet_Ioi hinner_eq] at hgreen
    -- Reduce `Ioi 0` to `Icc a b` (outside `[a, b]`, `deriv f = deriv (deriv f) = 0`)
    have hdf_zero_out : ∀ r : ℝ, r ∉ Set.Icc a b → deriv f r = 0 ∧ deriv (deriv f) r = 0 := by
      intro r hr
      have hopen_c : IsOpen (Set.Icc a b)ᶜ := isClosed_Icc.isOpen_compl
      have hloc : f =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
        filter_upwards [hopen_c.mem_nhds hr] with s hs
        exact image_eq_zero_of_notMem_tsupport (fun hm => hs (hab_sub hm))
      have hd1 : deriv f =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
        filter_upwards [hopen_c.mem_nhds hr] with s hs
        have hlocs : f =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
          filter_upwards [hopen_c.mem_nhds hs] with t ht
          exact image_eq_zero_of_notMem_tsupport (fun hm => ht (hab_sub hm))
        rw [hlocs.deriv_eq, deriv_const]
      exact ⟨hd1.eq_of_nhds, by rw [hd1.deriv_eq, deriv_const]⟩
    -- Pick `[a', b'] ⊂ (0, R)` strictly containing `[a, b]`
    let a' := a / 2
    let b' := (b + R) / 2
    have ha'_pos : 0 < a' := by dsimp only [a']; linarith
    have hb'_lt : b' < R := by dsimp only [b']; linarith
    by_cases hab_ord : a ≤ b
    · have hab'_le : a' ≤ b' := by dsimp only [a', b']; linarith
      have hIoi_eq : ∫ r in Set.Ioi (0 : ℝ), (r ^ 2 * deriv (deriv f) r + 2 * r * deriv f r) * M r =
          ∫ r in a'..b', (r ^ 2 * deriv (deriv f) r + 2 * r * deriv f r) * M r := by
        rw [intervalIntegral.integral_of_le hab'_le, ← integral_indicator measurableSet_Ioi,
          ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (ae_of_all _ fun r => ?_)
        by_cases h1 : r ∈ Set.Ioc a' b'
        · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (lt_trans ha'_pos h1.1)]
        · rw [Set.indicator_of_notMem h1]
          have hnot : r ∉ Set.Icc a b := fun hm => h1 ⟨by dsimp only [a']; linarith [hm.1], by dsimp only [b']; linarith [hm.2]⟩
          by_cases h2 : r ∈ Set.Ioi (0 : ℝ)
          · rw [Set.indicator_of_mem h2, (hdf_zero_out r hnot).1, (hdf_zero_out r hnot).2]; ring
          · rw [Set.indicator_of_notMem h2]
      have hIoo_eq : ∫ r in Set.Ioo 0 R, (r ^ 2 * M' r) * deriv f r =
          ∫ r in a'..b', (r ^ 2 * M' r) * deriv f r := by
        rw [intervalIntegral.integral_of_le hab'_le, ← integral_indicator measurableSet_Ioo,
          ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (ae_of_all _ fun r => ?_)
        by_cases h1 : r ∈ Set.Ioc a' b'
        · rw [Set.indicator_of_mem h1,
            Set.indicator_of_mem (s := Set.Ioo (0 : ℝ) R) ⟨lt_trans ha'_pos h1.1, lt_of_le_of_lt h1.2 hb'_lt⟩]
        · rw [Set.indicator_of_notMem h1]
          have hnot : r ∉ Set.Icc a b := fun hm => h1 ⟨by dsimp only [a']; linarith [hm.1], by dsimp only [b']; linarith [hm.2]⟩
          by_cases h2 : r ∈ Set.Ioo 0 R
          · rw [Set.indicator_of_mem h2, (hdf_zero_out r hnot).1, mul_zero]
          · rw [Set.indicator_of_notMem h2]
      -- 1D Integration by parts on `[a', b']`:
      -- `∫_{a'}^{b'} ((r² f'(r))' M(r) + (r² f'(r)) M'(r)) dr = [r² f'(r) M(r)]_{a'}^{b'} = 0`!
      have hderiv_prod : ∀ r ∈ Set.uIcc a' b',
          HasDerivAt (fun s => (s ^ 2 * deriv f s) * M s)
            ((r ^ 2 * deriv (deriv f) r + 2 * r * deriv f r) * M r + (r ^ 2 * M' r) * deriv f r) r := by
        intro r hr
        rw [Set.uIcc_of_le hab'_le] at hr
        have hdf_cd : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
        have h1 : HasDerivAt (fun s => s ^ 2 * deriv f s) (r ^ 2 * deriv (deriv f) r + 2 * r * deriv f r) r := by
          convert (hasDerivAt_pow 2 r).mul (hdf_cd.differentiable (by simp) r).hasDerivAt using 1; ring
        have h2 : HasDerivAt M (M' r) r := hM_deriv r ⟨by linarith [hr.1], by linarith [hr.2]⟩
        convert h1.mul h2 using 1; ring
      have hdf_cd : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
      have hM_cont : ContinuousOn M (Set.Icc a' b') := fun r hr =>
        (hM_deriv r ⟨by linarith [hr.1], by linarith [hr.2]⟩).continuousAt.continuousWithinAt
      have hint_A : IntervalIntegrable (fun r => (r ^ 2 * deriv (deriv f) r + 2 * r * deriv f r) * M r)
          volume a' b' := by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hab'_le]
        exact (((continuousOn_id.pow 2).mul (hdf_cd.continuous_deriv le_rfl).continuousOn).add
          ((continuousOn_const.mul continuousOn_id).mul hdf_cd.continuous.continuousOn)).mul hM_cont
      have hint_B : IntervalIntegrable (fun r => (r ^ 2 * M' r) * deriv f r) volume a' b' := by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hab'_le]
        exact (((continuousOn_id.pow 2).mul
          (hM'_cont.mono fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩)).mul
          hdf_cd.continuous.continuousOn)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_prod (hint_A.add hint_B)
      rw [intervalIntegral.integral_add hint_A hint_B] at hftc
      have hba : a' ∉ Set.Icc a b := fun hm => by dsimp only [a'] at hm; linarith [hm.1]
      have hbb : b' ∉ Set.Icc a b := fun hm => by dsimp only [b'] at hm; linarith [hm.2]
      rw [(hdf_zero_out a' hba).1, (hdf_zero_out b' hbb).1] at hftc
      simp only [mul_zero, zero_mul, sub_self] at hftc
      rw [hIoi_eq] at hgreen
      rw [hIoo_eq]
      linarith
    · -- `b < a`, so `Icc a b = ∅` and `deriv f = 0` everywhere!
      have h0 : ∀ r : ℝ, deriv f r = 0 := fun r =>
        (hdf_zero_out r (fun hm => hab_ord (hm.1.trans hm.2))).1
      simp [h0]
  -- Step 3: `r ↦ r² M'(r)` is constant `c` on `(0, R)`, and boundedness of `M'` near `0` forces `c = 0`!
  have hconst_r2M' : ∀ r₁ ∈ Set.Ioo 0 R, ∀ r₂ ∈ Set.Ioo 0 R, r₁ ^ 2 * M' r₁ = r₂ ^ 2 * M' r₂ :=
    eq_const_of_integral_mul_deriv_eq_zero
      (((continuousOn_id.pow 2).mul (hM'_cont.mono fun _ hr => ⟨hr.1.le, hr.2⟩))) horth
  have hM'_zero : ∀ r ∈ Set.Ioo 0 R, M' r = 0 := by
    intro r hr
    -- Bound `|M' s|` on `[0, R/2]` using continuity of `M'` on compact `[0, R/2]`
    have hcont_half : ContinuousOn M' (Set.Icc 0 (R / 2)) :=
      hM'_cont.mono fun s hs => ⟨hs.1, by linarith [hs.2]⟩
    obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R / 2)).exists_bound_of_continuousOn hcont_half
    have hB₀_nn : 0 ≤ B₀ := le_trans (norm_nonneg _) (hB₀ 0 ⟨le_rfl, by linarith⟩)
    -- For every `s ∈ (0, R/2)`, `|r² M' r| = |s² M' s| ≤ B₀ s²`
    have hc_zero : r ^ 2 * M' r = 0 := by
      by_contra hne
      let c := |r ^ 2 * M' r|
      have hc_pos : 0 < c := abs_pos.mpr hne
      let s := min (R / 4) (Real.sqrt (c / (2 * (B₀ + 1))))
      have hs_pos : 0 < s := lt_min (by linarith) (Real.sqrt_pos.mpr (by positivity))
      have hs_lt : s < R := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hs_half : s ≤ R / 2 := (min_le_left _ _).trans (by linarith)
      have heq := hconst_r2M' r hr s ⟨hs_pos, hs_lt⟩
      have hMs : |M' s| ≤ B₀ := by simpa [Real.norm_eq_abs] using hB₀ s ⟨hs_pos.le, hs_half⟩
      have hs2 : s ^ 2 ≤ c / (2 * (B₀ + 1)) := by
        have h1 : s ≤ Real.sqrt (c / (2 * (B₀ + 1))) := min_le_right _ _
        have h2 := sq_le_sq' (by linarith) h1
        rwa [Real.sq_sqrt (by positivity)] at h2
      have hbd : c ≤ B₀ * s ^ 2 := by
        dsimp only [c]; rw [heq, abs_mul, abs_of_nonneg (sq_nonneg s)]
        nlinarith [sq_nonneg s]
      have hlt : B₀ * s ^ 2 ≤ B₀ * (c / (2 * (B₀ + 1))) := mul_le_mul_of_nonneg_left hs2 hB₀_nn
      have hstrict : B₀ * (c / (2 * (B₀ + 1))) < c := by
        have hpos_den : 0 < 2 * (B₀ + 1) := by positivity
        rw [mul_div_assoc', div_lt_iff₀ hpos_den]; nlinarith
      linarith
    exact (mul_eq_zero.mp hc_zero).resolve_left (sq_pos_of_pos hr.1).ne'
  -- Step 4: `M` is constant on `[0, R)`, so `M r = M 0 = 4π u 0` for every `r ∈ (0, R)`!
  have hM_const : ∀ r ∈ Set.Ioo 0 R, M r = 4 * Real.pi * u 0 := by
    intro r hr
    have hM_eq0 : M r = M 0 := by
      have hcont_r : ContinuousOn M (Set.Icc 0 r) := fun s hs =>
        (hM_deriv s ⟨hs.1, lt_of_le_of_lt hs.2 hr.2⟩).continuousAt.continuousWithinAt
      have hdiff_r : DifferentiableOn ℝ M (interior (Set.Icc 0 r)) := fun s hs => by
        rw [interior_Icc] at hs
        exact (hM_deriv s ⟨hs.1.le, lt_trans hs.2 hr.2⟩).differentiableAt.differentiableWithinAt
      have hderiv_r : ∀ s ∈ interior (Set.Icc 0 r), deriv M s = 0 := fun s hs => by
        rw [interior_Icc] at hs
        rw [(hM_deriv s ⟨hs.1.le, lt_trans hs.2 hr.2⟩).deriv]
        exact hM'_zero s ⟨hs.1, lt_trans hs.2 hr.2⟩
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) r) hcont_r hdiff_r
        fun s hs => le_of_eq (hderiv_r s hs).symm
      have hanti := antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) r) hcont_r hdiff_r
        fun s hs => le_of_eq (hderiv_r s hs)
      exact le_antisymm (hanti ⟨le_rfl, hr.1.le⟩ ⟨hr.1.le, le_rfl⟩ hr.1.le)
        (hmono ⟨le_rfl, hr.1.le⟩ ⟨hr.1.le, le_rfl⟩ hr.1.le)
    rw [hM_eq0]
    dsimp only [M]
    simp only [zero_smul, integral_const, smul_eq_mul]
    rw [show μS.real Set.univ = 4 * Real.pi from toSphere_real_univ_E3]
  -- Step 5: Integrate `(sphBall R).indicator u` via `integral_eq_integral_toSphere`!
  have hball_meas : MeasurableSet (sphBall R) := hopen.measurableSet
  have hind_int : Integrable ((sphBall R).indicator u) volume :=
    (integrable_indicator_iff hball_meas).mpr hu_int
  have hfull : ∫ x in sphBall R, u x = (4 / 3 : ℝ) * Real.pi * R ^ 3 * u 0 := by
    rw [← integral_indicator hball_meas, integral_eq_integral_toSphere hind_int]
    have hslice : ∀ r ∈ Set.Ioi (0 : ℝ),
        r ^ 2 * ∫ uS : Metric.sphere (0 : E3) 1, (sphBall R).indicator u (r • uS.val) ∂μS =
          (Set.Ioo 0 R).indicator (fun s => s ^ 2 * (4 * Real.pi * u 0)) r := by
      intro r hr
      have hr_pos : 0 < r := hr
      have hnorm : ∀ uS : Metric.sphere (0 : E3) 1, ‖r • uS.val‖ = r := fun uS => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, mem_sphere_zero_iff_norm.mp uS.property, mul_one]
      by_cases hlt : r < R
      · rw [Set.indicator_of_mem (s := Set.Ioo (0 : ℝ) R) ⟨hr_pos, hlt⟩]
        have hcongr : ∀ uS : Metric.sphere (0 : E3) 1, (sphBall R).indicator u (r • uS.val) = u (r • uS.val) :=
          fun uS => Set.indicator_of_mem (by change ‖r • uS.val‖ < R; rw [hnorm uS]; exact hlt) _
        simp_rw [hcongr]
        change r ^ 2 * M r = r ^ 2 * (4 * Real.pi * u 0)
        rw [hM_const r ⟨hr_pos, hlt⟩]
      · rw [Set.indicator_of_notMem (s := Set.Ioo (0 : ℝ) R) (fun (hm : r ∈ Set.Ioo (0 : ℝ) R) => hlt hm.2)]
        have hcongr : ∀ uS : Metric.sphere (0 : E3) 1, (sphBall R).indicator u (r • uS.val) = 0 :=
          fun uS => Set.indicator_of_notMem (by change ¬ ‖r • uS.val‖ < R; rw [hnorm uS]; exact hlt) _
        simp_rw [hcongr, integral_zero, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hslice,
      setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hR.le,
      intervalIntegral.integral_mul_const, integral_pow]
    norm_num; ring
  rw [hfull, volume_real_sphBall hR.le]
  field_simp [Real.pi_pos.ne', hR.ne']

/-- **3D Harmonic Mean-Value Inequality for Vector Fields (Theorem 4(a), Step 3 — UNCONDITIONAL):**
For any `R > 0` and any `B ∈ L²(ℝ³; ℝ³)` whose Cartesian components are `C²` harmonic on `B_R`,
`‖B 0‖² ≤ (1 / volume.real (sphBall R)) * ∫ x in sphBall R, ‖B x‖²`. -/
theorem meanValue_sq_of_harmonic_vec {R : ℝ} (hR : 0 < R) {B : E3 → E3}
    (hB_L2 : MemLp B 2 volume)
    (hB_cd : ∀ i : Fin 3, ContDiffOn ℝ 2 (fun x => B x i) (sphBall R))
    (hB_harm : ∀ i : Fin 3, ∀ x ∈ sphBall R, lap3 (fun y => B y i) x = 0) :
    ‖B 0‖ ^ 2 ≤ (1 / volume.real (sphBall R)) * ∫ x in sphBall R, ‖B x‖ ^ 2 := by
  have hVb_pos : 0 < volume.real (sphBall R) := by rw [volume_real_sphBall hR.le]; positivity
  have hball_fin : volume (sphBall R) < ⊤ := by
    rw [show sphBall R = Metric.ball (0 : E3) R by ext x; simp [sphBall]]
    exact measure_ball_lt_top
  have hsq_int : IntegrableOn (fun x => ‖B x‖ ^ 2) (sphBall R) volume :=
    (integrable_norm_sq_of_memLp hB_L2).integrableOn
  -- Componentwise Cauchy–Schwarz `(∫_{B_R} B_i)² ≤ V_bore * ∫_{B_R} B_i²`
  have hcomp_int2 : ∀ i : Fin 3, IntegrableOn (fun x => B x i ^ 2) (sphBall R) volume := fun i => by
    refine hsq_int.mono'
      ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable
        hB_L2.aestronglyMeasurable).pow 2).restrict) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : |B x i| ≤ ‖B x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (B x) i
    nlinarith [sq_abs (B x i), abs_nonneg (B x i), norm_nonneg (B x)]
  have hcomp_int1 : ∀ i : Fin 3, IntegrableOn (fun x => B x i) (sphBall R) volume := fun i => by
    refine ((integrableOn_const (C := (1 : ℝ)) (hs := hball_fin.ne)).add (hcomp_int2 i)).mono'
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable
        hB_L2.aestronglyMeasurable).restrict (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
    nlinarith [sq_abs (B x i), abs_nonneg (B x i)]
  have hcomp_le : ∀ i : Fin 3,
      B 0 i ^ 2 ≤ (1 / volume.real (sphBall R)) * ∫ x in sphBall R, B x i ^ 2 := by
    intro i
    have hmv := meanValue_ball_of_harmonic hR (hB_cd i) (hcomp_int1 i) (hB_harm i)
    -- `0 ≤ ∫_{B_R} (B_i - B_i(0))² = ∫ B_i² - 2 B_i(0) ∫ B_i + V_bore B_i(0)²`
    have hnn : 0 ≤ ∫ x in sphBall R, (B x i - B 0 i) ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    have hexp : (fun x => (B x i - B 0 i) ^ 2) =
        fun x => B x i ^ 2 - (2 * B 0 i) * B x i + B 0 i ^ 2 := by ext x; ring
    have h1 : IntegrableOn (fun x => B x i ^ 2 - (2 * B 0 i) * B x i) (sphBall R) volume :=
      (hcomp_int2 i).sub ((hcomp_int1 i).const_mul _)
    have h2 : IntegrableOn (fun _ : E3 => B 0 i ^ 2) (sphBall R) volume :=
      integrableOn_const (hs := hball_fin.ne)
    rw [hexp, integral_add h1 h2, integral_sub (hcomp_int2 i) ((hcomp_int1 i).const_mul _),
      integral_const_mul, setIntegral_const, smul_eq_mul] at hnn
    have hI : ∫ x in sphBall R, B x i = volume.real (sphBall R) * B 0 i := by
      have := congrArg (fun t => volume.real (sphBall R) * t) hmv
      dsimp only at this
      rw [← mul_assoc, mul_one_div_cancel hVb_pos.ne', one_mul] at this
      exact this.symm
    rw [hI] at hnn
    have hmul : volume.real (sphBall R) * B 0 i ^ 2 ≤ ∫ x in sphBall R, B x i ^ 2 := by nlinarith
    have hdiv := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ 1 / volume.real (sphBall R))
    rwa [← mul_assoc, one_div_mul_cancel hVb_pos.ne', one_mul] at hdiv
  have hnorm0 : ‖B 0‖ ^ 2 = B 0 0 ^ 2 + B 0 1 ^ 2 + B 0 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have hnorm_int : ∫ x in sphBall R, ‖B x‖ ^ 2 =
      (∫ x in sphBall R, B x 0 ^ 2) + (∫ x in sphBall R, B x 1 ^ 2) + (∫ x in sphBall R, B x 2 ^ 2) := by
    have hfun : (fun x => ‖B x‖ ^ 2) = fun x => (B x 0 ^ 2 + B x 1 ^ 2) + B x 2 ^ 2 := by
      ext x; rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    have h01 : IntegrableOn (fun x => B x 0 ^ 2 + B x 1 ^ 2) (sphBall R) volume :=
      (hcomp_int2 0).add (hcomp_int2 1)
    rw [hfun, integral_add h01 (hcomp_int2 2), integral_add (hcomp_int2 0) (hcomp_int2 1)]
  rw [hnorm0, hnorm_int]
  linarith [hcomp_le 0, hcomp_le 1, hcomp_le 2]

/-- **Maxwell Harmonicity (`∇·B = 0, ∇×B = 0 ⇒ Δ B = 0`):**
For any `C³` magnetic field `B` on `sphBall R` with `divV B = 0` and `curl3 B = 0` on `sphBall R`,
each Cartesian component `B_i` satisfies `lap3 (fun y => B y i) x = 0` on `sphBall R`. -/
theorem harmonic_of_div_curl_zero {R : ℝ} {B : E3 → E3}
    (hB_cd : ∀ i : Fin 3, ContDiffOn ℝ 3 (fun x => B x i) (sphBall R))
    (hdiv : ∀ x ∈ sphBall R, divV B x = 0)
    (hcurl : ∀ x ∈ sphBall R, curl3 B x = 0) :
    ∀ i : Fin 3, ∀ x ∈ sphBall R, lap3 (fun y => B y i) x = 0 := by
  have hopen : IsOpen (sphBall R) := isOpen_lt continuous_norm continuous_const
  -- Mixed partial derivative symmetry `∂_a (∂_b f) x = ∂_b (∂_a f) x` for `C²` `f` on `sphBall R`
  have hsymm : ∀ (f : E3 → ℝ) (a b : Fin 3) (x : E3), ContDiffOn ℝ 2 f (sphBall R) → x ∈ sphBall R →
      partialDeriv a (partialDeriv b f) x = partialDeriv b (partialDeriv a f) x := by
    intro f a b x hf hx
    have hcd_x : ContDiffAt ℝ 2 f x := hf.contDiffAt (hopen.mem_nhds hx)
    have hbil : fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) =
        fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single b 1) (EuclideanSpace.single a 1) :=
      hcd_x.isSymmSndFDerivAt (by simp) _ _
    have hcomp : ∀ (p q : Fin 3), partialDeriv p (partialDeriv q f) x =
        fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) := by
      intro p q
      unfold partialDeriv
      have hfd1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
        (hcd_x.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
      have hfd := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single q (1 : ℝ))).hasFDerivAt.comp x
        hfd1.hasFDerivAt
      change fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single q (1 : ℝ))) ∘ fderiv ℝ f) x
        (EuclideanSpace.single p 1) = _
      rw [hfd.fderiv]; rfl
    rw [hcomp a b, hcomp b a, hbil]
  -- `divV B x = ∂₀ B₀ + ∂₁ B₁ + ∂₂ B₂`
  have hdiv_eq : ∀ x ∈ sphBall R,
      partialDeriv 0 (fun y => B y 0) x + partialDeriv 1 (fun y => B y 1) x +
        partialDeriv 2 (fun y => B y 2) x = 0 := by
    intro x hx
    have hd := hdiv x hx
    have hB_diff : DifferentiableAt ℝ B x := by
      have hpi : DifferentiableAt ℝ (fun y (i : Fin 3) => B y i) x :=
        differentiableAt_pi.mpr fun i =>
          ((hB_cd i).contDiffAt (hopen.mem_nhds hx)).differentiableAt (by norm_num)
      exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.differentiableAt.comp x hpi
    have hcomp : ∀ k : Fin 3, fderiv ℝ B x (EuclideanSpace.single k 1) k =
        partialDeriv k (fun y => B y k) x := fun k => by
      have h1 := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp x hB_diff.hasFDerivAt
      change fderiv ℝ B x (EuclideanSpace.single k 1) k =
        fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) k) ∘ B) x (EuclideanSpace.single k 1)
      rw [h1.fderiv]; rfl
    unfold divV symGrad at hd
    simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, Fin.sum_univ_three] at hd
    rw [hcomp 0, hcomp 1, hcomp 2] at hd
    linarith
  have hcurl_eq : ∀ x ∈ sphBall R,
      partialDeriv 1 (fun y => B y 2) x = partialDeriv 2 (fun y => B y 1) x ∧
      partialDeriv 2 (fun y => B y 0) x = partialDeriv 0 (fun y => B y 2) x ∧
      partialDeriv 0 (fun y => B y 1) x = partialDeriv 1 (fun y => B y 0) x := by
    intro x hx
    have hc := hcurl x hx
    have h0 := congrArg (fun v : E3 => v 0) hc
    have h1 := congrArg (fun v : E3 => v 1) hc
    have h2 := congrArg (fun v : E3 => v 2) hc
    simp only [curl3, PiLp.zero_apply] at h0 h1 h2
    exact ⟨sub_eq_zero.mp h0, sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩
  -- Differentiate `hdiv_eq` and `hcurl_eq` in the open ball `sphBall R`!
  have hcd2 : ∀ i : Fin 3, ContDiffOn ℝ 2 (fun y => B y i) (sphBall R) :=
    fun i => (hB_cd i).of_le (by norm_num)
  have hcd_p : ∀ (k i : Fin 3), ContDiffOn ℝ 2 (partialDeriv k (fun y => B y i)) (sphBall R) := by
    intro k i
    unfold partialDeriv
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).contDiff.comp_contDiffOn
      ((hB_cd i).fderiv_of_isOpen hopen (by norm_num))
  have hdiff_eq : ∀ (f g : E3 → ℝ) (k : Fin 3) (x : E3),
      (∀ y ∈ sphBall R, f y = g y) → x ∈ sphBall R →
      partialDeriv k f x = partialDeriv k g x := by
    intro f g k x heq hx
    have hloc : f =ᶠ[𝓝 x] g := by filter_upwards [hopen.mem_nhds hx] with y hy; exact heq y hy
    unfold partialDeriv; rw [hloc.fderiv_eq]
  have hdiff_sum : ∀ (f₁ f₂ f₃ : E3 → ℝ) (k : Fin 3) (x : E3),
      ContDiffOn ℝ 1 f₁ (sphBall R) → ContDiffOn ℝ 1 f₂ (sphBall R) → ContDiffOn ℝ 1 f₃ (sphBall R) →
      (∀ y ∈ sphBall R, f₁ y + f₂ y + f₃ y = 0) → x ∈ sphBall R →
      partialDeriv k f₁ x + partialDeriv k f₂ x + partialDeriv k f₃ x = 0 := by
    intro f₁ f₂ f₃ k x h1 h2 h3 hsum hx
    have hloc : (fun y => f₁ y + f₂ y + f₃ y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hx] with y hy; exact hsum y hy
    have hd1 := ((h1.contDiffAt (hopen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have hd2 := ((h2.contDiffAt (hopen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have hd3 := ((h3.contDiffAt (hopen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have hfd := (hd1.add hd2).add hd3
    have h0 : fderiv ℝ (f₁ + f₂ + f₃) x = 0 := by
      change fderiv ℝ (fun y => f₁ y + f₂ y + f₃ y) x = 0
      rw [hloc.fderiv_eq, fderiv_const_apply]
    rw [hfd.fderiv] at h0
    have heval := congrArg (fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single k 1)) h0
    simpa [partialDeriv] using heval
  intro i x hx
  have hdiv_d : ∀ k : Fin 3,
      partialDeriv k (partialDeriv 0 (fun y => B y 0)) x +
      partialDeriv k (partialDeriv 1 (fun y => B y 1)) x +
      partialDeriv k (partialDeriv 2 (fun y => B y 2)) x = 0 := fun k =>
    hdiff_sum _ _ _ k x ((hcd_p 0 0).of_le (by norm_num)) ((hcd_p 1 1).of_le (by norm_num))
      ((hcd_p 2 2).of_le (by norm_num)) hdiv_eq hx
  have hc0 : ∀ k : Fin 3, partialDeriv k (partialDeriv 1 (fun y => B y 2)) x =
      partialDeriv k (partialDeriv 2 (fun y => B y 1)) x := fun k =>
    hdiff_eq _ _ k x (fun y hy => (hcurl_eq y hy).1) hx
  have hc1 : ∀ k : Fin 3, partialDeriv k (partialDeriv 2 (fun y => B y 0)) x =
      partialDeriv k (partialDeriv 0 (fun y => B y 2)) x := fun k =>
    hdiff_eq _ _ k x (fun y hy => (hcurl_eq y hy).2.1) hx
  have hc2 : ∀ k : Fin 3, partialDeriv k (partialDeriv 0 (fun y => B y 1)) x =
      partialDeriv k (partialDeriv 1 (fun y => B y 0)) x := fun k =>
    hdiff_eq _ _ k x (fun y hy => (hcurl_eq y hy).2.2) hx
  unfold lap3
  simp only [Fin.sum_univ_three]
  fin_cases i
  · change partialDeriv 0 (partialDeriv 0 (fun y => B y 0)) x +
      partialDeriv 1 (partialDeriv 1 (fun y => B y 0)) x +
      partialDeriv 2 (partialDeriv 2 (fun y => B y 0)) x = 0
    linarith [hdiv_d 0, hc2 1, hc1 2,
      hsymm (fun y => B y 1) 0 1 x (hcd2 1) hx, hsymm (fun y => B y 2) 0 2 x (hcd2 2) hx]
  · change partialDeriv 0 (partialDeriv 0 (fun y => B y 1)) x +
      partialDeriv 1 (partialDeriv 1 (fun y => B y 1)) x +
      partialDeriv 2 (partialDeriv 2 (fun y => B y 1)) x = 0
    linarith [hdiv_d 1, hc2 0, hc0 2,
      hsymm (fun y => B y 0) 1 0 x (hcd2 0) hx, hsymm (fun y => B y 2) 1 2 x (hcd2 2) hx]
  · change partialDeriv 0 (partialDeriv 0 (fun y => B y 2)) x +
      partialDeriv 1 (partialDeriv 1 (fun y => B y 2)) x +
      partialDeriv 2 (partialDeriv 2 (fun y => B y 2)) x = 0
    linarith [hdiv_d 2, hc1 0, hc0 1,
      hsymm (fun y => B y 0) 2 0 x (hcd2 0) hx, hsymm (fun y => B y 1) 2 1 x (hcd2 1) hx]

end MagnetStrength
